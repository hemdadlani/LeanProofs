import Std

/- Finite input to PrimeDelay.md. The pair (a,r) encodes h(x)=x-(a/r)x².
   The phase labels are independent of the graph search. -/
namespace PrimeDelay

def words : List (List Nat) := [
  [8,11,16,13,16,11,8,13],
  [19,20,29,20,19,34,25,34],
  [16,19,32,29,26,23,34,29],
  [23,24,25,36,23,30,37,30],
  [27,32,37,24,35,36,37,40],
  [18,29,32,43,24,29,36,43],
  [16,19,32,21,34,43,24,29],
  [43,26]]

abbrev Step := Nat × Nat

def labels (w : List Nat) : List Step :=
  w.zip (w.tail ++ w.take 1) |>.map fun (a,b) =>
    (a, if a == 43 && b == 26 then 3*b else b)

def adjacent (xs : List Step) := xs.zip (xs.tail ++ xs.take 1)

-- Bounds on c, the ratio c_next / c, and the coefficients used for heights.
def bounds (xs : List Step) : Bool :=
  (adjacent xs).all fun ((a,r),(b,s)) =>
    0 < r && r < 2*a && 2*a < 5*r && b*r < 3*a*s &&
    a ≤ 43 && r ≤ 78 && 2*a*s != b*r

-- Invert u modulo p by finding k such that u divides 1+kp.
def inv (u p : Nat) : Nat := Id.run do
  for k in [:u] do
    if (1+k*p)%u == 0 then return (1+k*p)/u
  return 0

def h (c p x : Nat) := x*(p+1-c*x%p)%p

-- Generate the last 17 critical values afresh for each final phase.
def critical (xs : List Step) : Bool := Id.run do
  let p := 65537
  let m := xs.length
  for start in [:m] do
    let mut values := []
    for j in [:17] do
      let (a,r) := xs[(start+j)%m]!
      let c := a*inv r p%p
      let v := r*inv (4*a) p%p
      if c*r%p != a || v*4*a%p != r then return false
      values := v :: values.map (h c p)
    if values.eraseDups.length != 17 then return false
  return true

-- Enumerate all odd prime divisors of the nonzero exceptional determinants.
def exceptional (xs : List Step) : List Nat := Id.run do
  let mut out := []
  for ((a,r),(b,s)) in adjacent xs do
    let d := (2*a*s - b*r) + (b*r - 2*a*s)
    for p in [3:d+1] do
      if d%p != 0 || out.contains p then continue
      if (xs.any fun (u,v) => u%p == 0 || v%p == 0) then continue
      if (List.range (p-2)).any (fun j => p%(j+2) == 0) then continue
      out := p::out
  return out.mergeSort

-- Count the nonzero outputs of a three-step composition at every phase.
def shortCheck (xs : List Step) (p : Nat) : Bool := Id.run do
  let m := xs.length
  let cs := xs.map fun (a,r) => a*inv r p%p
  if !((xs.zip cs).all fun ((a,r),c) => c*r%p == a%p) then return false
  let mut total := 0
  for i in [:m] do
    let mut used := Array.replicate p false
    for x in [:p] do
      let y := h cs[(i+2)%m]! p (h cs[(i+1)%m]! p (h cs[i]! p x))
      if y != 0 && !used[y]! then
        used := used.set! y true
        total := total + 1
  return 8*(total + 1) ≤ m*(3*p+1)

theorem coefficients_checked : (words.map labels).all bounds = true := by native_decide
theorem recent_values_checked : (words.map labels).all critical = true := by native_decide
theorem exceptions_checked : (words.map labels).map exceptional =
    [[3,5,7,37,41], [3,7,13,37,41,103,241], [3,7,47,59,89,823],
     [7,41,73,233,401,431,911,1103], [19,53,167,199,487,503,647,1511,1831],
     [5,7,31,79,137,311,313,599,887], [5,13,31,47,73,113,137,347], [5,167,2207]] := by
  native_decide
theorem three_steps_checked :
    (words.map labels).all (fun xs => (exceptional xs).all (shortCheck xs)) = true := by
  native_decide

-- A concrete starting denominator for phase 2 of W. Check via the
-- prescribed numerator b and the congruence d+b = a mod 2a.
def witness : Nat := 70996582341139218130646050667893487322439180970830594164069224754078458801043425523064680839004416965037142432561260462852241570557120889946398664485932377836154934511407870430801905408536818629184120576367795280832217283913922352527908538830986004899274145800508749712514602732116492191967920722899590719479943898336436049912686805182773491671997116796270285331129775981716123537346012863687680444593671897496754644858138280394781709836112947548471077966598190653429441750235846046350072637976718772525685085877189762924469822432572140669910453470041927154418409003725751981556591078445477120753838982950562525189195021218841334773844042967684199733390247363015310818826229173489778197690855918386084475600000726323366330912202473604301866137644784401811135053042268147171682677491612707693963982510392271579338849175346328653081278083699011647059872767906243

def verifyWitness : Bool := Id.run do
  let w := [16,13,16,11,8,13,8,11]
  let p := 9949
  let mut d := witness
  if d ≤ 24 || d%p != 2497 || d%2 != 1 then return false
  -- Use a separate, larger precision budget. Each step discards a full
  -- factor of 16*11*13, even for a division by just one of them.
  let base := 16*11*13
  let mut m := p*base^801
  for j in [:800] do
    let a := w[j%8]!
    let b := w[(j+1)%8]!
    if !(0 < b && b < 2*a) || m%(2*a*p*b) != 0 then return false
    if (d+b)%(2*a) != a then return false
    let q := (d+b)/a
    if (q%p == 0) != (j == 751) then return false
    if Nat.gcd d b != 1 || Nat.gcd q b != 1 then return false
    m := m/base
    d := d*q%m
  return true

theorem witness_checked : verifyWitness = true := by native_decide

end PrimeDelay
