import Std

/- Finite checks for residue balls and returns to critical residues at other primes. -/
namespace CycleBoxes

structure Cycle where
  word : Array Nat
  alternating : Bool

def step (c : Cycle) (j : Nat) : Nat × Nat × Nat :=
  let a := c.word[j % c.word.size]!
  let b := c.word[(j+1) % c.word.size]!
  let g := if c.alternating && a == 43 then 3 else 1
  (a,b*g,g)

-- Integer lifts give exact division modulo m by a unit u.
def divUnit (x u m : Nat) : Nat := Id.run do
  for i in [:u] do
    if (x+i*m)%u == 0 then return ((x+i*m)/u)%m
  return m

def ord (x p : Nat) : Nat := Id.run do
  let mut y := x
  for k in [:64] do
    if y%p != 0 then return k
    y := y/p
  return 64

abbrev Witness := Nat × Nat × Nat × Nat × Bool

def ball (c : Cycle) (data : Witness) : Bool := Id.run do
  let (p,i,z,k,cover) := data
  let mut h := k
  let mut x := z
  if k == 0 || z >= p^k then return false
  for j in [:c.word.size] do
    let (a,r,g) := step c (i+j)
    let u := ord a p
    let v := ord (a*g) p
    if h == 0 || h >= 64 || h < u || (x+r)%p^u != 0 then return false
    if (a%p == 0 || p == 2) && x%p == 0 then return false
    if p == 2 && (h <= u || (x+r)/p^u%2 != 1) then return false
    let w := ord (2*x+r) p
    if cover && w >= h then return false
    if h+min h w < v || x*(x+r)%p^v != 0 then return false
    h := h+min h w-v
    x := divUnit (x*(x+r)/p^v) (a*g/p^v) (p^h)
    if x >= p^h then return false
  let m := p^(min h k)
  return (x%m == z%m) && ((h < k) == cover)

def passive (c : Cycle) (p : Nat) : Bool := Id.run do
  let m := p*p
  for i in [:c.word.size] do
    let (_,r,_) := step c i
    let z := divUnit (m-r%m) 2 m
    let mut x := z
    for j in [:p*c.word.size] do
      let (a,t,g) := step c (i+j)
      x := divUnit (x*(x+t)) (a*g) m
      if x >= m then return false
      if (j+1)%c.word.size == 0 && x%p == z%p then
        if x == z then return false
        break
  return true

def check (c : Cycle) (ws : List Witness) : Bool := Id.run do
  if !(ws.all (ball c)) then return false
  let ps := ws.map Prod.fst
  for j in [:c.word.size] do
    let (a,r,g) := step c j
    if r == 0 || r >= 2*a || (a+r)%2 == 0 || Nat.gcd a r != 1 then return false
    let mut u := a*g*2
    for p in ps do
      u := u / p^(ord u p)
    if u != 1 then return false
  for p in [13,19,37,43] do
    if !(ps.contains p) && !(passive c p) then return false
  return true

theorem cycleW : check ⟨#[8,11,16,13,16,11,8,13],false⟩
    [(2,1,1353,11,true), (11,2,37,2,true), (13,0,17,2,true)] = true := by native_decide

theorem cycleA : check ⟨#[19,20,29,20,19,34,25,34],false⟩
    [(2,4,1,2,false), (5,2,177,4,true), (17,0,222,2,true), (19,1,1,2,true), (29,3,14,1,true)] = true := by native_decide

theorem cycleB : check ⟨#[16,19,32,29,26,23,34,29],false⟩
    [(2,3,7,4,true), (13,5,6,1,true), (17,7,3,1,true), (19,2,3,1,true), (23,0,1,1,false), (29,0,536,2,true)] = true := by native_decide

theorem cycleC : check ⟨#[23,24,25,36,23,30,37,30],false⟩
    [(2,4,3,3,true), (3,0,10,5,true), (5,0,172,4,true), (23,1,139,2,true), (37,7,1,1,true)] = true := by native_decide

theorem cycleD : check ⟨#[27,32,37,24,35,36,37,40],false⟩
    [(2,0,69,10,true), (3,1,28,4,true), (5,0,1,1,false), (7,0,4,1,false), (37,3,350,2,true)] = true := by native_decide

theorem cycleZ : check ⟨#[43,26],true⟩
    [(2,0,1,1,false), (3,0,0,1,false), (13,0,2,1,true), (43,1,6,1,true)] = true := by native_decide

theorem cycleF : check ⟨#[18,29,32,43,24,29,36,43],false⟩
    [(2,5,45,6,true), (3,1,23,3,true), (29,2,60,2,true), (43,0,67,2,true)] = true := by native_decide

theorem cycleJ : check ⟨#[16,19,32,21,34,43,24,29],false⟩
    [(2,1,25,9,true), (3,0,1,1,false), (7,0,3,1,false), (17,5,2,1,true), (19,2,5,1,true), (29,0,15,1,true), (43,6,5,1,true)] = true := by native_decide

end CycleBoxes

