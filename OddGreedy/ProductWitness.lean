import Std

/- Independent finite replay of productStart.txt. Iterate the adjacent
   choice equation, rather than the denominator recurrence in the builder.
   The computation uses native evaluation. See ProductRuns.md for coverage. -/
namespace ProductWitness

def digits := (include_str "productStart.txt").trimAscii.toString
def w (i : Nat) := (#[8,11,16,13,16,11,8,13] : Array Nat)[i%8]!

def audit : Option (Nat × Nat × Nat × Nat) := Id.run do
  let some start := digits.toNat? | return none
  if start ≤ 12 || start%2 != 1 || (start+11)%8 != 0 then return none
  let n := 8206
  let mut m := 2*121*169
  for i in [1:n] do m := m * w i
  let mut q := ((start+11)/8)%m
  let mut x := 0
  let mut y := 0
  let mut last := 0
  let mut count := 0
  let mut letters : Std.HashSet Nat := {}
  let mut pairs : Std.HashSet Nat := {}
  for i in [:n] do
    let a := w i
    let b := w (i+1)
    if q%2 != 1 || b ≥ 2*a || Nat.gcd a b != 1 then return none
    match i%8 with
    | 3 => x := q%169
    | 4 => x := x*(q%169)%169
    | 5 => y := q%121
    | 6 =>
      y := y*(q%121)%121
      let code := 121*x+y
      letters := letters.insert code
      if count > 0 then pairs := pairs.insert (121*169*last+code)
      count := count+1
      last := code
    | _ => pure ()
    if i+1 < n then
      let z := (a*q*q + w (i+2))%m
      if z%b != 0 then return none
      m := m/b
      q := (z/b+m-q%m)%m
  if m != 2*121*169 || w n != 8 then return none
  return some (digits.length,count,letters.size,pairs.size)

theorem witness : audit = some (8753,1025,32,1024) := by native_decide

end ProductWitness
