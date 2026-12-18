import Std

/- Finite checks for the three candidate equality words in report.md §21.
   Each pair in the tail is the next reduced numerator and the factor
   cancelled when entering it. -/
namespace Sharpness

abbrev Labels := List (Nat × Nat)

def tail : Labels := [
  (3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),
  (13,1),(14,1),(15,1),(16,1),(17,1),(26,1),(51,1),(2,47),
  (3,1),(4,1),(5,1),(6,1),(7,1),(8,1),(9,1),(10,1),(11,1),(12,1),
  (13,1),(2,7)]

def denom := 1232852370134412010843917682786795782151
def modulus := 1391046396226910190742859195351040000000

-- Check a proposed raw numerator by the greedy remainder inequalities.
def test : Labels → Nat → Nat → Nat → Bool
  | [], a, d, _ => Nat.gcd a d == 1 && d%2 == 1
  | (b,g)::rest, a, d, m =>
    let r := b*g
    let q := (d+r)/a
    let mm := m/(a*g)
    (0 < r && r < 2*a && m%(2*a) == 0 && m%(a*r) == 0 &&
     d+r == a*q && q%2 == 1 && Nat.gcd (d*q) r == g) &&
      test rest b (d*q/g%mm) mm

theorem example_checked :
    Nat.gcd 12 denom = 1 ∧ denom % 2 = 1 ∧ 18 < denom ∧
    test ((5,1)::(2,1)::tail) 12 denom modulus = true := by
  decide +kernel

-- For the discarded candidates, propagate all p-adic residues at once.
-- The tested primes 5 and 13 never divide the cancellation factors.
-- A failed arithmetic precondition returns false, not a successful exclusion.
def exclude (p m0 first : Nat) (labels : Labels) : Bool := Id.run do
  let mut m := m0
  let mut a := first
  let mut xs := List.range m
  for (b,g) in labels do
    let v := if a%p == 0 then p else 1
    let u := a*g/v
    if (a*g)%v != 0 || m%(p*v) != 0 then return false
    m := m/v
    let some k := (List.range u).find? (fun k => (1+k*m)%u == 0) | return false
    let inv := (1+k*m)/u
    if inv*u%m != 1 then return false
    xs := xs.filterMap fun d =>
      if (d+b*g)%v != 0 then none
      else
        let e := d*((d+b*g)/v)*inv%m
        if b%p == 0 && e%p == 0 then none else some e
    a := b
  return xs.isEmpty && m == p

theorem exclude_first :
    exclude 5 (5^7) 10 ((9,1)::(2,1)::tail) = true := by native_decide

theorem exclude_second :
    exclude 13 (13^4) 10 ((9,1)::(14,1)::tail) = true := by native_decide

-- Independent minimal-denominator check using only 5, 13 and d = 7 mod 24.
-- Track d as X/Y, with Y a p-adic unit. This needs no modular inverse
-- in the recurrence and uses fewer restrictions than the JavaScript sieve.
def allowed (p m0 d : Nat) : Bool := Id.run do
  let mut x := d
  let mut y := 1
  let mut m := m0
  let mut a := 12
  for (b,g) in ((5,1)::(2,1)::tail) do
    let v := if a%p == 0 then p else 1
    let z := x + b*g*y
    if m%(p*v) != 0 || (a*g/v)%p == 0 || g%p == 0 then return true
    if z%v != 0 then return false
    m := m/v
    x := x*(z/v)%m
    y := y*y*(a*g/v)%m
    if b%p == 0 && x%p == 0 then return false
    a := b
  return true

def small := 3217423591

theorem small_checked :
    Nat.gcd 12 small = 1 ∧ small % 2 = 1 ∧ 18 < small ∧
    test ((5,1)::(2,1)::tail) 12 small modulus = true := by
  decide +kernel

def minimumCheck : Option (Nat × Nat × List Nat) := Id.run do
  let us := (List.range 78125).filter (allowed 5 78125)
  let vs := (List.range 28561).filter (allowed 13 28561)
  if 24*61849%78125 != 1 || 1875000*2071%28561 != 1 then return none
  let mut wins := []
  for u in us do
    let z := 7+24*((u+78125-7)*61849%78125)
    for v in vs do
      let d := z+1875000*((v+28561-z%28561)*2071%28561)
      if d%24 != 7 || d%78125 != u || d%28561 != v || d >= 53551875000 then
        return none
      if 18 < d && d ≤ small && test ((5,1)::(2,1)::tail) 12 d modulus then
        wins := d::wins
  return some (us.length, vs.length, wins)

theorem minimum_checked : minimumCheck = some (800,208,[small]) := by native_decide

end Sharpness
