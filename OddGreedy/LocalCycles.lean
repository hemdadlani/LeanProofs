import Std

/- Local congruence certificates for the cycles in Recurrence.md.
   A step (a,r,g) has input numerator a and raw numerator r.
   The rational map on denominators is x(x+r)/(ag). -/
namespace Recurrence

abbrev Step := Nat × Nat × Nat

-- Eliminate V starting at phase 3, using d modulo 2^18.
-- m denotes the remaining modulus, v is the power of two in ag.
def passesTwo (d : Nat) : Bool := Id.run do
  let mut x := d
  let mut m := 2^18
  for (a,r,g,v,u) in ([
    (13,22,1,1,20165),
    (22,23,1,2,166819),
    (23,16,1,1,79783),
    (16,17,1,16,1),
    (17,32,1,1,61681),
    (32,39,3,32,174763),
    (13,8,1,1,20165),
    (8,11,1,8,1),
    (11,16,1,1,166819),
    (16,13,1,16,1)
    ] : List (Nat × Nat × Nat × Nat × Nat)) do
    if (a*g)%v != 0 || (a*g/v*u)%m != 1 || m%(2*v) != 0 then return true
    if x%2 != 1 || (x+r)%(2*v) != v then return false
    m := m/v
    x := x*((x+r)/v)*u % m
  return true

theorem excludeV :
    (List.range (2^17)).any (fun x => passesTwo (2*x+1)) = false := by
  native_decide

-- Between visits to p we evaluate each unit division modulo p^2.
-- The Boolean tracks whether the derivative is nonzero modulo p.
def tags (p : Nat) (mid : List Step) (last : Step) :
    List (Nat × Option Nat) := Id.run do
  let m := p*p
  let mut ans := []
  for y in [:p] do
    let mut x := y
    let mut regular := true
    for (a,r,g) in mid do
      let some u := (List.range m).find? (fun u => (u*a*g)%m == 1) | return [(p,none)]
      if (2*x+r)%p == 0 then regular := false
      x := (x*(x+r)*u)%m
    let (a,r,g) := last
    if a%p != 0 || r%p == 0 then return [(p,none)]
    let some u := (List.range p).find? (fun u => (u*(a*g/p))%p == 1) | return [(p,none)]
    if (x+r)%p == 0 then
      ans := (y, if regular then none else some (x*((x+r)/p)*u%p)) :: ans
  return ans.reverse

-- none is a simple root, some z is a critical root with forced next residue z.
-- Cycle W, phase 3
theorem tableW13_3 : tags 13 [(16,11,1),(11,8,1),(8,13,1)] (13,8,1) =
    [(6,none), (9,none)] := by native_decide

-- Cycle W, phase 7
theorem tableW13_7 : tags 13 [(8,11,1),(11,16,1),(16,13,1)] (13,16,1) =
    [(4,none), (11,none)] := by native_decide

-- Cycle A, phase 0
theorem tableA19_0 : tags 19 [(20,29,1),(29,20,1),(20,19,1)] (19,34,1) =
    [(1,none), (8,none), (13,none), (15,none)] := by native_decide

-- Cycle A, phase 4
theorem tableA19_4 : tags 19 [(34,25,1),(25,34,1),(34,19,1)] (19,20,1) =
    [(3,none), (4,none), (9,none), (10,none), (14,none), (18,none)] := by native_decide

-- Cycle B, phase 4
theorem tableB13_4 : tags 13 [(23,34,1),(34,29,1),(29,16,1),(16,19,1),(19,32,1),(32,29,1),(29,26,1)] (26,23,1) =
    [(6,none), (9,some 7), (12,none)] := by native_decide

-- Cycle B, phase 1
theorem tableB19_1 : tags 19 [(32,29,1),(29,26,1),(26,23,1),(23,34,1),(34,29,1),(29,16,1),(16,19,1)] (19,32,1) =
    [(3,none), (6,none), (11,none), (12,none), (13,none), (15,none), (16,none), (17,none)] := by native_decide

-- Cycle C, phase 6
theorem tableC37_6 : tags 37 [(30,23,1),(23,24,1),(24,25,1),(25,36,1),(36,23,1),(23,30,1),(30,37,1)] (37,30,1) =
    [(1,none), (3,none), (11,none), (13,none), (19,none), (21,none), (25,none), (26,none), (30,none), (32,none)] := by native_decide

-- Cycle D, phase 2
theorem tableD37_2 : tags 37 [(24,35,1),(35,36,1),(36,37,1)] (37,40,1) =
    [(17,none), (22,none)] := by native_decide

-- Cycle D, phase 6
theorem tableD37_6 : tags 37 [(40,27,1),(27,32,1),(32,37,1)] (37,24,1) =
    [(4,none), (6,none), (13,none), (34,none)] := by native_decide

-- Cycle E, phase 5
theorem tableE29_5 : tags 29 [(40,51,3),(17,16,1),(16,23,1),(23,40,1),(40,57,3),(19,32,1),(32,29,1)] (29,40,1) =
    [(2,some 17), (5,some 17), (9,some 17), (15,some 17), (21,some 17), (27,some 17)] := by native_decide

-- Cycle Z, phase 1
theorem tableZ13_1 : tags 13 [(43,78,3)] (26,43,1) =
    [(2,none), (11,none)] := by native_decide

-- Cycle Z, phase 0
theorem tableZ43_0 : tags 43 [(26,43,1)] (43,78,3) =
    [(6,none), (37,none)] := by native_decide

-- Cycle F, phase 3
theorem tableF43_3 : tags 43 [(24,29,1),(29,36,1),(36,43,1)] (43,18,1) =
    [(20,none), (28,none), (29,none), (37,none)] := by native_decide

-- Cycle F, phase 7
theorem tableF43_7 : tags 43 [(18,29,1),(29,32,1),(32,43,1)] (43,24,1) =
    [(24,none), (33,none)] := by native_decide

-- Cycle J, phase 1
theorem tableJ19_1 : tags 19 [(32,21,1),(21,34,1),(34,43,1),(43,24,1),(24,29,1),(29,16,1),(16,19,1)] (19,32,1) =
    [(5,none), (12,none)] := by native_decide

-- Cycle J, phase 5
theorem tableJ43_5 : tags 43 [(24,29,1),(29,16,1),(16,19,1),(19,32,1),(32,21,1),(21,34,1),(34,43,1)] (43,24,1) =
    [(5,none), (6,none), (8,none), (9,none), (17,none), (21,some 4), (28,none), (29,none), (36,some 4), (40,none)] := by native_decide
end Recurrence

