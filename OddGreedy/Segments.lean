import Std

-- A pair tracks the denominator and its derivative modulo p.
def advance (p a b u : Nat) (state : Nat × Nat) : Nat × Nat :=
  let (d,v) := state
  if (a*u)%p = 1 then ((d*(d+b)*u)%p, (v*(2*d+b)*u)%p)
  else (0,0)

def seg (p b c e ib ic ie y : Nat) :=
  advance p e p ie (advance p c e ic (advance p b c ib (y,1)))

theorem regular_segments :
  seg 11 16 13 16 9 6 9 4 = (3,9) ∧
  seg 11 8 13 8 7 6 7 1 = (6,9) ∧
  seg 13 16 11 8 9 6 5 6 = (5,3) ∧
  seg 13 8 11 16 5 6 9 4 = (10,9) := by decide +kernel

-- Exhaust both possible phases at 13, including the derivative.
theorem all_thirteen :
  ((List.range 13).filter (fun y => (seg 13 16 11 8 9 6 5 y).1 == 5)) = [6,9] ∧
  ((List.range 13).filter (fun y => (seg 13 8 11 16 5 6 9 y).1 == 10)) = [4,11] ∧
  seg 13 16 11 8 9 6 5 9 = (5,10) ∧
  seg 13 8 11 16 5 6 9 11 = (10,4) := by decide +kernel

-- Root lists for both visits to 11, with their formal derivatives.
def elevens (a : Nat) (invA target : Nat) : List (Nat × Nat) :=
  (List.range 11).filterMap fun y =>
    let z := seg 11 a 13 a invA 6 invA y
    if z.1 == target then some (y,z.2) else none

theorem all_eleven :
    elevens 16 9 3 = [(4,9),(5,2)] ∧
    elevens 8 7 6 = [(1,9),(3,6),(6,5),(8,2),(10,0)] := by decide +kernel

-- Compute the singular branch modulo 121 before the division by 11.
theorem singular_eleven :
    (advance 121 8 11 106 (advance 121 13 8 28 (advance 121 8 13 106 (10,1)))).1 = 17 ∧
    (17*(17+16)/11)%11 = 7 := by decide +kernel

