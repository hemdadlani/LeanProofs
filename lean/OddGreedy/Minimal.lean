import Std

def root3 (m : Nat) : Bool :=
  (List.range m).any fun x => (x*x+3)%m == 0

def possible (a b : Nat) : Bool :=
  decide (1 < b ∧ a < 2*b ∧ 3*b < 2*a ∧ a*b%4 = 2 ∧
    a*b%3 ≠ 0 ∧ Nat.gcd a b = 1) && root3 a && root3 b

theorem minimal :
    ((List.range 44).flatMap fun a =>
      ((List.range a).filter (possible a)).map fun b => (a,b)) = [(43,26)] := by
  decide +kernel

theorem odd_square (k : Nat) : ((2*k+1)^2 + 1)%4 = 2 := by
  have h : (2*k+1)^2 + 1 = 4*(k*k+k)+2 := by grind
  rw [h]
  omega
