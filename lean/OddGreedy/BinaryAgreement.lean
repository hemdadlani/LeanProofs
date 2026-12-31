import Std

namespace BinaryAgreement

-- Test the two congruences for one pair. The signed defect is
-- represented by its residue modulo 2*b, and inv is a⁻¹ there.
def inputs (a inv b c d : Nat) : List Nat :=
  (List.range b).filter fun u =>
    let v := (inv * (u*(u+b)+d)) % (2*b)
    a*inv % (2*b) == 1 && u%2 == 1 && v%2 == 1 &&
      (v*(v+c)+d) % (2*b) == b

theorem residues :
    inputs 13 5 16 11 0 = [7,9] ∧
    inputs 13 5 16 11 30 = [1,15] ∧
    inputs 11 3 8 13 0 = [1,7] ∧
    inputs 11 3 8 13 2 = [3,5] ∧
    inputs 13 5 8 11 0 = [1,7] ∧
    inputs 11 3 16 13 0 = [7,9] := by decide

-- For unequal inputs, after the classes have been identified,
-- a,b,c,d,e are the finite valuations at phases 0,2,4,6,0.
theorem fullBlock (a b c d e : Nat) (first : a = b+3)
    (second : b = c+2) (third : c = d+2) (fourth : d = e+3)
    (oddOutputs : 1 ≤ e) : a = e+10 ∧ 11 ≤ a := by omega

-- For finite valuations of differences, the loss rule is needed
-- only at matching observations. Identical inputs agree forever.
theorem agreement (v : Nat → Nat) (t : Nat)
    (positive : ∀ j, j ≤ t → 1 ≤ v j)
    (loss : ∀ j, j < t → 9 ≤ v j → v j = v (j+1) + 10) :
    (∀ j, j < t → 9 ≤ v j) ↔ 10*t+1 ≤ v 0 := by
  constructor
  · intro obs
    have eq : ∀ j, j ≤ t → v 0 = v j + 10*j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro bound
        have := ih (by omega)
        have := loss j bound (obs j bound)
        omega
    have := eq t (by omega)
    have := positive t (by omega)
    omega
  · intro start
    have eq : ∀ j, j ≤ t → v 0 = v j + 10*j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        intro bound
        have := ih (by omega)
        have := loss j bound (by omega)
        omega
    intro j bound
    have := eq j (by omega)
    omega

end BinaryAgreement
