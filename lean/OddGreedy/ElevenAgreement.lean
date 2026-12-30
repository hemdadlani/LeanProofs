import Std

namespace ElevenAgreement

-- v i is the finite valuation of the difference at the i-th entry.
-- Regular windows, C and A₁ cost at least one digit. A₂ is followed
-- by B. A₃ starts a group with successive losses -1, 2, 1, 2.
-- Only the observed part of a group is required.
def WindowRule (v : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i < n →
    v (i+1) + 1 ≤ v i ∨
    (v (i+1) = v i ∧ (i+2 ≤ n → v (i+2) + 2 = v i)) ∨
    (v (i+1) = v i + 1 ∧
      (i+2 ≤ n → v (i+2) + 1 = v i) ∧
      (i+3 ≤ n → v (i+3) + 2 = v i) ∧
      (i+4 ≤ n → v (i+4) + 4 = v i))

theorem initial_agreement (v : Nat → Nat) (n : Nat)
    (obs : ∀ j, j ≤ n → 5 ≤ v j) (rule : WindowRule v n) :
    n + 4 ≤ v 0 := by
  suffices bound : ∀ k i : Nat, i + k = n → k + 4 ≤ v i from
    bound n 0 (Nat.zero_add n)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i endpt
    have hi := obs i (by omega)
    by_cases small : k ≤ 1
    · omega
    rcases rule i (by omega) with one | ⟨_, two⟩ | ⟨_, second, third, last⟩
    · have := ih (k-1) (by omega) (i+1) (by omega)
      omega
    · have := ih (k-2) (by omega) (i+2) (by omega)
      have := two (by omega)
      omega
    · by_cases short : k ≤ 3
      · have := obs (i+k) (by omega)
        rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
        · have := second (by omega)
          omega
        · have := third (by omega)
          omega
      · have := ih (k-4) (by omega) (i+4) (by omega)
        have := last (by omega)
        omega

end ElevenAgreement
