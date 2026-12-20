import Std

/- Arithmetic in Progressions.md. The analytic inputs are written proofs. -/
namespace Progressions

def bits (n : Nat) := 4*(n/10) + (if 1 ≤ n%10 then 1 else 0) +
  (if 4 ≤ n%10 then 1 else 0) + (if 6 ≤ n%10 then 1 else 0) +
  (if 8 ≤ n%10 then 1 else 0)

theorem discrepancy (n : Nat) :
    2*n ≤ 5*bits n + 1 ∧ 5*bits n ≤ 2*n + 4 := by
  unfold bits
  repeat' split
  all_goals omega

theorem gain (b u : Nat) : 5*(bits (b+u) - bits b) ≤ 2*u+5 := by
  have := discrepancy b
  have := discrepancy (b+u)
  omega

theorem constants :
    13 < 2^576 ∧ 7^2 * 52 * 9 < 8^2 * 6^2 * 11 ∧
    2^7 * 3^10 < 5^10 ∧ 2*(4*9+8*5) < 17*9 ∧
    2^877 < 13^237 ∧
    (237*1536 - 877)*100000 < 26959*877*1536 := by decide +kernel

theorem horizon (n u : Nat) (hn : 1 ≤ n) (hu : u ≤ n) :
    8*((u-2+9)/10)+2 ≤ 4*n+1 := by omega

-- m counts nonzero differences and d is their common residue.
theorem shortAverage : ∀ m d : Fin 13,
    m.val ≠ 0 → d.val ≠ 0 → m.val * d.val % 13 ≠ 0 := by
  decide +kernel

end Progressions
