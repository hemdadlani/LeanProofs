import Std

/-!
Finite checks for FixedStarts.md.
The conditional Fourier bound and the probabilistic claims are written proofs.
-/

namespace FixedStarts

theorem tree :
    2^10 * 11^2 * 13^2 = 20939776 ∧
    16 * 8 * 4 = 512 ∧ 512 * 40898 = 20939776 := by decide +kernel

theorem intervalConstants :
    20939776 < 121^4 ∧ 121^5 < 8^12 ∧
    13 < 2^576 ∧ 7^2 * 32 * 13 < 8^2 * 6^2 * 11 ∧
    20939776^19 < 13^125 ∧ 13^4 > 27^3 := by decide +kernel

theorem delay (n k : Nat) (h : 3000*k + 1152 ≤ n) :
    125 * 24 * k + 2 * 576 ≤ n := by omega

-- Counts at a fixed depth i. Let w = 40898^k, total = 512^(i-r).
-- good counts available extensions of length ≥ k, long counts those
-- of length ≥ k+1, small counts good nodes of height < i.
theorem exactCount (w total good long small : Nat)
    (hlower : 2 * total ≤ 3 * (w * good))
    (hnext : 3 * 40898 * (w * long) ≤ 4 * total)
    (hsmall : 3 * 20939776 * (w * small) ≤ 4 * total) :
    total ≤ 2 * (w * (good - (long + small))) := by
  rw [Nat.mul_sub, Nat.left_distrib]
  omega

end FixedStarts
