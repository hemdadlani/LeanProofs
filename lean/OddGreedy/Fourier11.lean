import Std

/- Numerical comparisons used by Fourier11.md. The inverse branch and
   conditional measure arguments are in the written proof. -/
namespace Fourier11

theorem decay :
    (100 * 69916 * 770)^8 * 11^3 < (99 * 8 * 4^8 * 2^8)^8 ∧
    12800^16 * 11^5 < 4^(8*16) ∧ 11^5 < 4^128 := by decide +kernel

theorem interval :
    20939776 < 1024^3 ∧ 11 < 2^64 ∧ 13 < 2^576 ∧
    (11^9 * 13)^805 > 20939776^1152 ∧
    11^9 * 13 > 2^33 ∧
    (4 * 7 * 8)^2 * 13 < (45 * 6)^2 * 9 ∧
    4 * (64 + 45 * 4) < 1024 := by decide +kernel

theorem delay (i r k a : Nat)
    (h : r + 321*(k+1) + 322*a + 193 ≤ i) :
    r + 322*(k+a) + 192 ≤ i+k ∧
    r + 322*(k+1+a) + 192 ≤ i+k ∧
    r + 322*(k+1+a) + 192 ≤ i+k+1 := by omega

end Fourier11
