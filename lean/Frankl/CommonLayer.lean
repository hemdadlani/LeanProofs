import Std

namespace CommonLayer

theorem pairSupply (n d l r z : Nat) (hl : 2 ≤ l)
    (hd : 2*r ≤ d) (hz : z+2 ≤ r) (hn : d+l ≤ 3*n+2+z) :
    2 ≤ n := by omega

theorem witness (freq k k' i j hits : Nat)
    (loss : freq + 6 + (k-k'-3) ≤ k) (threshold : k'+3 ≤ k)
    (hi : i ≤ 2) (hj : j ≤ 2)
    (bad : k' + hits < freq + 2 + max i j) :
    freq + 3 = k' ∧ hits = 0 ∧ (i = 2 ∨ j = 2) := by omega

-- a,b count high overlap copies. N counts w without p.
theorem emptyDifference (g ux lx r a b δ N : Nat)
    (size : g + ux ≤ r + 2) (hg : 3 ≤ g) (hl : 2 ≤ lx)
    (hz : a+b+δ+2 ≤ r)
    (upper : N + 9 + 4*lx ≤ 3*g + 4*ux + b)
    (lower : 3*r + 2*r ≤ N + δ + 3*a + 2*b + 1) :
    7 ≤ a+b := by omega

theorem survivingDifference (g uy lx ly r a b δ q A B N : Nat)
    (hg : 3 ≤ g) (hy : ly ≤ uy) (hl : 2 ≤ lx) (hl' : 2 ≤ ly)
    (hr : max lx ly = r) (ha : a ≤ lx)
    (hz : a+b+δ+2 ≤ r)
    (x : g + uy ≤ A + 2 + a) (y : g + lx + q ≤ B + 1 + b)
    (upper : N + 10 + ly ≤ 2*g + 3*q + 4*a + uy)
    (lower : 6*B + 3*A ≤ 2*(N + δ + 2)) :
    7 ≤ a+b := by omega

end CommonLayer
