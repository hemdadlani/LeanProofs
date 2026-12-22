import Std

/- Numerical steps in UniformExcess.md and SixSplit.md.
   The family structure, deletions and counting bounds are hypotheses. -/
namespace UniformExcess

theorem twoHigh (y g u : Nat) (hu : 1 ≤ u)
    (hY : y + 2 ≤ g) (ht : g + u ≤ y + 2) : False := by omega

theorem supply (r g u l : Nat) (hu : l ≤ u)
    (h : 3*r + 6 + l ≤ 3*g + u) : r + 2 + l ≤ g + u := by omega

-- N counts occurrences of w without y.
theorem threeCopies (r g u lx ly q a b N δ : Nat)
    (hg : 3 ≤ g) (hl : r + 1 ≤ lx + ly) (hy : 1 ≤ ly)
    (hd : δ + 5 ≤ r) (ha : g + ly + q ≤ a + 4) (hb : g + u ≤ b + 3)
    (hw : N + 3 + lx ≤ 2*g + 3*q + u)
    (hf : 3*a + b ≤ N + δ) : False := by omega

-- At overlap six, the two proper high copies are together or split.
theorem together (g lx ly q a N : Nat)
    (hr : max lx ly = 6) (hy : 1 ≤ ly) (hx : 3 ≤ lx)
    (ha : 3 ≤ a) (hw : N + 9 ≤ 3*g + q) (hf : 3*a + lx ≤ N + 2)
    (cases : (g + lx ≤ 8 ∧ q + 3 ≤ g) ∨ g + ly + q ≤ a + 5) :
    False := by omega

theorem splitSupply (g u l : Nat) (hl : 2 ≤ l) (hu : l ≤ u)
    (h₁ : 30 ≤ 5*g) (h₂ : 27 + l ≤ 4*g + u) : 8 < g + u := by omega

theorem split (g lx ly qx qy a b N : Nat)
    (hg : 6 ≤ g) (hx : 2 ≤ lx)
    (ha : g + ly + qy ≤ a + 5) (hb : g + lx + qx ≤ b + 4)
    (hw : N + 2 ≤ 2*g + 3*(qx + qy))
    (hf : 3*(a+b) + 4 ≤ N + 3*ly) : False := by omega

end UniformExcess
