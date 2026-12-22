import Std

namespace OverlapSix

-- At overlap five all excess-one witnesses have a missing side.
-- lX and lY are the two overlap sizes. uX is the partner size on X.
theorem twoHighSupply (g uX uY lX lY t : Nat)
    (hs : (lX = 5 ∨ lY = 5) ∧ 2 ≤ lX ∧ 4 ≤ lY)
    (hg : lY + 1 ≤ g) (hu : lX ≤ uX) (ht : g + uX + uY ≤ t + 2) :
    6 + uY ≤ t ∧ uX + lY < t - uY + lX := by omega

-- Three high K members, comparing the critical point of W with y.
-- a,b count low members on X,Y. N counts w without y.
theorem threeHigh (g uX lX lY a b qY N : Nat)
    (hg : 12 ≤ 4 * (g - 3)) (hx : 2 ≤ lX) (hy : 1 ≤ lY)
    (hs : lX = 5 ∨ lY = 5)
    (ha : g + lY + qY ≤ a + 4) (hb : g + uX ≤ b + 3)
    (hn : N + 3 + lX ≤ 2*g + 3*qY + uX)
    (hf : 3*a + b ≤ N) : False := by omega

-- Two high K members, excess two. Supply is the size of the
-- remaining Y difference after trimming. a counts low members of X.
theorem noSupply (g uX N : Nat) (hg : g + uX ≤ 7) (hx : 2 ≤ uX)
    (hn : N ≤ 4 * (g - 3)) (hf : 3*3 + 1 ≤ N) : False := by omega

theorem positiveSupply (g lY a qY N : Nat) (hy : 2 ≤ lY)
    (ha : g + lY + qY ≤ a + 5)
    (hn : N + 9 ≤ 3*g + qY) (hf : 3*a + 1 ≤ N) : False := by omega

-- The possible triples after FifthOverlap and BlockDeletion, with
-- trimHigh counting high members removed in the first trim.
theorem cases (s z h trimHigh deficit : Nat)
    (hs : 2 ≤ s) (hz : 3 ≤ z) (hh : 1 ≤ h)
    (he : s + z + h + trimHigh + deficit = 7) :
    (s = 3 ∧ z = 3 ∧ h = 1) ∨
    (s = 2 ∧ h = 1) ∨
    (s = 2 ∧ z = 3 ∧ h = 2) := by omega

end OverlapSix
