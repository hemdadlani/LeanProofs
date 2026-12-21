import Std

namespace ExcessThree

-- The B difference has enough members for all balancing deletions.
theorem supply (t u v g : Nat) (hg : 7 ≤ g) (hu : 2 ≤ u)
    (ht : g + u + v ≤ t + 2) : v + 4 + 3 ≤ t := by omega

-- i,j are single-marker copies of the three remainders. The witness
-- has slack at least four and loses every balancing copy from B.
theorem secondSide (i j slack lost : Nat)
    (hs : 4 ≤ slack) (hb : i ≤ j + lost)
    (hw : slack + lost < 3 + max i j) : 2 ≤ j := by omega

-- lowA and lowB exclude L, highA and highB exclude H. The q exceptional
-- remainders have qU and qV copies in the two additional layers.
theorem frequencyContradiction (g t u v lowA lowB highA highB q qU qV : Nat)
    (ht : g + u + v ≤ t + 2)
    (ha : lowA + highA + 2 + u = t) (hb : lowB + highB + 2 + v = t)
    (hv : highA + 4 + qV ≤ v + 1) (hB : highB ≤ 1) (hu : 2 + qU ≤ u)
    (hq : q + 3 ≤ g) (hUq : qU ≤ q) (hVq : qV ≤ q)
    (hcross : 8 + 3 * lowA ≤ 2 * q + qU + qV ∨
              8 + 3 * lowB ≤ 2 * q + qU + qV) : False := by omega

end ExcessThree
