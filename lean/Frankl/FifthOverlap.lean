import Std

namespace FifthOverlap

-- h is the excess, a and b count proper high overlap members,
-- and d is the frequency deficit of the chosen point of W.
def Range (r l a b : Nat) : Prop :=
  r = 5 ∨ (6 ≤ r ∧ r ≤ l + 3 ∧ a + b = 0)

-- In the J = L case, N counts the x-without-w occurrences.
theorem supplyPresent (r l h a b d g u v qU qV N : Nat)
    (scope : Range r l a b) (hl : 2 ≤ l) (hv : r ≤ v)
    (hu : l ≤ u) (hq : qU + 2 ≤ u) (hqg : qU + 3 ≤ g) (hh : 2 ≤ h)
    (hs : a + b = 0 → qU + l ≤ u)
    (hsV : a + b = 0 → qV + r ≤ v)
    (hcapV : N + 9 ≤ 3 * g + qV + a + b + d)
    (hlow : 3 * (h + d) + 5 ≤ N)
    (hcap : N + 9 ≤ 3 * g + qU + a + b + d)
    (he : h + a + b + d + 1 ≤ r) :
    r + 2 + h ≤ g + v ∧
    (r + 2 + h ≤ g + u ∨ (h = 2 ∧ r + 3 ≤ g + u)) := by
  unfold Range at scope
  omega

theorem supplyMissing (r l h a b d g u v q : Nat)
    (scope : Range r l a b) (hl : 2 ≤ l) (hv : r ≤ v)
    (hu : l ≤ u) (hq : q + 3 + h ≤ g)
    (hc : 3 * (h + d) + 1 ≤ 4 * q + a + b + d)
    (he : h + a + b + d + 1 ≤ r) (hh : 2 ≤ h) :
    r + 2 + h ≤ g + v ∧ r + 2 + h ≤ g + u := by
  unfold Range at scope
  omega

theorem balance (i h slack losses : Nat)
    (hi : i ≤ h) (hs : h ≤ slack) (hb : 3 ≤ slack)
    (hd : i ≤ losses ∨ (h = 2 ∧ min i 1 ≤ losses)) :
    h + i ≤ slack + losses := by omega

-- low counts all low members of the side covering x. The two
-- inequalities for N in each alternative come from the layer counts.
theorem impossible (r l h a b d g qU qV low N : Nat)
    (scope : Range r l a b) (hl : 2 ≤ l) (hh : 2 ≤ h)
    (he : h + a + b + d + 1 ≤ r)
    (hc : (g + r + qV ≤ low + 2 + h + a + b ∧
           3 * low ≤ N ∧ N + 9 ≤ 3 * g + qV + b + d) ∨
          (g + l + qU ≤ low + 2 + h + a + b ∧
           3 * low + r + 1 ≤ N + b ∧ N + 9 ≤ 3 * g + qU + a + d)) :
    False := by
  unfold Range at scope
  omega

-- At overlap five with z = 2, one side must occur twice in every
-- initial segment of length h. Check the two resulting counts.
theorem sideB (g u q qU qV lowA lowB : Nat)
    (hg : 3 ≤ g) (hq : q + 1 ≤ g + qV) (hu : qU ≤ u)
    (ha : g + 1 + qV ≤ lowA) (hb : g + u ≤ lowB + 4)
    (hf : 3 * lowA + lowB ≤ 2 * q + qU + qV + 2) : False := by omega

theorem sideA (g u l h q qU qV : Nat)
    (hs : g + u ≤ h + 5) (hl : h ≤ l + 1)
    (hq : q + 1 ≤ g + qU) (hu : qU + l ≤ u)
    (ha : qU ≤ q) (hb : qV ≤ q)
    (hf : 26 ≤ 2 * q + qU + qV + 2) : False := by omega

end FifthOverlap
