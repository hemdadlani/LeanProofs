import Std

/- Numerical implications for BlockDeletion.md. The set-theoretic
   selection, deletion and the counts used as hypotheses are written proofs. -/
namespace BlockDeletion

theorem supply (n gamma s z l r d t u v k' h : Nat)
    (hk : k' + r + 4 = d + gamma + t)
    (hc : gamma + u + v ≤ t + 2)
    (hx : k' + h + 6 + l + r ≤ 2*(n + gamma + s) + n + u + v + z) :
    h + d + l ≤ 3*n + 2*s + z := by omega

theorem balance (i j h : Nat) (hi : i ≤ h) (hj : j ≤ h) :
    h + max i j ≤ 2*h ∧
    2*h + i + j ≥ (h + max i j) + h ∧
    2*h + i + j + (max i j - i) + (max i j - j) = 2*(h + max i j) := by
  omega

-- a and b count a point's occurrences in the two loss lists.
theorem slack (k k' q l r a b old new : Nat)
    (hk : k' + r + 3 = k) (ho : old ≤ k)
    (hx : new + q + 2 + a + b = old)
    (ha : l ≤ a) (hb : r = b) :
    new + q + l ≤ k' + 1 ∧ (a = r → 1 ≤ q → new + r ≤ k') := by
  omega

theorem enoughHigh (h l r n s d : Nat)
    (hl : 1 ≤ l) (hd : l+r+s ≤ d)
    (he : h + s ≤ r) (hs : h + d + l ≤ 3*n + 2*s + 2)
    (hc : 2*h ≤ l + 2) : h ≤ n := by omega

theorem oneHigh (z r l n d : Nat) (hl : 1 ≤ l)
    (hd : 1+l+r ≤ d) (hz : z ≤ r)
    (hs : 1 + d + l ≤ 3*n + 2 + z) : 1 ≤ n := by omega

theorem three (h l s z trim deficit : Nat)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (hs : 1 ≤ s) (hz : 2 ≤ z)
    (hex : h + s + z + trim + deficit = 5)
    (hone : s = 1 → 2 ≤ h)
    (hmany : z = 2 → 2*h > l + 2 ∨ (s > 1 ∧ 2*h > 3)) :
    h = 2 ∧ l = 1 ∧ s = 1 ∧ z = 2 ∧ trim = 0 ∧ deficit = 0 := by
  omega

-- R has both a D and a C copy. No low Q in A is possible when
-- all elements of the overlap A ∩ U contain a fixed point x of W.
theorem lowPair {α : Type} (A D C U : (α → Prop) → Prop)
    (joinD : ∀ q r, A q → D r → A (fun y => q y ∨ r y))
    (joinC : ∀ q r, A q → C r → U (fun y => q y ∨ r y))
    (x : α) (high : ∀ m, A m → U m → m x)
    (q r : α → Prop) (hq : A q) (hd : D r) (hc : C r)
    (hqx : ¬ q x) (hrx : ¬ r x) : False :=
  (high _ (joinD q r hq hd) (joinC q r hq hc)).elim hqx hrx

-- When l = 1 and K has a low member, lowPair forces all three
-- discarded remainders to be high. The remaining cases use (1) and (3).
theorem four (h l s z trim deficit : Nat)
    (hh : 1 ≤ h) (hl : 1 ≤ l) (hs : 1 ≤ s) (hz : 2 ≤ z)
    (hex : h + s + z + trim + deficit = 6)
    (hone : s = 1 → 2 ≤ h)
    (hmany : z = 2 → 2*h > l + 2 ∨ (s > 1 ∧ 2*h > 4))
    (pair : l = 1 → s < 3 → trim = 3) :
    2 ≤ l ∧ s ≤ 2 ∧ trim = 0 ∧ deficit = 0 ∧
    ((s = 1 ∧ z = 2 ∧ h = 3 ∧ l ≤ 3) ∨
     (s = 1 ∧ z = 3 ∧ h = 2) ∨ (s = 2 ∧ z = 3 ∧ h = 1)) := by
  omega

end BlockDeletion
