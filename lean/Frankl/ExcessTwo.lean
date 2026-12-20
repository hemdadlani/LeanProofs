import Std

namespace ExcessTwo

theorem supply (n d l : Nat) (hd : 5+l ≤ d) (hl : 2 ≤ l)
    (hc : d+l ≤ 3*n+3) : 2 ≤ n := by omega

theorem tight (k old new left right m lost : Nat)
    (ho : old ≤ k) (he : new + 5 + left + right = old)
    (hl : 1 ≤ left) (hr : 1 ≤ right) (hc : left = 4 ∨ right = 4)
    (hm : m ≤ 4) (hw : k + lost < new + 7 + m) :
    m = 4 ∧ lost = 0 ∧ left + right = 5 ∧ old = k := by omega

theorem balance (t u v g a : Nat) (ha : 3 ≤ a) (hu : a ≤ u)
    (hg : a + 1 ≤ g) (hc : g+u+v ≤ t+2) : v+5 ≤ t := by omega

theorem impossible (t u v g a b : Nat) (hb : 2 ≤ b)
    (hg : a + 1 ≤ g) (hc : g+u+v ≤ t+2)
    (hi : t+b ≤ u+a+v) : False := by omega

end ExcessTwo
