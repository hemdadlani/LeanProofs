import Std

namespace OddTraceCounts

-- k is the original half-size rounded down. u and v count ac and bc.
theorem balance (k p t u v gamma ra r : Nat)
    (ha : k = p + 1 + t) (hc : gamma + u + v + p ≤ k)
    (hg : 2 ≤ gamma) (hp : gamma ≤ p) (hr : 1 ≤ ra) (ho : ra ≤ r)
    (hu : ra ≤ u) (hv : r ≤ v) :
    1 + (r - ra) ≤ t - u - ra ∧
    2*p + 2*(t-r) - 1 + (2*r + 4) = 2*k+1 ∧
    2*r+4 ≥ 6 ∧
    2*(gamma-2) + (u-ra) + (v-r) ≤ p+t-r-1 := by
  omega

-- If each of two lists contains the top and every cross pair covers it,
-- one list contains the point everywhere and the other at least once.
theorem transfer (n m old new r left right : Nat)
    (size : n = m + (2*r+4)) (loss : new + 2 + left + right ≤ old)
    (cross : left = r ∨ right = r) (hl : 1 ≤ left) (hr : 1 ≤ right) :
    2*new + n + 2 ≤ 2*old + m := by
  omega

-- Any remainder in an ac layer contained in an a remainder forces
-- the larger remainder to be in the ac layer.
theorem downset {α : Type} (A U : α → Prop) (rel : α → α → Prop)
    (closed : ∀ x y, A x → U y → rel y x → U x)
    {x y : α} (hx : A x ∧ ¬ U x) (hy : A y ∨ U y) (h : rel y x) :
    A y ∧ ¬ U y := by
  have hny : ¬ U y := fun e => hx.2 (closed x y hx.1 e h)
  exact ⟨hy.resolve_right hny, hny⟩

end OddTraceCounts
