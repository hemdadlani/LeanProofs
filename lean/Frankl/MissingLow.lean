import Std

namespace MissingLow

abbrev Row (α : Type) := α → Prop
def join {α : Type} (a b : Row α) : Row α := fun p => a p ∨ b p
def below {α : Type} (a b : Row α) : Prop := ∀ p, a p → b p

-- When deleting all copies of chosen remainders, it suffices for
-- each such remainder to have a point missed by all surviving subsets.
theorem deleteClosed {α : Type} (P removed : Row α → Prop)
    (closed : ∀ a b, P a → P b → P (join a b))
    (witness : ∀ q, P q → removed q →
      ∃ x, q x ∧ ∀ s, P s → ¬ removed s → below s q → ¬ s x)
    (a b : Row α) (ha : P a ∧ ¬ removed a) (hb : P b ∧ ¬ removed b) :
    P (join a b) ∧ ¬ removed (join a b) := by
  have h := closed a b ha.1 hb.1
  refine ⟨h, fun bad => ?_⟩
  obtain ⟨x, hx, miss⟩ := witness _ h bad
  exact Or.elim hx (miss a ha.1 ha.2 (fun _ h => Or.inl h))
    (miss b hb.1 hb.2 (fun _ h => Or.inr h))

-- Restoring a maximal member keeps the trim downward closed even
-- when the underlying layer has already been restricted to survivors.
theorem restoreMax {α : Type} (layer trim : Row α → Prop) (r : Row α)
    (down : ∀ a b, layer a → layer b → below a b → trim b → trim a)
    (maximal : ∀ b, layer b → trim b → below r b → b = r)
    (a b : Row α) (ha : layer a) (hb : layer b) (sub : below a b)
    (remaining : trim b ∧ b ≠ r) : trim a ∧ a ≠ r := by
  refine ⟨down a b ha hb sub remaining.1, fun eq => ?_⟩
  subst a
  exact remaining.2 (maximal b hb remaining.1 sub)

-- A member of D hitting the critical point x must hit p when X
-- misses p somewhere and the only X hits of x are L and H.
theorem forceHit {α : Type} (D X : Row α → Prop) (x p : α)
    (closed : ∀ d s, D d → X s → X (join d s))
    (miss : ∃ s, X s ∧ ¬ s p)
    (test : ∀ s, X s → s x → s p) (d : Row α) (hd : D d) (hx : d x) :
    d p := by
  obtain ⟨s, hs, hp⟩ := miss
  exact Or.resolve_right (test _ (closed d s hd hs) (.inl hx)) hp

-- Two deleted remainders without X copies, j restored Y copies.
-- Each L point is either common to X (its slack covers restorations)
-- or has at least three units of slack. A violation forces equality.
theorem restoreWitness (j slack gained lost : Nat)
    (copies : j ≤ 2) (restored : gained ≤ j)
    (sides : 2 + gained ≤ slack ∨ 3 ≤ slack)
    (violates : slack + lost < 2 + gained) :
    j = 2 ∧ slack = 3 ∧ gained = 2 ∧ lost = 0 := by omega

theorem critical (k threshold freq losses : Nat) (r : Nat)
    (old : freq+losses ≤ k) (drop : threshold+r+3 = k)
    (slack : freq+3 = threshold) (lists : r+6 ≤ losses) :
    freq+losses = k ∧ losses = r+6 := by omega

-- The two comparisons when L is in D. g = |C|, u counts w-only
-- partner hits in U_Y. e and t are the two absentee indicators.
theorem unlabelled (A B a b g r δ q u i f N e t : Nat)
    (gap : a+b+δ+3 ≤ r) (collisions : 3 ≤ g) (exception : e+t ≤ 1)
    (slots : g+r+q ≤ B+2+b+e)
    (reverse : 3*B+3*f ≤ N+δ+1)
    (forward : N+3+4*i ≤ 2*g+2*t+3*q+4*a+u)
    (partner : u+g+b ≤ A+a+2)
    (cases :
      (u+2 ≤ g ∧ a ≤ 2*i ∧ 1 ≤ f) ∨
      (∃ m j : Nat, m+a ≤ r+g ∧ 2*a+A+2*j ≤ 4*i+2*f+m ∧ 1 ≤ j ∧ j ≤ f)) :
    False := by
  rcases cases with high | ⟨m, j, h⟩ <;> omega

-- When L is outside D, X is its own overlap. The critical point
-- comparison uses four distinct copies per high hit except H.
theorem collisionBound (A a r g i both pOnly xOnly k : Nat)
    (total : r = A+a) (high : a ≤ 2*i)
    (rare : both+pOnly ≤ k) (full : both+xOnly = k)
    (four : 4*i ≤ pOnly+4) (outside : xOnly+4*A+12 ≤ 4*g) :
    r+A+4 ≤ 2*g := by omega

-- c counts missing-p absentees, e the absentees in Y outside U_Y.
theorem marker (A B a b g r δ q y l i f N e c : Nat)
    (total : r = A+a) (low : b+δ+3 ≤ A) (base : A+3 ≤ g)
    (partner : g+y ≤ r+2) (high : a ≤ 2*i) (top : 1 ≤ f)
    (slots : g+r+q ≤ B+2+b+e)
    (reverse : 3*B+4*f ≤ N+δ+1)
    (forward : N+3+2*A+4*i+l ≤ 2*g+3*q+4*a+y+2*c)
    (absentees : (e ≤ 1 ∧ c ≤ 1) ∨ (e = 0 ∧ c+l ≤ y ∧ r+A+4 ≤ 2*g)) :
    False := by
  rcases absentees with few | many <;> omega

end MissingLow
