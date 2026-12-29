import Std

namespace NoExcessOne

abbrev Row (α : Type) := α → Prop
def join {α : Type} (r s : Row α) : Row α := fun v => r v ∨ s v
def below {α : Type} (r s : Row α) : Prop := ∀ v, r v → s v

-- Restoring a maximal member of the trim preserves closure of the
-- single-marker layer under adjoining any unlabelled remainder.
theorem restore {α : Type} (X P I : Row α → Prop) (t : Row α)
    (up : ∀ r s, X r → P s → X (join r s))
    (down : ∀ r s, X r → I s → below r s → I r)
    (maximal : ∀ s, I s → below t s → s = t)
    (r s : Row α) (hr : X r ∧ (¬ I r ∨ r = t)) (hs : P s) :
    X (join r s) ∧ (¬ I (join r s) ∨ join r s = t) := by
  refine ⟨up r s hr.1 hs, ?_⟩
  have h : below r (join r s) := fun _ hv => .inl hv
  rcases hr.2 with hm | he
  · exact .inl (fun hi => hm (down _ _ hr.1 hi h))
  · by_cases hi : I (join r s)
    · exact .inr (maximal _ hi (he ▸ h : below t (join r s)))
    · exact .inl hi

-- If every proper subremainder of Q misses w, no surviving pair can
-- regenerate Q, irrespective of its marker labels.
theorem avoid_deleted {α : Type} (P : Row α → Prop) (Q : Row α) (w : α)
    (peak : Q w) (low : ∀ r, P r → below r Q → r ≠ Q → ¬ r w)
    (r s : Row α) (hr : P r ∧ r ≠ Q) (hs : P s ∧ s ≠ Q) :
    join r s ≠ Q := by
  intro he
  have hw : join r s w := he.symm ▸ peak
  have h : below (join r s) Q := by rw [he]; exact fun _ hv => hv
  rcases hw with h₁ | h₂
  · exact low r hr.1 (fun v hv => h v (.inl hv)) hr.2 h₁
  · exact low s hs.1 (fun v hv => h v (.inr hv)) hs.2 h₂

-- Restore one X copy and remove the unlabelled, X and double copies of Q.
-- k and k' are the old and new thresholds. x and y are new marker counts.
theorem restore_markers (k k' x y : Nat)
    (size : 2*k'+1+3 = 2*k+1+1) (hx : x+2 = k+1) (hy : y+1 = k) :
    k'+1 = k ∧ x = k' ∧ y = k' := by omega

theorem restore_peak (k k' before after gain : Nat)
    (drop : k'+1 = k) (excess : before ≤ k+1) (one : gain ≤ 1)
    (balance : after+3 = before+gain) : after ≤ k' := by omega

-- A point with only one unit of slack cannot occur in the restored copy.
theorem restore_other (k k' before after gain : Nat)
    (drop : k'+1 = k) (slack : before+1 ≤ k) (one : gain ≤ 1)
    (miss : before+1 = k → gain = 0)
    (balance : after ≤ before+gain) : after ≤ k' := by omega

-- Counts for a point common to X but varying in Y. The high overlap
-- sizes are a, b and the total low counts are A, B. The partner U_X
-- has size U. Its u copies and the q copies outside Y in U_Y hit w
-- without the chosen point. N and N' count the two directions in F.
structure Comparison where
  g : Nat
  r : Nat
  a : Nat
  b : Nat
  A : Nat
  B : Nat
  U : Nat
  δ : Nat
  i : Nat
  f : Nat
  u : Nat
  q : Nat
  N : Nat
  N' : Nat
  collisions : 3 ≤ g
  gap : a+b+2+δ ≤ r
  size : U+g ≤ B+b+2
  slots : u+a ≤ U
  supply : g+r+q ≤ A+a+2
  compare : N' ≤ N+δ
  reverse : 3*A+3*f ≤ N'+1
  forward : N+3+4*i ≤ 2*g+3*q+4*b+u

theorem cap (c : Comparison) :
    4*c.i+3*c.f+c.g+3*c.r ≤ 4*c.b+c.u+3*c.a+4+c.δ := by
  have := c.supply
  have := c.compare
  have := c.reverse
  have := c.forward
  omega

-- A high minimum in the projected Y layer.
theorem high_minimum (c : Comparison)
    (few : c.u+2 ≤ c.g) (abundant : c.b ≤ 2*c.i) : False := by
  have := cap c
  have := c.gap
  omega

-- In the other case m counts repeated traces and j their hits.
theorem repeated_traces (c : Comparison) (m j : Nat)
    (repeated : m+c.b+2 ≤ c.r+c.g)
    (tagged : 2*c.b+c.B+2*j ≤ 4*c.i+2*c.f+m) : False := by
  have := cap c
  have := c.gap
  have := c.size
  have := c.slots
  have := c.collisions
  omega

end NoExcessOne
