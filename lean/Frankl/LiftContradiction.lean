import Std

namespace LiftContradiction

abbrev Row (α : Type) := α → Prop
def join {α : Type} (r s : Row α) : Row α := fun v => r v ∨ s v

-- U can be U_Y alone or the intersection of both partner layers.
theorem stable {α : Type} (D U : Row α → Prop) (W : Row α)
    (dd : ∀ r s, D r → D s → D (join r s))
    (ud : ∀ r s, U r → D s → U (join r s))
    (r s : Row α) (hr : D r ∧ U r ∧ ∀ v, W v → r v) (hs : D s) :
    D (join r s) ∧ U (join r s) ∧ ∀ v, W v → join r s v :=
  ⟨dd _ _ hr.1 hs, ud _ _ hr.2.1 hs, fun v hv => .inl (hr.2.2 v hv)⟩

-- An x-containing lift contains I₀. For each point take a member of Y
-- omitting it, then use the high overlap test. Here use U = U_Y
-- even when the lift is also required to lie in U_X.
theorem full {α : Type} (D U Y : Row α → Prop) (I W : Row α) (x : α)
    (miss : ∀ v, I v → ∃ y, Y y ∧ ¬ y v)
    (dy : ∀ r y, D r → Y y → Y (join r y))
    (uy : ∀ r y, U r → Y y → U (join r y))
    (test : ∀ y, Y y → U y → (∀ v, W v → y v) → y x → ∀ v, I v → y v)
    (r : Row α) (hr : D r ∧ U r ∧ ∀ v, W v → r v) (hx : r x) :
    ∀ v, I v → r v := by
  intro v hv
  obtain ⟨y, hy, hmiss⟩ := miss v hv
  have h := test _ (dy r y hr.1 hy) (uy r y hr.2.1 hy)
    (fun w hw => Or.inl (hr.2.2 w hw)) (Or.inl hx) v hv
  exact Or.resolve_right h hmiss

-- For T = D or Y, join a fixed lift missing v to force x ⇒ v.
theorem dominance {α : Type} (r : Row α) (x v : α) (miss : ¬ r v)
    (T : Row α → Prop) (force : ∀ s, T s → join r s x → join r s v) :
    ∀ s, T s → s x → s v :=
  fun s hs hx => Or.resolve_left (force s hs (.inr hx)) miss

-- g = γ, l = l_Y, y = |U_Y|, c and d count additional high Y
-- overlaps in C and D, low = L₀, size = |R|, nx counts lifts hitting x.
-- extra = 0 for two high collisions, 1 for three with L in both overlaps.
structure Counts where
  a : Nat
  A : Nat
  B : Nat
  b : Nat
  c : Nat
  d : Nat
  r : Nat
  l : Nat
  g : Nat
  y : Nat
  δ : Nat
  ρ : Nat
  Δ : Nat
  low : Nat
  size : Nat
  nx : Nat
  extra : Nat
  bound : extra ≤ 1
  split : c+d+2 = b
  overlap : b+1 ≤ l
  gap : a+b+δ+2+extra ≤ r
  slots : g+y+ρ = A+a+2
  deficit : Δ+b+2*a+1+3*extra = 2*g+2*r+2*l+d
  lifts : y+b+3 ≤ size+g+l+low+extra

-- One comparison for a point of L common to Y. u counts hits in R
-- outside X and Y. t counts all hits in R outside Y.
structure Point (m : Counts) where
  i : Nat
  f : Nat
  q : Nat
  N : Nat
  u : Nat
  t : Nat
  subset : u ≤ t
  supply : m.g+m.r+q+m.d+u+m.ρ ≤ m.B+1+m.b
  reverse : 3*m.B+3*f+m.l ≤ N+m.δ+m.b+m.extra
  forward : N+6+2*m.c+4*i+m.l+m.low+t ≤ 2*m.g+3*q+4*m.a+m.y+3*m.extra

variable {m : Counts}

theorem cap (p : Point m) :
    4*p.i+3*p.f+m.Δ+4*m.ρ+3*p.u+p.t+m.low ≤ 2*m.a+m.A := by
  have := m.split
  have := m.gap
  have := m.slots
  have := m.deficit
  have := p.supply
  have := p.reverse
  have := p.forward
  omega

theorem no_common_point (p : Point m) (hx : p.i = m.a ∧ p.f = m.A) : False := by
  have := cap p
  have := m.gap
  have := m.bound
  have := m.deficit
  omega

-- i' counts hits on new high traces, j counts repeated hits.
structure Tagged (p : Point m) where
  i' : Nat
  e : Nat
  rep : Nat
  j : Nat
  newHits : i' ≤ e ∧ i' ≤ p.u
  repeated : 1 ≤ j ∧ j ≤ p.f ∧ rep ≤ m.A
  abundant : 2*(m.a+e)+m.A+2*j ≤ 4*(p.i+i')+2*p.f+rep
  missing : m.nx+p.i+i'+rep ≤ m.a+e+j+m.low+p.t+1+m.extra

theorem thin (p : Point m) (w : Tagged p) :
    m.low + m.Δ + 4*m.ρ + 3 ≤ m.A ∧ 2*m.nx+2*m.Δ+2 ≤ m.a+2*m.extra := by
  have := cap p
  have := w.newHits
  have := w.repeated
  have := w.abundant
  have := w.missing
  have credit : m.Δ+4*m.ρ+m.low+p.t+w.e+p.f+2*w.j ≤ w.rep := by omega
  omega

-- α indexes varying points of R. The written argument bounds frequencies
-- outside S by nx + γ − 3, and supplies a Point comparison on S.
-- The two minimality witnesses do not have to be the same point.
theorem exclude {α : Type} (S : α → Prop) (freq : α → Nat)
    (p : Point m) (w : Tagged p)
    (abundant : ∃ v, m.size ≤ 2*freq v)
    (outside : ∀ v, ¬ S v → freq v ≤ m.nx+m.g)
    (inside : ∀ v, S v → ∃ s : Point m, freq v ≤ s.i+s.u+m.d+1) : False := by
  have := thin p w
  have := m.bound
  have := m.split
  have := m.overlap
  have := m.gap
  have := m.slots
  have := m.deficit
  have := m.lifts
  have rare : 2*(m.nx+m.g) < m.size := by omega
  obtain ⟨v, hv⟩ := abundant
  have hs : S v := by
    by_cases h : S v
    · exact h
    · have := outside v h
      omega
  obtain ⟨s, hi⟩ := inside v hs
  have := s.subset
  have := cap s
  omega

-- For a varying point v in I₀, each lift hitting v without x
-- supplies four hits in F. The two frequencies share 'both' hits.
theorem reverse_hits (g nx vOnly xOnly both k fv : Nat)
    (maximal : xOnly + both = k) (rare : vOnly + both ≤ k)
    (labels : xOnly + 12 ≤ 4*g) (four : 4*fv ≤ 4*nx + vOnly) :
    fv + 3 ≤ nx + g := by omega

-- Three high collisions and L in both overlaps. Two deletions are
-- available, and every point of L starts with at least three slack.
theorem three_high (r l d n z trimmed δ : Nat)
    (overlaps : 2 ≤ l ∧ 2 ≤ z) (supply : 2*r ≤ d)
    (excess : z+trimmed+δ+3 = r) (high : d+l ≤ 3*n+z+4) :
    2 ≤ n ∧ 4 ≤ d+l := by omega

theorem three_slack (r k g hits losses : Nat)
    (threshold : g+r+3 = k) (old : hits+losses ≤ k)
    (lists : r+2+2+2 ≤ losses) :
    hits+3 ≤ g ∧ (g < hits+4 → hits+losses = k ∧ losses = r+6) := by omega

-- The separate one-high case. h = 2 and s = 1 in the two block
-- inequalities. An omitted point loses three K and two E copies.
theorem one_high (r l d n z trimmed δ : Nat)
    (overlap : 2 ≤ l ∧ l ≤ r) (supply : 2*r ≤ d)
    (excess : z+trimmed+δ+1 = r) (high : d+l ≤ 3*n+z) :
    2 ≤ n ∧ z+trimmed < r ∧ 4 ≤ d+l := by omega

theorem omitted_slack (r k g hits losses : Nat)
    (threshold : g+r+3 = k) (old : hits+losses ≤ k)
    (lists : r+2+3+2 ≤ losses) : hits+4 ≤ g := by omega

end LiftContradiction
