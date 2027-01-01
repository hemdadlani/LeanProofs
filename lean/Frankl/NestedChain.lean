import Std

namespace NestedChain

-- A collision above R is R, J or H. Meeting H \ J forces the last.
abbrev Row (α : Type) := α → Prop
def join {α : Type} (r s : Row α) : Row α := fun v => r v ∨ s v

theorem gap {α : Type} (R J H Q : Row α)
    (sub : ∀ v, R v → J v) (meet : ∃ v, Q v ∧ ¬ J v)
    (collision : join Q R = R ∨ join Q R = J ∨ join Q R = H) :
    ∀ v, H v → ¬ R v → Q v := by
  obtain ⟨x, hx, miss⟩ := meet
  have h : join Q R x := .inl hx
  rcases collision with r | j | top
  · rw [r] at h
    exact False.elim (miss (sub x h))
  · rw [j] at h
    exact False.elim (miss h)
  · intro v hv noR
    rw [← top] at hv
    exact Or.resolve_right hv noR

-- In the shared-L case a point of slack two hits just one
-- collision, starts at frequency k and has only two hits on
-- the loss list opposite the full list.
theorem slackTwo (deficit hits other : Nat)
    (top : 1 ≤ hits) (shared : 2 ≤ other)
    (slack : deficit + hits + other = 3) :
    deficit = 0 ∧ hits = 1 ∧ other = 2 := by omega

-- In the short-overlap case the first two high remainders
-- supply m-1 hits apiece when the threshold drops by m.
theorem pairSupply (i j m x y : Nat)
    (bounds : i ≤ 2 ∧ j ≤ 2) (drop : m = 2 + max i j)
    (one : i = 2 → x ≥ 3 ∧ y ≥ 3)
    (two : j = 2 → x ≥ 3 ∧ y ≥ 3) (base : x ≥ 2 ∧ y ≥ 2) :
    m ≤ 4 ∧ m ≤ x+1 ∧ m ≤ y+1 := by omega

-- Counts from NestedTwo. g = |C|, l = l_X, h = l_Y, y = |U_Y|.
-- k counts proper collisions in the Y overlap, d and c count
-- other high members there in D and C respectively.
structure Counts where
  g : Nat
  l : Nat
  h : Nat
  r : Nat
  a : Nat
  b : Nat
  A : Nat
  B : Nat
  k : Nat
  d : Nat
  c : Nat
  e : Nat
  δ : Nat
  ρ : Nat
  y : Nat
  low : Nat
  split : 1+k+d+c = b
  left : a+1 ≤ l
  right : b+1 ≤ h
  base : 3 ≤ g
  slots : y+g+ρ = A+a+2
  excess : a+b+δ+3 ≤ r
  absent : e ≤ k

structure Point (m : Counts) where
  i : Nat
  f : Nat
  u : Nat
  t : Nat
  q : Nat
  N : Nat
  ε : Nat
  τ : Nat
  exception : ε+τ ≤ 1
  subset : u ≤ t
  Bbound : m.g+m.l+q+u+m.d+m.k+m.ρ ≤ m.B+2+m.b+m.e+ε
  forward : N+2*m.c+3*m.k+4*i+m.h+t+m.low ≤ 2*m.g+2*τ+3*q+4*m.a+m.y
  reverse : 3*m.B+3*f+m.h ≤ N+m.δ+m.b

variable {m : Counts}

-- The unweakened comparison with all exceptional terms retained.
theorem comparison (p : Point m) :
    4*p.i+3*p.f+2*m.g+3*m.l+2*m.h+4*m.k+m.d+4*m.ρ+3*p.u+p.t+m.low ≤
    4*m.a+m.A+m.r+7+m.b+3*m.e+3*p.ε+2*p.τ := by
  have := p.Bbound
  have := p.forward
  have := p.reverse
  have := m.slots
  have := m.split
  have := m.excess
  omega

theorem orientation (p : Point m) (rep j : Nat)
    (tag : 2*m.a+m.A+2*j ≤ 4*p.i+2*p.f+rep)
    (repeated : rep ≤ m.a ∧ 1 ≤ j ∧ j ≤ p.f)
    (long : m.r = m.l ∨ m.r = m.h) :
    m.l = m.r ∧ m.h < m.r := by
  have := comparison p
  have := p.exception
  have := m.absent
  have := m.left
  have := m.excess
  have := m.base
  omega

-- Once J lies in both partner layers one exception is saved.
def Strong (m : Counts) (Δ : Nat) : Prop :=
  m.l = m.r ∧ m.e+1 ≤ m.k ∧
  Δ+2*m.a+7+m.b = 2*m.g+2*m.r+2*m.h+m.k+m.d

theorem cap (p : Point m) (Δ : Nat) (s : Strong m Δ) :
    4*p.i+3*p.f+Δ+4*m.ρ+3*p.u+p.t+m.low ≤ 2*m.a+m.A := by
  have := comparison p
  have := p.exception
  unfold Strong at s
  omega

theorem reverseHits (g both xOnly vOnly k lifts : Nat)
    (critical : k ≤ both+xOnly+1) (rare : both+vOnly ≤ k)
    (outside : xOnly+12 ≤ 4*g) (copies : 4*lifts ≤ vOnly) :
    lifts+3 ≤ g := by omega

-- The first tagged point gives lowCredit and thin. A second point
-- comes from removing the common intersection from the lift family.
theorem liftContradiction (Δ size nx : Nat) (s : Strong m Δ)
    (lowCredit : m.low+Δ+4*m.ρ+3 ≤ m.A)
    (thin : 2*nx+2*Δ ≤ m.a)
    (count : m.a+m.A+3+m.b ≤ size+2*m.g+m.ρ+m.h+m.low)
    (abundant : size ≤ 2*(nx+m.g) ∨
      ∃ p : Point m, 1 ≤ p.f ∧ size ≤ 2*(p.i+p.u+m.k+m.d)) :
    False := by
  have := m.base
  have := m.right
  have := m.split
  have := m.excess
  have strong := s
  unfold Strong at strong
  rcases abundant with outside | ⟨p, hf, hp⟩
  · omega
  · have := cap p Δ s
    have := p.subset
    omega

-- In the extra-hit case, if all Y members in D contained V, a
-- point of V would give this impossible comparison against w.
theorem extraHit (m : Counts) (q N : Nat)
    (slots : m.g+m.r+q ≤ m.B+2+m.b)
    (forward : N+9 ≤ 3*m.g+3*q+m.y)
    (reverse : 3*m.A+3*m.B+8 ≤ N+m.δ+3*m.g) : False := by
  have := m.slots
  have := m.excess
  omega

-- The proper high hit Z leaves a block V. Two lifts containing x
-- agree if they have the same trace and the same bit on V.
theorem sameLift {α : Type} (a b S V : Row α)
    (fixed : ∀ z, ¬ S z → ¬ V z → a z ∧ b z)
    (trace : ∀ z, S z → (a z ↔ b z))
    (bit : ∀ z, V z → (a z ↔ b z)) : a = b := by
  funext z
  apply propext
  by_cases hs : S z
  · exact trace z hs
  by_cases hv : V z
  · exact bit z hv
  obtain ⟨ha, hb⟩ := fixed z hs hv
  exact ⟨fun _ => hb, fun _ => ha⟩

-- In NestedPairs J saves three units, with no absentee penalty.
theorem pairCap (p : Point m) (Δ : Nat)
    (long : m.l = m.r) (saved : m.e+1 ≤ m.k)
    (present : p.ε+p.τ = 0)
    (value : Δ+2*m.a+4+m.b = 2*m.g+2*m.r+2*m.h+m.k+m.d) :
    4*p.i+3*p.f+Δ+4*m.ρ+3*p.u+p.t+m.low ≤ 2*m.a+m.A := by
  have := comparison p
  omega

-- pairs counts all double fibres of the projection deleting V.
-- For s in S, the double fibre of Z,H restores at least one hit.
theorem duplicatePairs (m : Counts) (Δ size n pairs : Nat)
    (value : Δ+2*m.a+4+m.b = 2*m.g+2*m.r+2*m.h+m.k+m.d)
    (b3 : 3 ≤ m.b)
    (credit : m.low+Δ+4*m.ρ+3 ≤ m.A)
    (thin : 2*n+2*Δ ≤ m.a)
    (count : m.a+m.A+4+m.b ≤ size+2*m.g+m.ρ+m.h+m.low)
    (abundance : size+6 ≤ pairs+2*(n+m.g) ∨
      ∃ i u : Nat, size+2 ≤ 2*(i+u+m.k+m.d)+pairs ∧
        4*(i+u)+3+Δ+4*m.ρ+m.low ≤ 2*m.a+m.A) :
    2*m.r+m.h+5+3*m.ρ ≤ pairs+2*m.a+m.k+m.d ∧
      2*m.b+13 ≤ pairs ∧ 19 ≤ pairs := by
  have := m.excess
  have := m.right
  have := m.base
  have := m.split
  rcases abundance with outside | ⟨i,u,h⟩ <;> omega

-- If all the low members of Y hit v, every high member of Y
-- outside the overlap missing v must be in the trim.
theorem lowWitness (m : Counts) (q N trimmed : Nat)
    (low : m.r ≤ m.A+m.a)
    (limit : trimmed+m.a+m.b+m.δ+3 ≤ m.r)
    (slots : m.g+m.r+q ≤ m.B+2+m.b+trimmed)
    (forward : N+9 ≤ 3*m.g+3*q+m.y+trimmed+m.b)
    (reverse : 3*m.A+3*m.B ≤ N+m.δ+1) : False := by
  have := m.slots
  omega

-- The two low witnesses are in D and respectively in Y and U_Y.
-- Their join with a low D member lies in the low overlap.
theorem lowForcesBlock {α : Type} (x v : α) (a b t : Row α)
    (missA : ¬ a v) (missB : ¬ b v)
    (onlyLowHit : join (join a b) t x → join (join a b) t v)
    (hit : t x) : t v := by
  have hv := onlyLowHit (.inr hit)
  exact Or.resolve_left hv (fun h => h.elim missA missB)

-- Every surviving subrow of the chosen row omits a fixed point.
theorem noRegeneration {α : Type} (x : α) (T a b : Row α)
    (hit : T x)
    (missA : (∀ z, a z → T z) → ¬ a x)
    (missB : (∀ z, b z → T z) → ¬ b x) : join a b ≠ T := by
  intro eq
  have ha : ∀ z, a z → T z := fun z hz => by rw [← eq]; exact .inl hz
  have hb : ∀ z, b z → T z := fun z hz => by rw [← eq]; exact .inr hz
  rw [← eq] at hit
  exact hit.elim (missA ha) (missB hb)

-- Two deletions and single-marker balancing. The loss on W covers
-- excess two, and the slack and losses on L cover the threshold drop.
theorem lastDeletion (i j d w slack hits : Nat)
    (singles : i ≤ 2 ∧ j ≤ 2) (drop : d = 2 + max i j)
    (onW : 4+i+j ≤ w)
    (onL : 4 ≤ slack ∨ (3 ≤ slack ∧ 2 ≤ hits)) :
    d ≤ 4 ∧ d+2 ≤ w ∧ d ≤ slack+hits := by omega

-- OneCommon.md. A peak without v has at most five possible labels.
theorem peakWitness (A δ outside : Nat) (low : δ+4 ≤ A)
    (few : outside ≤ 3) (rare : 4*A+1 ≤ 5*outside+δ) : False := by
  omega

-- Balance j single copies by j hits throughout H minus R.
theorem balancedPair (j slack hits : Nat) (copies : j ≤ 2)
    (coverage : (2 ≤ slack ∧ j ≤ hits) ∨
      (3 ≤ slack ∧ (j = 2 → 1 ≤ hits)) ∨ 4 ≤ slack) :
    2+j ≤ slack+hits := by omega

theorem oneCommon (A a B b r g q i f d N rev δ : Nat)
    (long : r = A+a) (low : b+δ+3 ≤ A) (base : A+3 ≤ g)
    (length : 7 ≤ r) (slots : d+b ≤ 4)
    (abundant : a ≤ 2*i) (top : 1 ≤ f)
    (count : g+r+q ≤ B+3+b)
    (forward : N+2*A+4*i ≤ 2*g+3*q+4*a+3*d+2)
    (reverse : 3*B+4*f ≤ rev+1) :
    N+δ < rev := by omega

-- CommonPartner.md retains the unused surplus from the abundant point.
theorem partnerBounds (A a b r g l d i δ : Nat)
    (size : r = A+a) (slots : g+d+l ≤ r+2)
    (low : b+δ+3 ≤ A) (base : A+3 ≤ g)
    (top : 1 ≤ b) (overlap : b+1 ≤ l) (abundant : a ≤ 2*i)
    (comparison : g+r+4*A+4*i ≤ 3*b+8+3*d+δ+2*a) :
    4*b+15+5*δ ≤ 2*d ∧ 10 ≤ d ∧
    3*b+8+d+δ+2*a < g+r+4*A+4*i ∧
    g < i+A ∧ g < a-i+A+3 := by omega

theorem extraReverse (i A g : Nat)
    (reverse : 4*i+4*A+12 ≤ 4*g+5+8) : i+A ≤ g := by omega

-- Keep all misses of s and a final segment of the hits.
def retained {α : Type} (F U : Row α → Prop) (s : α) (Q : Row α) : Prop :=
  F Q ∧ (Q s → U Q)

theorem retainedClosed {α : Type} (F U : Row α → Prop) (s : α)
    (closed : ∀ P Q, F P → F Q → F (join P Q))
    (upper : ∀ P Q, U P → F Q → Q s → (∀ z, P z → Q z) → U Q)
    (P Q : Row α) (hp : retained F U s P) (hq : retained F U s Q) :
    retained F U s (join P Q) := by
  have h := closed P Q hp.1 hq.1
  refine ⟨h, fun hit => ?_⟩
  rcases hit with p | q
  · exact upper P _ (hp.2 p) h (.inl p) (fun _ hz => .inl hz)
  · exact upper Q _ (hq.2 q) h (.inr q) (fun _ hz => .inr hz)

-- A high miss of y in X suffices, even without a D copy.
theorem transferHit {α : Type} (x y : α) (P Q : Row α)
    (miss : ¬ P y) (force : join P Q x → join P Q y)
    (hit : Q x) : Q y :=
  Or.resolve_left (force (.inr hit)) miss

theorem missCount (n g A b l δ : Nat)
    (comparison : 4*g+2*A+3*l ≤ 4*n+3*b+14+δ)
    (low : b+δ+3 ≤ A) (top : 1 ≤ b) (overlap : b+1 ≤ l) :
    g ≤ n := by omega

theorem trimmedContradiction (n g A hits : Nat)
    (many : g ≤ n) (abundant : n+(n-1) ≤ 2*hits)
    (reverse : 4*hits+4*A+12 ≤ 4*g+8) : False := by omega

-- ShortCoverage.md. The shorter overlap has only high members.
theorem shortSupply (a b r d n : Nat)
    (long : a+b+3 ≤ r) (size : 2*r ≤ d)
    (supply : d ≤ 3*n+4+a) (tops : 1 ≤ a ∧ 1 ≤ b) :
    r+b ≤ 3*n+1 ∧ 2 ≤ n := by omega

-- Restore at most j copies hitting a point after two base deletions.
-- Outside R all j lost singles hit it. In R the original slack
-- covers either two restorations or all the hits in the trim.
theorem shortRestore (j restored lost slack trimHits : Nat)
    (count : restored ≤ j ∧ j ≤ 2 ∧ restored ≤ trimHits)
    (coverage : (2 ≤ slack ∧ j ≤ lost) ∨ 4 ≤ slack ∨
      3+trimHits ≤ slack) :
    2+restored ≤ slack+lost := by omega

theorem shortComparison (a b r s δ g i f B q u ε τ N rev : Nat)
    (excess : r = a+b+s+δ+3) (abundant : a ≤ 2*i) (top : 1 ≤ f)
    (exception : ε+τ ≤ 1) (slots : g+r+q ≤ B+2+b+ε)
    (reverse : 3*B+3*f ≤ rev+1)
    (forward : N+4*i ≤ 2*g+2*τ+3*q+4*a+u) (partner : u+1 ≤ g) :
    N+δ+a+3+2*δ+3*s ≤ rev ∧ N+δ < rev := by omega

-- TrimMisses.md. Swap a maximal trimmed member for a minimal
-- survivor that does not contain it, in the same difference family.
def below {α : Type} (A B : Row α) : Prop := ∀ v, A v → B v

theorem swapTrim {α : Type} (D I : Row α → Prop) (S T : Row α)
    (down : ∀ A B, D A → I B → below A B → I A)
    (maximal : ∀ B, I B → below S B → B = S)
    (minimal : ∀ A, D A → ¬ I A → below A T → A = T)
    (separate : ¬ below S T)
    (A B : Row α) (mem : D A) (sub : below A B)
    (keep : (I B ∧ B ≠ S) ∨ B = T) :
    (I A ∧ A ≠ S) ∨ A = T := by
  rcases keep with ⟨hb, ne⟩ | rfl
  · exact .inl ⟨down A B mem hb sub, fun eq => ne (maximal B hb (eq ▸ sub))⟩
  · by_cases ha : I A
    · exact .inl ⟨ha, fun eq => separate (eq ▸ sub)⟩
    · exact .inr (minimal A mem ha sub)

-- EraseHigh.md. Joining a low member preserves the distinction
-- between two remainders that differ at a point of W.
theorem preserveFibre {α : Type} (A B S : Row α) (w : α)
    (ha : A w) (hb : ¬ B w) (low : ¬ S w) :
    join A S ≠ join B S := by
  intro eq
  have hit : join A S w := .inl ha
  rw [eq] at hit
  exact hit.elim hb low

-- A singleton fibre at V reflects inclusion below V by taking a union.
def eraseBlock {α : Type} (W A : Row α) : Row α :=
  fun x => A x ∧ ¬ W x

theorem eraseReflect {α : Type} (W V T : Row α)
    (unique : eraseBlock W (join V T) = eraseBlock W V → join V T = V)
    (sub : below (eraseBlock W T) V) : below T V := by
  have eq : eraseBlock W (join V T) = eraseBlock W V := by
    funext x
    apply propext
    constructor
    · rintro ⟨h, miss⟩
      exact ⟨h.elim id (fun t => sub x ⟨t, miss⟩), miss⟩
    · rintro ⟨h, miss⟩
      exact ⟨.inl h, miss⟩
  intro x hx
  have hit : join V T x := .inr hx
  rw [unique eq] at hit
  exact hit

-- Counts before the last deletion. For a point missed by X, either
-- the ordinary bound suffices up to one hit or all base losses hit it.
theorem eraseSlack (n i j d f m : Nat)
    (loss : 1 ≤ i ∧ i ≤ n ∧ j ≤ n) (drop : n+i ≤ 6)
    (cost : m = n + max i j) (trim : 4 ≤ d) (tops : 2 ≤ f) :
    n ≤ d+i ∧ m ≤ 2*n ∧ (i = 1 ∧ f < 6 ∨ m ≤ f+6) := by omega

theorem eraseDelete (u v n m : Nat)
    (singles : u ≤ 1 ∧ v ≤ 1) (cost : m ≤ 2*n) :
    1+max u v ≤ 2 ∧ (1+max u v)+1 ≤ 2+u+v ∧
      m+(1+max u v) ≤ 1+2*n+2 := by omega

-- SevenLosses.md. A shortage of trim images leaves precisely one
-- further X deletion after restoring the entire shorter layer.
theorem sevenShortage (n i j allY d : Nat)
    (sizes : 1 ≤ i ∧ n ≤ 6 ∧ 4 ≤ d ∧ allY ≤ n)
    (images : allY ≤ d+j) (short : d+j-allY < j-i) :
    n = 6 ∧ i = 1 ∧ d = 4 ∧ allY = 6 ∧ allY-d = i+1 := by omega

-- If all fibres of size at least two contain q, all erasure
-- losses hit q. The second alternative counts before trimming.
theorem sevenOmitted (n i j m : Nat)
    (cost : (4 ≤ n ∧ 1 ≤ i ∧ 1 ≤ j ∧ m = n+max i j) ∨
      (n = 6 ∧ i = 1 ∧ j = 6 ∧ m = 12)) :
    m+6 ≤ 1+2*n+i+j := by omega

theorem threeAfterErasure (u v : Nat) (singles : u ≤ 3 ∧ v ≤ 3) :
    3+max u v ≤ 6 ∧ (3+max u v)+3 ≤ 6+u+v := by omega

-- An initial segment among the remainders hitting p cannot be regenerated.
theorem deleteHitSegment {α : Type} (P I : Row α → Prop) (p : α)
    (hit : ∀ V, I V → V p)
    (down : ∀ S V, P S → S p → I V → below S V → I S)
    (A B : Row α) (ha : P A) (hb : P B) (ka : ¬ I A) (kb : ¬ I B) :
    ¬ I (join A B) := by
  intro del
  rcases hit _ del with h | h
  · exact ka (down A _ ha h del (fun _ h' => .inl h'))
  · exact kb (down B _ hb h del (fun _ h' => .inr h'))

theorem variableDrop (s u v : Nat) (copies : u ≤ s ∧ v ≤ s) :
    s+max u v ≤ 2*s ∧ (s+max u v)+(s+min u v) = 2*s+u+v := by omega

-- A point of M with small slack forces enough proper D members
-- meeting M when the longer single has i-1 pairs missing the point.
theorem fiveSupply (i g D c ux uy r t : Nat)
    (range : 4 ≤ i ∧ i ≤ 5)
    (size : t ≤ D ∧ c+ux+uy ≤ t+2 ∧ 6 ≤ r ∧ r+2*(i-1) ≤ ux)
    (count : D+c+t+2*(i-1)+2 ≤
      2*(g+c)+t+(g+2+uy)+6) : i ≤ g := by omega

-- Three losses through an omitted point protect it.
theorem omittedThree (i u v w : Nat)
    (hits : 3 ≤ u ∧ u+i ≤ v+5 ∧ 1 ≤ w) :
    5+i+4 ≤ 4+2*u+v+w := by omega

theorem lowTrace {α : Type} (B C S T L V : Row α) (x y : α)
    (bc : below B C) (cs : below C S)
    (cover : join S T = L) (hx : L x ∧ ¬ S x) (hy : L y ∧ ¬ S y)
    (shape : join B V = B ∨ join B V = C ∨ join B V = S ∨
      join B V = T ∨ join B V = L) : V x ↔ V y := by
  have tx : T x := Or.resolve_left (show join S T x by rw [cover]; exact hx.1) hx.2
  have ty : T y := Or.resolve_left (show join S T y by rw [cover]; exact hy.1) hy.2
  have cx : ¬ C x := fun h => hx.2 (cs x h)
  have cy : ¬ C y := fun h => hy.2 (cs y h)
  have bx : ¬ B x := fun h => cx (bc x h)
  have by' : ¬ B y := fun h => cy (bc y h)
  have same : join B V x ↔ join B V y := by
    rcases shape with h|h|h|h|h <;> rw [h] <;> simp [bx, by', cx, cy, hx, hy, tx, ty]
  simpa [join, bx, by'] using same

-- The projected difference supplies at least three successive minima.
theorem balanceSupply (t c ux uy r excluded j : Nat)
    (layers : c+ux+uy ≤ t+2 ∧ 3 ≤ c ∧ r+6 ≤ ux)
    (limits : excluded ≤ 2 ∧ j ≤ 2) :
    5 ≤ t-uy-r-excluded ∧ 3 ≤ 5-j := by omega

-- R points hitting just two losses in the base and longer single.
theorem balanceSlack (w deleted trimHits : Nat) (top : 1 ≤ w)
    (protectedPoint : 3 ≤ deleted ∨ 2 ≤ w ∨ 1 ≤ trimHits) :
    10+2 ≤ 4+trimHits+4+2+w+deleted ∧
    (3 ≤ deleted → 10+4 ≤ 4+trimHits+4+2+w+deleted) := by omega

end NestedChain
