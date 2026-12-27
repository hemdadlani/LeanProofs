import Std

namespace PartialDeletion

-- Members are predicates on the original ground set, including markers.
-- R can identify points within each chosen block, with all other
-- points unrelated. It need not be an equivalence relation.
variable {α : Type}
def Closed (F : (α → Prop) → Prop) : Prop :=
  ∀ A B, F A → F B → F (fun x => A x ∨ B x)

def Aligned (R : α → α → Prop) (A : α → Prop) : Prop :=
  ∀ x y, R x y → (A x ↔ A y)

theorem keepBlocks (F : (α → Prop) → Prop) (R : α → α → Prop)
    (hc : Closed F) : Closed (fun A => F A ∧ Aligned R A) := by
  rintro A B ⟨ha,ra⟩ ⟨hb,rb⟩
  exact ⟨hc A B ha hb, fun x y h => or_congr (ra x y h) (rb x y h)⟩

theorem oneBlock (W A : α → Prop) :
    Aligned (fun x y => W x ∧ W y) A ↔
      (∀ x, W x → A x) ∨ (∀ x, W x → ¬ A x) := by
  constructor
  · intro h
    by_cases hit : ∃ x, W x ∧ A x
    · obtain ⟨x,hw,ha⟩ := hit
      exact Or.inl (fun y hy => (h x y ⟨hw,hy⟩).mp ha)
    · exact Or.inr (fun x hx ha => hit ⟨x,hx,ha⟩)
  · rintro (h | h) x y ⟨hx,hy⟩
    · exact ⟨fun _ => h y hy, fun _ => h x hx⟩
    · exact ⟨fun ha => False.elim (h x hx ha), fun ha => False.elim (h y hy ha)⟩

-- n,u,v count deleted remainders and their single-marker copies.
-- q further high remainders have q and tau single-marker copies.
def dropBound (n u v q : Nat) := n+2*q+max u (v-1)

theorem deletion (n u v q τ η g d b m : Nat)
    (size : n+3 ≤ g) (hx : u ≤ n) (hy : v ≤ n)
    (order : τ+1 ≤ q) (qty : q ≤ 2*g+1) (outside : 8*g+60 ≤ d)
    (boundX : n+u+2 ≤ η+q) (boundY : n+v+2 ≤ η+2*q)
    (balance : b = max (u+q) (v+τ)) (threshold : m = n+q+b) :
    2*(n+q)+(u+q)+(v+τ)+(b-(u+q))+(b-(v+τ)) = 2*m ∧
    m+2 ≤ η+3*q+τ ∧ m ≤ dropBound n u v q ∧ m ≤ d := by
  unfold dropBound
  omega

theorem transfer (k m c w low : Nat)
    (wloss : w+m+2 ≤ k+2)
    (lloss : low+c+3 ≤ k) (test : m < c+4) :
    w+m ≤ k ∧ low+m ≤ k := by omega

-- Necessary numerical restriction obtained after applying minimality.
def Obstruction (g n u v η c : Nat) : Prop :=
  ∀ q : Nat, 1 ≤ q → q ≤ 2*g+1 → n+u+2 ≤ η+q →
    n+v+2 ≤ η+2*q → c+4 ≤ dropBound n u v q

theorem multiplicity (g n u v η c t T : Nat)
    (ob : Obstruction g n u v η c)
    (size : n+3 ≤ g) (hx : u < n) (hy : v ≤ n)
    (dup : t < n) (tops : t ≤ T) (hits : 4*T ≤ c)
    (abundant : 4*((t+1)/2) ≤ η) :
    2*T+2*t+2+2*(t%2) ≤ 3*n ∧ (3 ≤ t → 6 ≤ n) := by
  have h := ob (2*(n-t)+1-2*(t%2)) (by omega) (by omega) (by omega) (by omega)
  unfold dropBound at h
  omega

-- f and r are the numbers of forward and reverse remainders.
-- Two fixed forward copies have weights 4,3. The reverse top has
-- weight 4. Every other weight lies between 2 and 4.
theorem twoGroups (g n u v η c f r rev : Nat)
    (ob : Obstruction g n u v η c)
    (size : n+3 ≤ g) (hx : u < n) (hy : v ≤ n)
    (tops : 8 ≤ c) (split : n = f+r)
    (forward : 2 ≤ f ∧ 2*f+3 ≤ η ∧ η+1 ≤ 4*f)
    (back : 2 ≤ r ∧ 2*r+2 ≤ rev ∧ rev ≤ 4*r)
    (gap : rev ≤ η ∧ η ≤ rev+1)
    (labels : η+rev = 2*n+u+v)
    (baseX : 2 ≤ u) (baseY : 3 ≤ v)
    (four : r = 2 → rev = 8 → 3 ≤ u ∧ 4 ≤ v) :
    9 ≤ rev ∧ 6 ≤ n := by
  have h1 := ob 1 (by omega) (by omega)
  have h2 := ob 2 (by omega) (by omega)
  unfold dropBound at h1 h2
  omega

end PartialDeletion
