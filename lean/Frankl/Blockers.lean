import Std

namespace FranklBlockers

section Layers

-- The two propositions record the markers. Every member with the
-- second marker has nonempty remainder, including the doubles.
variable {α : Type}
abbrev Family (α : Type) := (α → Prop) → Prop

def incl (A B : α → Prop) := ∀ x, A x → B x
def cup (A B : α → Prop) := fun x => A x ∨ B x
def upper (P X : Family α) :=
  ∀ A B, X A → P B → incl A B → X B

def member (P X Y : Family α) (A : α → Prop) (i j : Prop) :=
  P A ∧ (i → ¬j → X A) ∧ (j → ¬i → Y A) ∧ (j → ∃ x, A x)

def unionClosed (P X Y : Family α) :=
  ∀ A B i j k l, member P X Y A i j → member P X Y B k l →
    member P X Y (cup A B) (i ∨ k) (j ∨ l)

theorem insertX (P X Y : Family α)
    (closed : ∀ A B, P A → P B → P (cup A B))
    (ux : upper P X) (uy : upper P Y)
    (B : α → Prop) (maximal : ∀ C, P C → incl B C → X C ∨ C = B) :
    unionClosed P (fun A => X A ∨ A = B) Y := by
  have up : upper P (fun A => X A ∨ A = B) := by
    intro A C h hc ha
    rcases h with hx | rfl
    · exact Or.inl (ux A C hx hc ha)
    · exact maximal C hc ha
  intro A C i j k l ha hc
  have h := closed A C ha.1 hc.1
  have left : incl A (cup A C) := fun _ hx => Or.inl hx
  have right : incl C (cup A C) := fun _ hx => Or.inr hx
  refine ⟨h, ?_, ?_, ?_⟩
  · intro ik njl
    rcases ik with hi | hk
    · exact up A _ (ha.2.1 hi (fun hj => njl (.inl hj))) h left
    · exact up C _ (hc.2.1 hk (fun hl => njl (.inr hl))) h right
  · intro jl nik
    rcases jl with hj | hl
    · exact uy A _ (ha.2.2.1 hj (fun hi => nik (.inl hi))) h left
    · exact uy C _ (hc.2.2.1 hl (fun hk => nik (.inr hk))) h right
  · rintro (hj | hl)
    · obtain ⟨x,hx⟩ := ha.2.2.2 hj
      exact ⟨x,left x hx⟩
    · obtain ⟨x,hx⟩ := hc.2.2.2 hl
      exact ⟨x,right x hx⟩

-- Removing all copies of a remainder minimal among those hitting w.
-- The first condition of member restricts both single layers too.
theorem eraseAll (P X Y : Family α) (closed : unionClosed P X Y)
    (Q : α → Prop) (w : α) (hit : Q w)
    (minimal : ∀ A, P A → incl A Q → A w → A = Q) :
    unionClosed (fun A => P A ∧ A ≠ Q) X Y := by
  intro A B i j k l ha hb
  have h := closed A B i j k l ⟨ha.1.1,ha.2⟩ ⟨hb.1.1,hb.2⟩
  refine ⟨⟨h.1, ?_⟩, h.2⟩
  intro eq
  have hw : cup A B w := eq.symm ▸ hit
  rcases hw with hA | hB
  · exact ha.1.2 (minimal A ha.1.1 (by rw [← eq]; exact fun _ hx => .inl hx) hA)
  · exact hb.1.2 (minimal B hb.1.1 (by rw [← eq]; exact fun _ hx => .inr hx) hB)

end Layers

-- Y has a member in D outside the projected X layer.
theorem unblockedSource (g t ux uy y : Nat)
    (bound : g+ux+uy ≤ t+2) (size : y+uy = t)
    (covered : y+3 ≤ g+ux) : False := by omega

-- Add one X copy missing all peaks and delete a Q triple.
theorem replace (k peak otherW ordinary : Nat)
    (high : peak+3 ≤ k+2) (low : otherW+3 ≤ k+1+1)
    (slack : ordinary+3 ≤ k+1) :
    peak+1 ≤ k ∧ otherW+1 ≤ k ∧ ordinary+1 ≤ k := by omega

-- Delete Q and a minimal blocker containing w, then balance Y if necessary.
theorem pair (k peakHit otherW ordinary : Nat)
    (hit : peakHit+5 ≤ k+2) (gap : otherW+3 ≤ k)
    (slack : ordinary+3 ≤ k) :
    peakHit+3 ≤ k ∧ otherW+3 ≤ k ∧ ordinary+3 ≤ k := by omega

-- A maximal missing remainder must hit an M point of slack three.
-- Without such a hit, all L points and exterior points stay rare.
theorem secondTest (k w ordinary : Nat)
    (high : w+6 ≤ k+2+1) (slack : ordinary+4 ≤ k+1) :
    w+3 ≤ k ∧ ordinary+3 ≤ k := by omega

-- Bounds from TraceCredit before using the deletion test or any
-- extra copies. g is |C| and count is the size of the high list.
theorem supply (g A B a b r ly m f j δ count : Nat)
    (high : 2 ≤ b) (ylow : b+1 ≤ ly)
    (excess : a+b+δ+2 ≤ r) (hits : 1 ≤ j ∧ j ≤ f)
    (dup : m ≤ A) (x : 2*m ≤ a+f+j) (y : g+r ≤ B+1+b)
    (trace : 2*g+2*r+2*ly+f+2*j ≤ m+2*a+1+b)
    (avail : a+2 ≤ count+g) :
    4*g+26 ≤ a ∧ 4*g+30 ≤ r ∧ 2*g+1 < count ∧
    6*(g-3)+δ < 3*min A B := by omega

-- Among exceptional remainders, C,P and the y copies are excluded
-- from N. The x copies each increase the required low Y count by one.
theorem revisedTrace (A B N r ly a b δ g uy q c d i f j m x y z : Nat)
    (split : c+d+2 = b)
    (excess : a+b+δ+2 ≤ r)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m)
    (slots : g+uy ≤ A+2+a) (opposite : g+r+q+d+x ≤ B+1+b)
    (lo : 3*B+3*f+ly+5 ≤ N+δ+b)
    (hi : N+6+2*c+4*i+ly+2*z+y ≤ 2*g+3*q+4*a+uy)
    (extra : 26 ≤ 2*z+3*x+y) :
    2*g+2*r+2*ly+d+f+2*j+30 ≤ m+2*a+b := by omega

theorem overlap (A r ly a b g i f j m n : Nat)
    (partials : 6 ≤ n) (full : n+4 ≤ g) (ylow : b+1 ≤ ly)
    (excess : a+b+2 ≤ r) (high : 2 ≤ b)
    (dup : m ≤ A) (hits : i+m ≤ a+j)
    (top : 1 ≤ j) (subset : j ≤ f)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m)
    (trace : 2*g+2*r+2*ly+f+2*j+30 ≤ m+2*a+b) :
    10 ≤ g ∧ 2*g+42+f+2*j ≤ m ∧ 4*g+88 ≤ a ∧
    4*g+92 ≤ r ∧ 132 ≤ r := by omega

end FranklBlockers
