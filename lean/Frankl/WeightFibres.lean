import Std

namespace WeightFibres

variable {α : Type}

def below (S T : α → Prop) := ∀ x, S x → T x
def join (S T : α → Prop) := fun x => S x ∨ T x
def upper (B V : (α → Prop) → Prop) :=
  (∀ S, V S → B S) ∧ (∀ S T, V S → B T → below S T → V T)

-- The empty, first, second and double tags carry B, V, K and K.
def layer (B V K : (α → Prop) → Prop) (S : α → Prop) (i j : Bool) :=
  if j then K S else if i then V S else B S

theorem layer_closed (B V K : (α → Prop) → Prop)
    (hc : ∀ S T, B S → B T → B (join S T)) (hv : upper B V) (hk : upper B K)
    (S T : α → Prop) (i j u v : Bool)
    (hs : layer B V K S i j) (ht : layer B V K T u v) :
    layer B V K (join S T) (i || u) (j || v) := by
  have member : ∀ (R : α → Prop) (p q : Bool), layer B V K R p q → B R := by
    intro R p q h
    cases q <;> cases p <;> simp [layer] at h
    · exact h
    · exact hv.1 R h
    · exact hk.1 R h
    · exact hk.1 R h
  have b := hc S T (member _ _ _ hs) (member _ _ _ ht)
  have l : below S (join S T) := fun _ hx => Or.inl hx
  have r : below T (join S T) := fun _ hx => Or.inr hx
  cases j <;> cases v <;> cases i <;> cases u <;> simp [layer] at hs ht ⊢
  all_goals first
    | exact b
    | exact hv.2 _ _ hs b l
    | exact hv.2 _ _ ht b r
    | exact hk.2 _ _ hs b l
    | exact hk.2 _ _ ht b r

-- a and A are the sizes of the high and low families. z is the number
-- of low-only traces, v is the number of them carrying the first tag.
theorem tag_sizes (a A z v k n : Nat) (kLe : k ≤ a) (zl : z ≤ A)
    (proper : v < z) (size : 4*(a+A) ≤ n) :
    2*(a+v+k) < 2*a+z+v+2*k ∧ 2*(2*k) < 2*a+z+v+2*k ∧
    2*a+z+v+2*k < n := by omega

-- If v=z we use just B and K. Duplication recovers the four-layer count.
theorem duplicate (a z k b h : Nat)
    (half : a+z+k ≤ 2*(b+h)) :
    2*a+z+z+2*k ≤ 2*(b+b+2*h) := by omega

-- R and J partition the common traces. E consists of extra tagged traces.
-- P and Q partition the low-only traces. A suffix h denotes a hit count.
theorem score (a A i f R J E P Q Rh Jh Eh Ph Qh b c h : Nat)
    (total : A = R+J+P+Q) (hits : f = Rh+Jh+Ph+Qh)
    (bc : b = i+Ph+Qh) (cc : c = i+Ph) (kc : h = Jh+Eh)
    (j : Jh ≤ J) (e : Eh ≤ E) (p : Ph ≤ P)
    (half : 2*a+(P+Q)+P+2*(J+E) ≤ 2*(b+c+2*h)) :
    2*a+A+3*Rh+(J-Jh)+4*(E-Eh)+(P-Ph)+Qh ≤ 4*i+3*f+R+2*E := by
  omega

theorem consequence (D A a m r f j w b : Nat)
    (credit : D+f+2*j ≤ m) (credit2 : A+3*m ≤ 2*a+2*f+2*j)
    (shared : m ≤ A) (top : 1 ≤ j) (cover : D+b+1 ≤ m)
    (gap : a+4 ≤ r) (distance : w/4 < b) :
    2*D+7+w/4 ≤ r := by omega

end WeightFibres
