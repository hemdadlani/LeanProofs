import Std

namespace TraceRestriction

variable {α : Type}
def below (S U : α → Prop) := ∀ x, S x → U x
def union (S T : α → Prop) := fun x => S x ∨ T x
def closed (F : (α → Prop) → Prop) :=
  ∀ S T, F S → F T → F (union S T)

-- I is an initial segment among traces not contained in U.
theorem restrict_family (F I : (α → Prop) → Prop) (U : α → Prop)
    (hc : closed F) (outside : ∀ S, I S → ¬ below S U)
    (initial : ∀ S T, F S → ¬ below S U → I T → below S T → I S) :
    closed (fun S => F S ∧ ¬ I S) := by
  rintro S T ⟨hs,ns⟩ ⟨ht,nt⟩
  refine ⟨hc S T hs ht, ?_⟩
  intro h
  have su : below S U := by
    apply Classical.byContradiction
    exact fun hn => ns (initial S _ hs hn h (fun _ hx => Or.inl hx))
  have tu : below T U := by
    apply Classical.byContradiction
    exact fun hn => nt (initial T _ ht hn h (fun _ hx => Or.inr hx))
  exact outside _ h (fun x hx => hx.elim (su x) (tu x))

-- The uniform cap uses only the counts valid for every varying point.
theorem uniform (A B N r ly a b δ g uy q c d i f x y z : Nat)
    (split : c+d+2 = b) (high : 2 ≤ b) (ylow : b+1 ≤ ly)
    (excess : a+b+δ+2 ≤ r)
    (slots : g+uy ≤ A+2+a) (opposite : g+r+q+d+x ≤ B+1+b)
    (lo : 3*B+3*f+ly+5 ≤ N+δ+b)
    (hi : N+6+2*c+4*i+ly+2*z+y ≤ 2*g+3*q+4*a+uy)
    (extra : 26 ≤ 2*z+3*x+y) :
    4*i+3*f+(2*g+42) ≤ 2*a+A := by omega

-- Natural subtraction is truncated at zero.
theorem keep (a m c b : Nat) (enough : c+2 ≤ m)
    (inside : m ≤ b+c) (total : b ≤ a) :
    a+1-2*b ≤ a-b ∧ a-(a+1-2*b) < 2*b ∧
    a+1-2*b ≤ a+1-2*(m-c) := by omega

theorem cutoff (D A a m c k i f h : Nat)
    (hits : a ≤ 2*i+h) (notSparse : k+1 ≤ f)
    (deleted : h ≤ a+1-2*(m-c)) (cap : 4*i+3*f+D ≤ 2*a+A) :
    D+3*(k+1) ≤ A+2*(a+1-2*(m-c)) := by omega

theorem witness (D A a m i f j : Nat)
    (cap : 4*i+3*f+D ≤ 2*a+A)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m) (hits : i+m ≤ a+j) :
    D+f+2*j ≤ m ∧ A+3*m ≤ 2*a+2*f+2*j := by omega

-- The next hypotheses come from different witnesses in the paper.
theorem exclude (g D A a m r f j c : Nat)
    (base : 10 ≤ g) (deficit : D = 2*g+42)
    (prev : 2*D+4 ≤ a) (gap : a+4 ≤ r)
    (hits : 1 ≤ j ∧ j ≤ f) (shared : m ≤ A)
    (credit : D+f+2*j ≤ m ∧ A+3*m ≤ 2*a+2*f+2*j)
    (one : c ≤ 1)
    (cut : c+2 ≤ m → D+6 ≤ A+2*(a+1-2*(m-c)))
    (high : ∃ i f' : Nat, 1 ≤ f' ∧ a ≤ 2*i ∧ 4*i+3*f'+D ≤ 2*a+A)
    (both : ∃ i f' j' : Nat, 1 ≤ j' ∧ f'+m ≤ A+j' ∧
        a+A+2*j' ≤ 2*(i+f')+m ∧ 4*i+3*f'+D ≤ 2*a+A) :
    4*g+90 ≤ a ∧ 4*g+94 ≤ r ∧ 134 ≤ r := by
  obtain ⟨u,v,hv,hhi,hhc⟩ := high
  obtain ⟨s,t,l,hl,hf,hbi,hbc⟩ := both
  have he : a ≠ 2*D+4 := by omega
  have ho : a ≠ 2*D+5 := by omega
  omega

end TraceRestriction
