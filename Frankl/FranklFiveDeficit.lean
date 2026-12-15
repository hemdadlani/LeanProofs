import FranklFiveExterior

set_option autoImplicit false

namespace Frankl

open scoped Classical
variable {α : Type*} {F : Finset (Set α)} {B X : Finset α}

/-- Every even family qualifies. For either parity six exterior triples suffice,
as does a total doubled shortfall of at least six. -/
theorem five_exterior_strengthened (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3) (h5 : X.card ≤ 5)
    (hc : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hcase : Even F.card ∨ (triplesInside F X).card ≤ 6 ∨ 6 ≤ shortfall F B) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  by_cases hr : ∀ b ∈ B, 2 * occurrence F b < F.card
  · apply fiveExteriorBudget α F B X hF hB h3 h5 hc
    have ht : (triplesInside F X).card ≤ 10 := by
      apply (Finset.card_filter_le _ _).trans
      rw [Finset.card_powersetCard]
      exact (Nat.choose_le_choose 3 h5).trans (by decide)
    have h := shortfall_lower (F := F) h3 1 (fun b hb => by have := hr b hb; omega)
    rcases hcase with ⟨k, hk⟩ | hsmall | hd
    · have h2 := shortfall_lower (F := F) h3 2 (fun b hb => by have := hr b hb; omega)
      omega
    · omega
    · omega
  · push Not at hr
    obtain ⟨x, hx, hab⟩ := hr
    exact ⟨x, Finset.mem_union_left _ hx, ⟨B, hB, hx⟩, hab⟩

theorem five_exterior_by_deficit (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3) (h5 : X.card ≤ 5)
    (hc : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hcase : (Even F.card ∧ (triplesInside F X).card ≤ 6) ∨ 9 ≤ shortfall F B) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  apply five_exterior_strengthened hF hB h3 h5 hc
  rcases hcase with ⟨he, _⟩ | hd
  · exact Or.inl he
  · exact Or.inr (Or.inr (by omega))

end Frankl

#print axioms Frankl.five_exterior_by_deficit
#print axioms Frankl.five_exterior_strengthened
