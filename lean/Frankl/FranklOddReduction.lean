import FranklFurther

set_option autoImplicit false

namespace Frankl

variable {α : Type*} {F : Finset (Set α)} {a b : α} {B : Set α}

/-- Points have the same incidence if exactly the same family members contain them. -/
def SameIncidence (F : Finset (Set α)) (x y : α) : Prop :=
  ∀ A ∈ F, x ∈ A ↔ y ∈ A

/-- Every point of B occurs with one of three specified representatives. -/
def ThreePatterns (F : Finset (Set α)) (a b : α) (B : Set α) : Prop :=
  ∃ c ∈ B, ∀ x ∈ B, SameIncidence F x a ∨ SameIncidence F x b ∨ SameIncidence F x c

-- If two images are lost, two distinct avoiding sets share a point of B.
private theorem two_losses_give_repeated_point (hF : UnionClosed F)
    (hd : 2 ≤ (avoiding F a b).card - (unionImages F a b B).card) :
    ∃ x ∈ B, ∃ C ∈ avoiding F a b, ∃ D ∈ avoiding F a b,
      C ≠ D ∧ x ∈ C ∧ x ∈ D := by
  classical
  let N := avoiding F a b
  let touches := fun A : Set α => ∃ x ∈ B, x ∈ A
  let f := fun A : Set α => A ∪ B
  -- Sets disjoint from B retain their distinct images under union with B.
  have hinj : Set.InjOn f (↑(N.filter (fun A => ¬ touches A))) := by
    intro A hA C hC heq
    change A ∪ B = C ∪ B at heq
    ext x
    by_cases hx : x ∈ B
    · have ha : x ∉ A := fun h => (Finset.mem_filter.mp hA).2 ⟨x, hx, h⟩
      have hc : x ∉ C := fun h => (Finset.mem_filter.mp hC).2 ⟨x, hx, h⟩
      simp [ha, hc]
    · simpa [hx] using Set.ext_iff.mp heq x
  have hle := Finset.card_le_card (Finset.image_subset_image (f := f)
    (Finset.filter_subset (fun A => ¬ touches A) N))
  rw [Finset.card_image_of_injOn hinj] at hle
  have hsplit := Finset.card_filter_add_card_filter_not (s := N) touches
  change 2 ≤ N.card - (N.image f).card at hd
  have htwo : 1 < (N.filter touches).card := by omega
  obtain ⟨C, hC, D, hD, hne⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hCN, x, hxB, hxC⟩ := Finset.mem_filter.mp hC
  obtain ⟨hDN, y, hyB, hyD⟩ := Finset.mem_filter.mp hD
  obtain ⟨hCF, haC, hbC⟩ := Finset.mem_filter.mp hCN
  obtain ⟨hDF, haD, hbD⟩ := Finset.mem_filter.mp hDN
  have hU : C ∪ D ∈ avoiding F a b := Finset.mem_filter.mpr
    ⟨hF C hCF D hDF, fun h => h.elim haC haD, fun h => h.elim hbC hbD⟩
  by_cases hCU : C = C ∪ D
  · exact ⟨y, hyB, D, hDN, C ∪ D, hU, fun h => hne (hCU.trans h.symm), hyD, Or.inr hyD⟩
  · exact ⟨x, hxB, C, hCN, C ∪ D, hU, hCU, hxC, Or.inl hxC⟩

private theorem occurrence_add_two_of_extras {x p : α} {C D : Set α}
    (hdom : ∀ A ∈ F, p ∈ A → x ∈ A)
    (hC : C ∈ F) (hD : D ∈ F) (hne : C ≠ D)
    (hxC : x ∈ C) (hxD : x ∈ D) (hpC : p ∉ C) (hpD : p ∉ D) :
    occurrence F p + 2 ≤ occurrence F x := by
  classical
  let S := F.filter (fun A => p ∈ A)
  have hDC : D ∉ S := by simp [S, hpD]
  have hCC : C ∉ insert D S := by simp [S, hne, hpC]
  have hsub : insert C (insert D S) ⊆ F.filter (fun A => x ∈ A) := by
    intro A hA
    simp only [Finset.mem_insert, S, Finset.mem_filter] at hA ⊢
    rcases hA with rfl | rfl | ⟨hAF, hpA⟩
    · exact ⟨hC, hxC⟩
    · exact ⟨hD, hxD⟩
    · exact ⟨hAF, hdom A hAF hpA⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hCC, Finset.card_insert_of_notMem hDC] at hc
  exact hc

/-- If all points of B are rare, there is a unique member containing a and b
which fails to contain B. Both selected points occur exactly k times. -/
theorem exceptional_member_of_rare_pair {k : ℕ}
    (hF : UnionClosed F) (hn : F.card = 2 * k + 1)
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 2)
    (hrare : ∀ x ∈ B, 2 * occurrence F x < F.card) :
    occurrence F a = k ∧ occurrence F b = k ∧
    ∃ E ∈ F, a ∈ E ∧ b ∈ E ∧ ¬ B ⊆ E ∧
      ∀ C ∈ F, a ∈ C → b ∈ C → C ≠ E → B ⊆ C := by
  classical
  have hra := hrare a ha
  have hrb := hrare b hb
  have hbnd := collision_bound F hF hB ha hb
  have hbal := occurrence_balance F a b
  have hd2 : 2 ≤ (avoiding F a b).card - (unionImages F a b B).card := by
    by_contra! hone
    obtain ⟨x, hxB, hx⟩ := abundant_in_member_of_one_collision F hF hB ha hb (by omega)
    exact (hrare x hxB).not_ge hx
  have hin (C : Set α) (h : C ∈ unionImages F a b B) : B ⊆ C := by
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp h
    exact Set.subset_union_right
  have hsub : unionImages F a b B ⊆ covering F a b := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_filter.mpr ⟨hF A (Finset.mem_filter.mp hA).1 B hB, Or.inr ha, Or.inr hb⟩
  let missing := covering F a b \ unionImages F a b B
  have hmiss : missing.card = (covering F a b).card - (unionImages F a b B).card :=
    Finset.card_sdiff_of_subset hsub
  have hle := Finset.card_le_card hsub
  have hsmall : missing.card ≤ 1 := by omega
  have hnot : ¬ (∀ C ∈ F, a ∈ C → b ∈ C → B ⊆ C) := by
    intro hs
    obtain ⟨x, hxB, C, hC, D, hD, hne, hxC, hxD⟩ := two_losses_give_repeated_point hF hd2
    obtain ⟨hCF, haC, hbC⟩ := Finset.mem_filter.mp hC
    obtain ⟨hDF, haD, hbD⟩ := Finset.mem_filter.mp hD
    have hxrare := hrare x hxB
    rcases dominates_one F hF a b x (fun A hA haA hbA => hs A hA haA hbA hxB) with h | h
    · have := occurrence_add_two_of_extras h hCF hDF hne hxC hxD haC haD
      omega
    · have := occurrence_add_two_of_extras h hCF hDF hne hxC hxD hbC hbD
      omega
  push Not at hnot
  obtain ⟨E, hE, haE, hbE, hBE⟩ := hnot
  have hEm : E ∈ missing := Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨hE, haE, hbE⟩, fun h => hBE (hin E h)⟩
  have hpos := Finset.card_pos.mpr (show missing.Nonempty from ⟨E, hEm⟩)
  refine ⟨by omega, by omega, E, hE, haE, hbE, hBE, ?_⟩
  intro C hC haC hbC hne
  by_cases hi : C ∈ unionImages F a b B
  · exact hin C hi
  · exact False.elim (hne (Finset.card_le_one.mp hsmall C
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hC, haC, hbC⟩, hi⟩) E hEm))

private theorem sameIncidence_of_dom {p x : α}
    (hdom : ∀ A ∈ F, p ∈ A → x ∈ A) (hle : occurrence F x ≤ occurrence F p) :
    SameIncidence F x p := by
  classical
  intro A hA
  refine ⟨fun hx => ?_, hdom A hA⟩
  by_contra hp
  exact hle.not_gt (occurrence_strict_of_extra F p x hdom hA hx hp)

/-- In the exceptional case B has at most three incidence patterns. Every
abundant point, wherever it exists, lies in E outside B. -/
theorem odd_rare_member_structure {k : ℕ}
    (hF : UnionClosed F) (hn : F.card = 2 * k + 1)
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 2)
    (hrare : ∀ x ∈ B, 2 * occurrence F x < F.card) :
    ∃ E ∈ F, a ∈ E ∧ b ∈ E ∧ ¬ B ⊆ E ∧
      (∀ C ∈ F, a ∈ C → b ∈ C → C ≠ E → B ⊆ C) ∧
      ThreePatterns F a b B ∧
      ∀ x : α, F.card ≤ 2 * occurrence F x → x ∈ E \ B := by
  classical
  obtain ⟨hca, hcb, E, hE, haE, hbE, hBE, hother⟩ :=
    exceptional_member_of_rare_pair hF hn hB ha hb hd hrare
  have hdiff : ∃ c ∈ B, c ∉ E := Set.not_subset.mp hBE
  obtain ⟨c, hcB, hcE⟩ := hdiff
  -- Joining E to any set extending outside it gives a nonexceptional cover.
  have hout (A : Set α) (hA : A ∈ F) (hne : ¬ A ⊆ E) : B \ E ⊆ A := by
    have hne' : E ∪ A ≠ E := fun heq =>
      hne (heq ▸ (show A ⊆ E ∪ A from Set.subset_union_right))
    intro y hy
    have hyU := hother (E ∪ A) (hF E hE A hA) (Or.inl haE) (Or.inl hbE) hne' hy.1
    exact hyU.resolve_left hy.2
  refine ⟨E, hE, haE, hbE, hBE, hother, ⟨c, hcB, ?_⟩, ?_⟩
  · intro x hxB
    by_cases hxE : x ∈ E
    · have hboth : ∀ A ∈ F, a ∈ A → b ∈ A → x ∈ A := by
        intro A hA haA hbA
        by_cases heq : A = E
        · exact heq ▸ hxE
        · exact hother A hA haA hbA heq hxB
      have hxrare := hrare x hxB
      rcases dominates_one F hF a b x hboth with h | h
      · exact Or.inl (sameIncidence_of_dom h (by omega))
      · exact Or.inr (Or.inl (sameIncidence_of_dom h (by omega)))
    · right; right
      intro A hA
      exact ⟨fun hx => hout A hA (fun h => hxE (h hx)) ⟨hcB, hcE⟩,
        fun hc => hout A hA (fun h => hcE (h hc)) ⟨hxB, hxE⟩⟩
  · intro x hx
    refine ⟨?_, fun hxB => (hrare x hxB).not_ge hx⟩
    by_contra hxE
    have hle : occurrence F x ≤ occurrence F c := by
      apply Finset.card_le_card
      intro A hA
      obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAF, hout A hAF (fun h => hxE (h hxA)) ⟨hcB, hcE⟩⟩
    have := hrare c hcB
    omega

/-- In particular, a member with four different incidence patterns contains
an abundant point whenever the odd two-collision hypothesis holds. -/
theorem abundant_of_more_than_three_patterns {k : ℕ}
    (hF : UnionClosed F) (hn : F.card = 2 * k + 1)
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 2)
    (hpatterns : ¬ ThreePatterns F a b B) : ∃ x ∈ B, F.card ≤ 2 * occurrence F x := by
  by_contra! hrare
  obtain ⟨_, _, _, _, _, _, hp, _⟩ := odd_rare_member_structure hF hn hB ha hb hd hrare
  exact hpatterns hp

/-- Local failure requires exactly three distinct incidence patterns in B. -/
theorem rare_member_exactly_three_patterns {k : ℕ}
    (hF : UnionClosed F) (hn : F.card = 2 * k + 1)
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 2)
    (hrare : ∀ x ∈ B, 2 * occurrence F x < F.card) :
    ThreePatterns F a b B ∧ ¬ ∃ p ∈ B, ∃ q ∈ B, ∀ x ∈ B,
      SameIncidence F x p ∨ SameIncidence F x q := by
  classical
  obtain ⟨_, _, _, _, _, _, hthree, _⟩ := odd_rare_member_structure hF hn hB ha hb hd hrare
  refine ⟨hthree, ?_⟩
  rintro ⟨p, hpB, q, hqB, htwo⟩
  have hdis (C : Set α) (hC : C ∈ avoiding F p q) (x : α) (hx : x ∈ B) : x ∉ C := by
    obtain ⟨hCF, hpC, hqC⟩ := Finset.mem_filter.mp hC
    rcases htwo x hx with h | h
    · exact fun hxc => hpC ((h C hCF).mp hxc)
    · exact fun hxc => hqC ((h C hCF).mp hxc)
  have hinj : Set.InjOn (fun A : Set α => A ∪ B) (↑(avoiding F p q)) := by
    intro C hC D hD heq
    change C ∪ B = D ∪ B at heq
    ext x
    by_cases hx : x ∈ B
    · simp [hdis C hC x hx, hdis D hD x hx]
    · simpa [hx] using Set.ext_iff.mp heq x
  rcases abundant_of_injective_union F hF hB hpB hqB hinj with h | h
  · exact (hrare p hpB).not_ge h
  · exact (hrare q hqB).not_ge h

end Frankl

#print axioms Frankl.odd_rare_member_structure
#print axioms Frankl.abundant_of_more_than_three_patterns
#print axioms Frankl.rare_member_exactly_three_patterns
