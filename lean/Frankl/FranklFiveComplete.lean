import FranklFiveDeficit

set_option autoImplicit false

namespace Frankl
open scoped Classical BigOperators

/-- Every finite union-closed family with a triple B and a cover X of size
at most five for all members disjoint from B has an abundant point in B ∪ X. -/
def FiveExteriorClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (B X : Finset α),
    UnionClosed F → (B : Set α) ∈ F → B.card = 3 → X.card ≤ 5 →
    (∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) →
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

variable {α : Type*} {F : Finset (Set α)} {X : Finset α}

private theorem dense_four (h5 : X.card = 5) (ht : 6 < (triplesInside F X).card) :
    ∃ Y ⊆ X, Y.card = 4 ∧ 3 ≤ (triplesInside F Y).card := by
  let D := triplesInside F X
  have count : (∑ x ∈ X, (D.filter (fun T => x ∉ T)).card) = D.card * 2 := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    calc
      _ = ∑ _T ∈ D, 2 := by
        apply Finset.sum_congr rfl
        intro T hT
        obtain ⟨hs, hn⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1
        rw [← Finset.card_filter]
        have he : X.filter (fun x => x ∉ T) = X \ T := by ext; simp
        rw [he, Finset.card_sdiff_of_subset hs, h5, hn]
      _ = _ := by simp
  by_contra! h
  have bound : (∑ x ∈ X, (D.filter (fun T => x ∉ T)).card) ≤ ∑ _x ∈ X, 2 := by
    apply Finset.sum_le_sum
    intro x hx
    have hy := h (X.erase x) (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hx,h5])
    have sub : D.filter (fun T => x ∉ T) ⊆ triplesInside F (X.erase x) := by
      intro T hT
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hT
      obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hm
      obtain ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun y hy => Finset.mem_erase.mpr ⟨fun he => hn (he ▸ hy), hs hy⟩, hc⟩, hf⟩
    exact (Finset.card_le_card sub).trans (by omega)
  rw [count] at bound
  simp [h5] at bound
  change 6 < D.card at ht
  omega

/-- A four-point trace family has nonnegative total excess over size two.
Singleton traces generate every triple on their support by union. -/
private theorem trace_average (M : Finset (Finset α)) (h4 : X.card = 4)
    (hsub : ∀ T ∈ M, T ⊆ X) (htop : X ∈ M)
    (huc : ∀ U ∈ M, ∀ V ∈ M, U ∪ V ∈ M)
    (hbase : ∅ ∈ M → 3 ≤ (M.filter (fun T => T.card = 3)).card) :
    0 ≤ ∑ T ∈ M, ((T.card : ℤ) - 2) := by
  let S := X.filter (fun x => ({x} : Finset α) ∈ M)
  let D := M.filter (fun T => T.card = 3)
  have hs : S.card ≤ 4 := (Finset.card_filter_le _ _).trans h4.le
  have ones : (M.filter (fun T => T.card = 1)).card ≤ S.card := by
    have sub : M.filter (fun T => T.card = 1) ⊆ S.image (fun x => ({x} : Finset α)) := by
      intro T hT
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hT
      obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp hc
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hsub _ hm (by simp),hm⟩, rfl⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have triples : S.card.choose 3 ≤ D.card := by
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card
    intro T hT
    obtain ⟨ht,hc⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_filter.mpr ⟨?_,hc⟩
    obtain ⟨a,b,c,_,_,_,rfl⟩ := Finset.card_eq_three.mp hc
    have one (x : α) (hx : x ∈ ({a,b,c} : Finset α)) : ({x} : Finset α) ∈ M :=
      (Finset.mem_filter.mp (ht hx)).2
    simpa only [Finset.singleton_union] using
      huc _ (one a (by simp)) _ (huc _ (one b (by simp)) _ (one c (by simp)))
  have key : (if (∅ : Finset α) ∈ M then 2 else 0) + S.card ≤ D.card + 2 := by
    by_cases h : (∅ : Finset α) ∈ M
    · have hb : 3 ≤ D.card := hbase h
      rw [ite_eq_left h]
      by_cases hS : S.card = 4
      · rw [hS] at triples
        have : (4 : ℕ).choose 3 = 4 := by decide
        omega
      · omega
    · rw [ite_eq_right h]
      by_cases hS : 3 ≤ S.card
      · have h34 : S.card = 3 ∨ S.card = 4 := by omega
        have h33 : (3 : ℕ).choose 3 = 1 := by decide
        have h43 : (4 : ℕ).choose 3 = 4 := by decide
        rcases h34 with he | he <;> rw [he] at triples <;> omega
      · omega
  have he (T : Finset α) (hm : T ∈ M) :
      (T.card : ℤ) - 2 = (if T = X then (2 : ℤ) else 0) +
        (if T.card = 3 then 1 else 0) - (if T.card = 1 then 1 else 0) -
        (if T = ∅ then 2 else 0) := by
    have hle := Finset.card_le_card (hsub T hm)
    have iff4 : T = X ↔ T.card = 4 := ⟨fun h => h ▸ h4,
      fun h => Finset.eq_of_subset_of_card_le (hsub T hm) (by omega)⟩
    simp only [iff4, ← Finset.card_eq_zero]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left htop, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold D at key
  split_ifs at * <;> omega

private theorem four_mem (hF : UnionClosed F) (h4 : X.card = 4)
    (ht : 3 ≤ (triplesInside F X).card) : (X : Set α) ∈ F := by
  obtain ⟨U,hU,V,hV,hne⟩ := Finset.one_lt_card.mp (show 1 < (triplesInside F X).card by omega)
  obtain ⟨hu,huF⟩ := Finset.mem_filter.mp hU
  obtain ⟨hv,hvF⟩ := Finset.mem_filter.mp hV
  obtain ⟨su,cu⟩ := Finset.mem_powersetCard.mp hu
  obtain ⟨sv,cv⟩ := Finset.mem_powersetCard.mp hv
  have hlt : U ⊂ U ∪ V := by
    refine ⟨Finset.subset_union_left, fun h => hne ?_⟩
    exact (Finset.eq_of_subset_of_card_le (Finset.subset_union_right.trans h) (by omega)).symm
  have hc := Finset.card_lt_card hlt
  have he := Finset.eq_of_subset_of_card_le (Finset.union_subset su sv) (by omega)
  simpa only [← Finset.coe_union, he] using hF _ huF _ hvF

private theorem four_fiber (hF : UnionClosed F) (h4 : X.card = 4)
    (ht : 3 ≤ (triplesInside F X).card) {R : Set α}
    (hR : R ∈ F.image (fun A => A \ (X : Set α))) :
    0 ≤ ∑ A ∈ fiber F X R, (((traceOn X id A).card : ℤ) - 2) := by
  let G := fiber F X R
  let m := traceOn X id
  let M := G.image m
  have inj : Set.InjOn m (↑G) := by
    intro A hA C hC he
    have hr := (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hC).2.symm
    ext x
    by_cases hx : x ∈ X
    · simpa [m, traceOn, hx] using Finset.ext_iff.mp he x
    · simpa [hx] using Set.ext_iff.mp hr x
  have sub : ∀ T ∈ M, T ⊆ X := by
    intro T hT
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.filter_subset _ _
  have top : X ∈ M := by
    obtain ⟨A,ha,he⟩ := Finset.mem_image.mp hR
    refine Finset.mem_image.mpr ⟨A ∪ (X : Set α), Finset.mem_filter.mpr
      ⟨hF _ ha _ (four_mem hF h4 ht), by rw [Set.union_sdiff_right, he]⟩, ?_⟩
    ext x
    simp [m, traceOn]
    exact Or.inr
  have closed : ∀ U ∈ M, ∀ V ∈ M, U ∪ V ∈ M := by
    intro U hu V hv
    obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨C,hc,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨haF,ea⟩ := Finset.mem_filter.mp ha
    obtain ⟨hcF,ec⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_image.mpr ⟨A ∪ C, Finset.mem_filter.mpr
      ⟨hF _ haF _ hcF, by rw [Set.union_sdiff_distrib,ea,ec,Set.union_self]⟩, ?_⟩
    ext x
    simp [m, traceOn, and_or_left]
  have base : ∅ ∈ M → 3 ≤ (M.filter (fun T => T.card = 3)).card := by
    intro hzero
    obtain ⟨A,ha,he⟩ := Finset.mem_image.mp hzero
    obtain ⟨haF,ea⟩ := Finset.mem_filter.mp ha
    apply ht.trans
    apply Finset.card_le_card
    intro T hT
    obtain ⟨hp,hf⟩ := Finset.mem_filter.mp hT
    obtain ⟨hs,hn⟩ := Finset.mem_powersetCard.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A ∪ (T : Set α),
      Finset.mem_filter.mpr ⟨hF _ haF _ hf, ?_⟩, ?_⟩, hn⟩
    · rw [Set.union_sdiff_distrib, ea, Set.sdiff_eq_empty.mpr (show (T : Set α) ⊆ X from hs),
        Set.union_empty]
    · ext x
      by_cases hx : x ∈ X
      · have hnA : x ∉ A := by simpa [m,traceOn,hx] using
          (show x ∉ m A by rw [he]; simp)
        simp [m,traceOn,hx,hnA]
      · simp [m,traceOn,hx,show x ∉ T from fun h => hx (hs h)]
  have h := trace_average M h4 sub top closed base
  unfold M at h
  rw [Finset.sum_image inj] at h
  exact h

/-- Poonen's three triples on four points, proved by counting within each fiber. -/
theorem abundant_three_of_four (hF : UnionClosed F) (h4 : X.card = 4)
    (ht : 3 ≤ (triplesInside F X).card) : ∃ x ∈ X, F.card ≤ 2 * occurrence F x := by
  by_contra! hr
  have hsum := rare_sum X id hr
  let Rs := F.image (fun A => A \ (X : Set α))
  have h : 0 ≤ ∑ R ∈ Rs, ∑ A ∈ fiber F X R, (((traceOn X id A).card : ℤ) - 2) :=
    Finset.sum_nonneg fun _ hR => four_fiber hF h4 ht hR
  unfold fiber at h
  rw [Finset.sum_fiberwise_of_maps_to (fun A hA => Finset.mem_image_of_mem _ hA),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  rw [h4] at hsum
  omega

theorem fiveExteriorClaim : FiveExteriorClaim := by
  intro α F B X hF hB h3 h5 hc
  by_cases hsmall : (triplesInside F X).card ≤ 6
  · exact five_exterior_strengthened hF hB h3 h5 hc (Or.inr (Or.inl hsmall))
  apply reduce_five_cover hF hB h3 h5 hc
  intro hx hXF _
  obtain ⟨Y,hy,h4,ht⟩ := dense_four hx (by omega : 6 < (triplesInside F X).card)
  obtain ⟨x,hm,hab⟩ := abundant_three_of_four hF h4 ht
  exact ⟨x, Finset.mem_union_right _ (hy hm), ⟨X,hXF,hy hm⟩, hab⟩

theorem six_exterior_points_of_failure {B : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hfail : ¬ ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x) :
    ∃ Y : Finset α, Y.card = 6 ∧ ∀ x ∈ Y, ∃ A ∈ F, Disjoint A (B : Set α) ∧ x ∈ A := by
  let S : Set α := {x | ∃ A ∈ F, Disjoint A (B : Set α) ∧ x ∈ A}
  obtain ⟨Y, hYS, hY⟩ : ∃ Y : Finset α, (Y : Set α) ⊆ S ∧ Y.card = 6 := by
    by_cases hs : S.Finite
    · have h6 : 6 ≤ hs.toFinset.card := by
        by_contra! hsmall
        obtain ⟨x, _, hm, hx⟩ := fiveExteriorClaim α F B hs.toFinset hF hB h3
          (by omega) (fun A hA hd _ hx => hs.mem_toFinset.mpr ⟨A, hA, hd, hx⟩)
        exact hfail ⟨x, hm, hx⟩
      obtain ⟨Y, hsub, hY⟩ := Finset.exists_subset_card_eq h6
      exact ⟨Y, fun _ hx => hs.mem_toFinset.mp (hsub hx), hY⟩
    · exact (show S.Infinite from hs).exists_subset_card_eq 6
  exact ⟨Y, hY, fun _ hx => hYS hx⟩

/-- All six witnesses can be taken from a single member disjoint from B. -/
theorem large_disjoint_member_of_failure {B : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hfail : ¬ ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x) :
    ∃ A ∈ F, Disjoint A (B : Set α) ∧ ∃ Y : Finset α, Y.card = 6 ∧ (Y : Set α) ⊆ A := by
  obtain ⟨Y, hy, hw⟩ := six_exterior_points_of_failure hF hB h3 hfail
  let D := F.filter (fun A => Disjoint A (B : Set α))
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨C,hC,hd,_⟩ := hw x hx
  have hn : D.Nonempty := ⟨C,Finset.mem_filter.mpr ⟨hC,hd⟩⟩
  have closed : UnionClosed D := by
    intro U hu V hv
    obtain ⟨huF,du⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvF,dv⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hF _ huF _ hvF, disjoint_sup_left.mpr ⟨du,dv⟩⟩
  have hm : D.sup' hn id ∈ D := Finset.sup'_mem (D : Set (Set α)) closed D hn id (fun _ h => h)
  refine ⟨_, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, Y, hy, ?_⟩
  intro y h
  obtain ⟨A,ha,da,hyA⟩ := hw y h
  have hA : A ∈ D := Finset.mem_filter.mpr ⟨ha,da⟩
  exact (show A ⊆ D.sup' hn id from Finset.le_sup' id hA) hyA

end Frankl

#print axioms Frankl.abundant_three_of_four
#print axioms Frankl.fiveExteriorClaim
#print axioms Frankl.large_disjoint_member_of_failure
