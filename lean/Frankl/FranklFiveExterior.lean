import FranklFourExterior

set_option autoImplicit false

namespace Frankl

open scoped Classical BigOperators

/-- The three-element members inside X. -/
noncomputable def triplesInside {α : Type*} (F : Finset (Set α)) (X : Finset α) : Finset (Finset α) :=
  (X.powersetCard 3).filter (fun T : Finset α => (T : Set α) ∈ F)

/-- The five-point case when the largest member disjoint from B contains at
most two three-element members. -/
def FiveExteriorFewTriplesClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (B X : Finset α),
    UnionClosed F → (B : Set α) ∈ F → B.card = 3 →
    (∀ b ∈ B, 2 * occurrence F b < F.card) →
    X.card = 5 → (X : Set α) ∈ F → Disjoint (X : Set α) (B : Set α) →
    (∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) →
    (triplesInside F X).card ≤ 2 →
    ∃ x ∈ X, x ∉ B ∧ (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

universe u
variable {α : Type u} {F : Finset (Set α)}

/-- Total shortfall from half, with frequencies doubled to keep integral units. -/
noncomputable def shortfall (F : Finset (Set α)) (B : Finset α) : ℤ :=
  ∑ b ∈ B, ((F.card : ℤ) - 2 * occurrence F b)

def FiveExteriorBudget : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (B X : Finset α),
    UnionClosed F → (B : Set α) ∈ F → B.card = 3 → X.card ≤ 5 →
    (∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) →
    -15 + 9 * ((triplesInside F X).card : ℤ) < 12 * shortfall F B + 5 →
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

private noncomputable def weight (p : Fin 3 → α) (X : Finset α) (A : Set α) : ℤ :=
  5 - 2 * ((traceOn X id A).card : ℤ) - 12 * tripleWeight p A

private noncomputable def allowance (X : Finset α) (threes fours : Finset (Set α)) (R : Set α) : ℤ :=
  (if R = ∅ then 10 else 0) + (if R ∈ threes then 9 else 0) +
    (if R ∈ fours then 3 else 0) - (if R = (X : Set α) then 40 else 0)

private theorem sum_indicator_le (Rs T : Finset (Set α)) (k : ℤ) (hk : 0 ≤ k) :
    (∑ R ∈ Rs, (if R ∈ T then k else 0)) ≤ (T.card : ℤ) * k := by
  have hsub : Rs.filter (· ∈ T) ⊆ T := fun _ hR => (Finset.mem_filter.mp hR).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Int.mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hk

private theorem total_allowance (X : Finset α) (Rs threes fours : Finset (Set α))
    (hq : fours.card ≤ 5) (hx : (X : Set α) ∈ Rs) :
    ∑ R ∈ Rs, allowance X threes fours R ≤ -15 + 9 * (threes.card : ℤ) := by
  have ht9 := sum_indicator_le Rs threes 9 (by decide)
  have hq3 := sum_indicator_le Rs fours 3 (by decide)
  simp only [allowance, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left hx]
  split <;> omega

/-- A rare triple forces all eight extensions of the largest disjoint member. -/
theorem full_extensions {B X : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hr : ∀ x ∈ B, 2 * occurrence F x < F.card) (hX : (X : Set α) ∈ F)
    (hc : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) :
    ∀ T : Finset α, T ⊆ B → (T : Set α) ∪ (X : Set α) ∈ F := by
  have single (x : α) (hx : x ∈ B) : insert x (X : Set α) ∈ F := by
    obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp
      (show (B.erase x).card = 2 by rw [Finset.card_erase_of_mem hx, h3])
    have ha := Finset.mem_erase.mp (show a ∈ B.erase x by simp [he])
    have hb := Finset.mem_erase.mp (show b ∈ B.erase x by simp [he])
    have eq : (B : Set α) = {a,b,x} := by
      have hu := congrArg (fun U : Finset α => (U : Set α)) (Finset.insert_erase hx).symm
      rw [he] at hu
      rw [hu]
      ext y
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have htwo : 1 < (avoiding F a b).card - (unionImages F a b (B : Set α)).card := by
      by_contra! h
      obtain ⟨y,hy,hab⟩ := abundant_in_member_of_one_collision F hF hB ha.2 hb.2 h
      exact (hr y hy).not_ge hab
    rw [eq, triple_loss_eq_paired ha.1 hb.1] at htwo
    obtain ⟨S,hS⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt htwo)
    obtain ⟨hN,hxS,hi⟩ := Finset.mem_filter.mp hS
    obtain ⟨hSF,haS,hbS⟩ := Finset.mem_filter.mp hN
    have hs := hc S hSF (by
      rw [eq]
      apply Set.disjoint_left.mpr
      intro y hy ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl <;> contradiction)
    simpa only [Set.insert_union, Set.union_eq_self_of_subset_left hs] using hF _ hi _ hX
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simpa using hX
  | @insert x T _ ih =>
    intro ht
    have hu := hF _ (single x (ht (Finset.mem_insert_self _ _))) _
      (ih ((Finset.subset_insert _ _).trans ht))
    rw [Set.insert_union, Set.union_eq_self_of_subset_left Set.subset_union_right] at hu
    simpa only [Finset.coe_insert, Set.insert_union] using hu

private theorem full_weight (p : Fin 3 → α) {B X : Finset α}
    (hp : ∀ i, p i ∈ B) (honto : ∀ x ∈ B, ∃ i, p i = x)
    (hinj : Function.Injective p) (h5 : X.card = 5)
    (hdis : Disjoint (X : Set α) (B : Set α))
    (hall : ∀ T : Finset α, T ⊆ B → (T : Set α) ∪ (X : Set α) ∈ F) :
    ∑ A ∈ fiber F (B : Set α) X, weight p X A = -40 := by
  let m := traceOn Finset.univ p
  have he : (∑ A ∈ fiber F (B : Set α) X, weight p X A) =
      ∑ T : Finset (Fin 3), (-5 - 12 * (2 * (T.card : ℤ) - 3)) := by
    apply Finset.sum_bij (fun A _ => m A) (fun _ _ => Finset.mem_univ _)
    · intro A hA C hC h
      have hext := (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hC).2.symm
      ext x
      by_cases hx : x ∈ B
      · obtain ⟨i,rfl⟩ := honto x hx
        simpa [m,traceOn] using Finset.ext_iff.mp h i
      · simpa [hx] using Set.ext_iff.mp hext x
    · intro T _
      have sub : T.image p ⊆ B := by
        intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact hp i
      refine ⟨(↑(T.image p) : Set α) ∪ (X : Set α), Finset.mem_filter.mpr ⟨hall _ sub, ?_⟩, ?_⟩
      · rw [Set.union_sdiff_distrib, Set.sdiff_eq_empty.mpr (show (↑(T.image p) : Set α) ⊆ B from sub),
          Set.empty_union, sdiff_eq_self_iff_disjoint.mpr hdis.symm]
      · ext i
        have hn : p i ∉ X := Set.disjoint_left.mp hdis.symm (hp i)
        simp [m, traceOn, hn, hinj.eq_iff]
    · intro A hA
      have sub : (X : Set α) ⊆ A := (Finset.mem_filter.mp hA).2 ▸
        (show A \ (B : Set α) ⊆ A from Set.sdiff_subset)
      have hx : traceOn X id A = X := Finset.filter_true_of_mem (fun _ h => sub h)
      unfold weight tripleWeight
      rw [hx,h5]
      change _ = -5 - 12 * (2 * ((traceOn Finset.univ p A).card : ℤ) - 3)
      omega
  rw [he]
  decide

private theorem fiber_weight_le (p : Fin 3 → α) {B X : Finset α} {R : Set α}
    (hinj : Function.Injective p) (hXF : (X : Set α) ∈ F) (hdis : Disjoint (X : Set α) (B : Set α))
    (hp : ∀ i, p i ∈ B) (honto : ∀ x ∈ B, ∃ i, p i = x)
    (hF : UnionClosed F) (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hrB : ∀ x ∈ B, 2 * occurrence F x < F.card)
    (h5 : X.card = 5) (hrX : ∀ x ∈ X, 2 * occurrence F x < F.card)
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hR : R ∈ F.image (fun A => A \ (B : Set α))) :
    ∑ A ∈ fiber F (B : Set α) R, weight p X A ≤
      allowance X (setsOf (triplesInside F X)) (setsOf (X.powersetCard 4)) R := by
  by_cases hfull : R = (X : Set α)
  · rw [hfull, full_weight p hp honto hinj h5 hdis (full_extensions hF hB h3 hrB hXF hcover)]
    unfold allowance
    split_ifs <;> decide
  let G := fiber F (B : Set α) R
  let threes := setsOf (triplesInside F X)
  let fours := setsOf (X.powersetCard 4)
  let s := ∑ A ∈ G, ((traceOn X id A).card : ℤ)
  let d := ∑ A ∈ G, tripleWeight p A
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have he : (∑ A ∈ G, weight p X A) = 5 * (G.card : ℤ) - 2 * s - 12 * d := by
    simp [weight, s, d, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  change (∑ A ∈ G, weight p X A) ≤ allowance X threes fours R
  rw [he]
  obtain ⟨hn, hmin, hneg, hmiss, hbase⟩ := triple_fiber_bounds p (B := (B : Set α)) hp honto hF hB hR
  change 1 ≤ (G.card : ℤ) at hn
  change -1 ≤ d at hmin
  change d < 0 → 3 ≤ (G.card : ℤ) at hneg
  change R ∉ F → 3 * (G.card : ℤ) ≤ 7 * d at hmiss
  change (∀ A ∈ G, A = ∅ ∨ A = (B : Set α)) → (G.card : ℤ) ≤ 2 ∧ 0 ≤ d at hbase
  have hits := fiber_hits_lower (F := F) X (B : Set α) R
  change ((traceOn X id R).card : ℤ) * G.card ≤ s at hits
  by_cases hRF : R ∈ F
  · by_cases hzero : R = ∅
    · obtain ⟨hsmall, hd⟩ := hbase (by simpa only [G, hzero] using empty_fiber_of_rare_triple hF h3 hrB)
      have hfee : 10 ≤ allowance X threes fours R := by
        simp only [allowance, ite_eq_left hzero, ite_eq_right hfull]; split_ifs <;> decide
      omega
    · have hdis : Disjoint R (B : Set α) := by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hR
        exact Set.disjoint_sdiff_left
      have hRX := hcover R hRF hdis
      let T := traceOn X id R
      have hT : (T : Set α) = R := traceOn_id_eq hRX
      have hsub : T ⊆ X := Finset.filter_subset _ _
      have hsize : 3 ≤ T.card := by
        rw [← Set.ncard_coe_finset, hT]
        exact three_le_of_rare hF hRF (Set.nonempty_iff_ne_empty.mpr hzero)
          (X.finite_toSet.subset hRX) (fun x hx => hrX x (hRX hx))
      have hlt : T.card < X.card := by
        by_contra! hle
        have heq := Finset.eq_of_subset_of_card_le hsub hle
        exact hfull (hT.symm.trans (congrArg (fun U : Finset α => (U : Set α)) heq))
      change (T.card : ℤ) * G.card ≤ s at hits
      by_cases ht3 : T.card = 3
      · have hm : R ∈ threes := by
          exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hsub, ht3⟩, hT.symm ▸ hRF⟩, hT⟩
        have hfee : 9 ≤ allowance X threes fours R := by
          simp only [allowance, ite_eq_left hm, ite_eq_right hfull]; split_ifs <;> decide
        rw [ht3] at hits
        omega
      · have ht4 : T.card = 4 := by omega
        have hm : R ∈ fours := Finset.mem_image.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hsub, ht4⟩, hT⟩
        have hfee : 3 ≤ allowance X threes fours R := by
          simp only [allowance, ite_eq_left hm, ite_eq_right hfull]; split_ifs <;> decide
        rw [ht4] at hits
        omega
  · have hm := hmiss hRF
    have hfee : 0 ≤ allowance X threes fours R := by
      simp only [allowance, ite_eq_right hfull]; split_ifs <;> decide
    omega

private theorem five_full {B X : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hrB : ∀ b ∈ B, 2 * occurrence F b < F.card)
    (h5 : X.card = 5) (hXF : (X : Set α) ∈ F) (hdis : Disjoint (X : Set α) (B : Set α))
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hbudget : -15 + 9 * ((triplesInside F X).card : ℤ) < 12 * shortfall F B + 5) :
    ∃ x ∈ X, x ∉ B ∧ (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  by_contra hno
  have hrX (x : α) (hx : x ∈ X) : 2 * occurrence F x < F.card := by
    by_contra! hab
    exact hno ⟨x, hx, Set.disjoint_left.mp hdis hx, ⟨X, hXF, hx⟩, hab⟩
  let e : B ≃ Fin 3 := Finset.equivFinOfCardEq h3
  let p (i : Fin 3) : α := e.symm i
  have hp (i : Fin 3) : p i ∈ B := (e.symm i).property
  have honto (x : α) (hx : x ∈ B) : ∃ i, p i = x := ⟨e ⟨x, hx⟩, by simp [p]⟩
  let Rs := F.image (fun A => A \ (B : Set α))
  let threes := setsOf (triplesInside F X)
  let fours := setsOf (X.powersetCard 4)
  have ht : threes.card = (triplesInside F X).card := setsOf_card _
  have hq : fours.card ≤ 5 := by
    simp only [fours, setsOf_card, Finset.card_powersetCard, h5]; decide
  have hx : (X : Set α) ∈ Rs :=
    Finset.mem_image.mpr ⟨(X : Set α), hXF, sdiff_eq_self_iff_disjoint.mpr hdis.symm⟩
  have partition : (∑ R ∈ Rs, ∑ A ∈ fiber F (B : Set α) R, weight p X A) =
      ∑ A ∈ F, weight p X A :=
    Finset.sum_fiberwise_of_maps_to (fun A hA => Finset.mem_image_of_mem _ hA) _
  have hinj : Function.Injective p := fun _ _ he => e.symm.injective (Subtype.ext he)
  have bound : (∑ A ∈ F, weight p X A) ≤ -15 + 9 * (threes.card : ℤ) := by
    rw [← partition]
    exact (Finset.sum_le_sum fun _ hR => fiber_weight_le p hinj hXF hdis hp honto hF hB h3 hrB h5 hrX hcover hR).trans
      (total_allowance X Rs threes fours hq hx)
  have hcount : (∑ A ∈ F, (traceOn Finset.univ p A).card) = ∑ b ∈ B, occurrence F b := by
    calc
      _ = ∑ i : Fin 3, occurrence F (p i) := by
        simp only [traceOn, occurrence, Finset.card_filter]
        exact Finset.sum_comm
      _ = _ := Finset.sum_bij (fun i _ => p i) (fun i _ => hp i)
        (fun _ _ _ _ he => e.symm.injective (Subtype.ext he))
        (fun x hx => by obtain ⟨i, hi⟩ := honto x hx; exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ => rfl)
  have hsumB := congrArg (fun n : ℕ => (n : ℤ)) hcount
  simp only [Nat.cast_sum] at hsumB
  simp only [shortfall, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, h3, Nat.cast_ofNat] at hbudget
  rw [ht] at bound
  have hsumX := rare_sum X id hrX
  rw [h5] at hsumX
  simp only [weight, tripleWeight, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at bound
  omega

theorem shortfall_lower {B : Finset α} (h3 : B.card = 3) (k : ℤ)
    (hr : ∀ b ∈ B, k ≤ (F.card : ℤ) - 2 * occurrence F b) : 3 * k ≤ shortfall F B := by
  have h := Finset.sum_le_sum hr
  simpa only [Finset.sum_const, nsmul_eq_mul, h3, Nat.cast_ofNat, shortfall] using h

theorem fiveExteriorFewTriplesClaim : FiveExteriorFewTriplesClaim := by
  intro α F B X hF hB h3 hrB h5 hXF hdis hcover htwo
  have h := shortfall_lower (F := F) h3 1 (fun b hb => by have := hrB b hb; omega)
  exact five_full hF hB h3 hrB h5 hXF hdis hcover (by omega)

/-- Morris's published three-triples-in-five result, stated as a proposition.
The proof of the reduction below takes it as an explicit hypothesis.
https://arxiv.org/abs/math/0702348 -/
def MorrisThreeTriples : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (X : Finset α), UnionClosed F →
    X.card = 5 → 3 ≤ (triplesInside F X).card →
    ∃ x ∈ X, F.card ≤ 2 * occurrence F x

theorem reduce_five_cover {B X : Finset α}
    (hF : UnionClosed F) (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (h5 : X.card ≤ 5) (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hfull : X.card = 5 → (X : Set α) ∈ F → Disjoint (X : Set α) (B : Set α) →
      ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  by_cases h4 : X.card ≤ 4
  · exact abundant_of_four_exterior hF hB h3 h4 hcover
  have hcard : X.card = 5 := by omega
  let D := F.filter (fun A => Disjoint A (B : Set α))
  by_cases hused : ∀ x ∈ X, ∃ A ∈ D, x ∈ A
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    obtain ⟨A, hA, _⟩ := hused x hx
    have hD : D.Nonempty := ⟨A, hA⟩
    have hsup := Finset.sup'_mem (F : Set (Set α)) hF D hD id
      (fun _ ha => (Finset.mem_filter.mp ha).1)
    have he : D.sup' hD id = (X : Set α) := by
      apply Set.Subset.antisymm
      · exact Finset.sup'_le hD id fun C hc =>
          hcover C (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2
      · intro y hy
        obtain ⟨C, hc, hyC⟩ := hused y hy
        exact (show C ⊆ D.sup' hD id from Finset.le_sup' id hc) hyC
    apply hfull hcard (he ▸ hsup)
    apply Set.disjoint_left.mpr
    intro y hy
    obtain ⟨C, hc, hyC⟩ := hused y hy
    exact Set.disjoint_left.mp (Finset.mem_filter.mp hc).2 hyC
  · push Not at hused
    obtain ⟨z, hz, hzout⟩ := hused
    have hsm : (X.erase z).card ≤ 4 := by rw [Finset.card_erase_of_mem hz, hcard]
    have hcov (A : Set α) (hA : A ∈ F) (hd : Disjoint A (B : Set α)) : A ⊆ (X.erase z : Finset α) := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun he => hzout A (Finset.mem_filter.mpr ⟨hA, hd⟩) (he ▸ hy),
        hcover A hA hd hy⟩
    obtain ⟨x, hx, hm, hab⟩ := abundant_of_four_exterior hF hB h3 hsm hcov
    exact ⟨x, (Finset.union_subset_union (Finset.Subset.refl B) (Finset.erase_subset z X)) hx, hm, hab⟩

theorem fiveExteriorBudget : FiveExteriorBudget := by
  intro α F B X hF hB h3 h5 hcover hbudget
  apply reduce_five_cover hF hB h3 h5 hcover
  intro hcard hXF hdis
  by_cases hr : ∀ b ∈ B, 2 * occurrence F b < F.card
  · obtain ⟨x, hx, _, hm, hab⟩ := five_full hF hB h3 hr hcard hXF hdis hcover (by omega)
    exact ⟨x, Finset.mem_union_right _ hx, hm, hab⟩
  · push Not at hr
    obtain ⟨x, hx, hab⟩ := hr
    exact ⟨x, Finset.mem_union_left _ hx, ⟨B, hB, hx⟩, hab⟩

/-- A cover of size at most five suffices when at most two triples in it are members. -/
theorem abundant_of_five_exterior_few_triples {B X : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3) (h5 : X.card ≤ 5)
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (htwo : (triplesInside F X).card ≤ 2) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  apply reduce_five_cover hF hB h3 h5 hcover
  intro hcard hXF hdis
  by_cases hr : ∀ b ∈ B, 2 * occurrence F b < F.card
  · obtain ⟨x, hx, _, hm, hab⟩ := fiveExteriorFewTriplesClaim α F B X
      hF hB h3 hr hcard hXF hdis hcover htwo
    exact ⟨x, Finset.mem_union_right _ hx, hm, hab⟩
  · push Not at hr
    obtain ⟨x, hx, hab⟩ := hr
    exact ⟨x, Finset.mem_union_left _ hx, ⟨B, hB, hx⟩, hab⟩

theorem fiveExterior_of_morris (hM : MorrisThreeTriples.{u}) {B X : Finset α}
    (hF : UnionClosed F) (hB : (B : Set α) ∈ F) (h3 : B.card = 3) (h5 : X.card ≤ 5)
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  by_cases htwo : (triplesInside F X).card ≤ 2
  · exact abundant_of_five_exterior_few_triples hF hB h3 h5 hcover htwo
  · apply reduce_five_cover hF hB h3 h5 hcover
    intro hcard hXF _
    obtain ⟨x, hx, hab⟩ := hM α F X hF hcard (by omega)
    exact ⟨x, Finset.mem_union_right _ hx, ⟨X, hXF, hx⟩, hab⟩

namespace TraceExamples

/-- The three exterior blocks have pairwise union X. Exactly two have size three. -/
def fiveExteriorExample : Finset (Finset (Fin 8)) :=
  let B : Finset (Fin 8) := {0,1,2}
  let X : Finset (Fin 8) := {3,4,5,6,7}
  let block (R : Finset (Fin 8)) (i : Fin 8) := ({R, insert i R, R ∪ B} : Finset _)
  {∅, B} ∪ block {5,6,7} 2 ∪ block {3,4,7} 0 ∪ block {3,4,5,6} 1 ∪
    B.powerset.image (fun T => X ∪ T)

set_option maxRecDepth 8192 in
theorem fiveExteriorExample_verified :
    let G := fiveExteriorExample
    let B : Finset (Fin 8) := {0,1,2}
    let X : Finset (Fin 8) := {3,4,5,6,7}
    (∀ A ∈ G, ∀ C ∈ G, A ∪ C ∈ G) ∧ B ∈ G ∧ X ∈ G ∧ G.card = 19 ∧
    (∀ A ∈ G, A.Nonempty → 3 ≤ A.card) ∧ (∀ A ∈ G, Disjoint A B → A ⊆ X) ∧
    ((X.powersetCard 3).filter (fun T => T ∈ G)) = {{5,6,7}, {3,4,7}} ∧
    (∀ i : Fin 8, (G.filter (fun A => i ∈ A)).card = if i.val < 3 then 9 else 14) := by
  decide

end TraceExamples
end Frankl

#print axioms Frankl.fiveExteriorFewTriplesClaim
#print axioms Frankl.fiveExteriorBudget
#print axioms Frankl.full_extensions
#print axioms Frankl.abundant_of_five_exterior_few_triples
#print axioms Frankl.fiveExterior_of_morris
#print axioms Frankl.TraceExamples.fiveExteriorExample_verified
