import FranklPairedTraces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false

namespace Frankl

/-- If a three-element member is rare and four exterior points cover every
member disjoint from it, one of the exterior points is abundant. -/
def FourExteriorClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (B X : Finset α),
    UnionClosed F → (B : Set α) ∈ F → B.card = 3 →
    (∀ b ∈ B, 2 * occurrence F b < F.card) →
    X.card ≤ 4 → (∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) →
    ∃ x ∈ X, x ∉ B ∧ (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

open scoped BigOperators Classical

variable {α ι : Type*} {F : Finset (Set α)}

noncomputable def traceOn (I : Finset ι) (p : ι → α) (A : Set α) : Finset ι :=
  I.filter (fun i => p i ∈ A)

theorem rare_sum (I : Finset ι) (p : ι → α)
    (hr : ∀ i ∈ I, 2 * occurrence F (p i) < F.card) :
    2 * (∑ A ∈ F, ((traceOn I p A).card : ℤ)) + I.card ≤ (I.card : ℤ) * F.card := by
  have doubleCount : (∑ A ∈ F, (traceOn I p A).card) = ∑ i ∈ I, occurrence F (p i) := by
    simp only [traceOn, occurrence, Finset.card_filter]
    exact Finset.sum_comm
  have hz : (∑ A ∈ F, ((traceOn I p A).card : ℤ)) = ∑ i ∈ I, (occurrence F (p i) : ℤ) := by
    simpa only [Nat.cast_sum] using congrArg (fun n : ℕ => (n : ℤ)) doubleCount
  rw [hz]
  calc
    _ = ∑ i ∈ I, (2 * (occurrence F (p i) : ℤ) + 1) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ _i ∈ I, (F.card : ℤ) := Finset.sum_le_sum fun i hi => by
      exact_mod_cast (hr i hi)
    _ = _ := by simp

private def margin (M : Finset (Finset (Fin 3))) : ℤ :=
  ∑ T ∈ M, (2 * (T.card : ℤ) - 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- All eight possible subsets of the triple are represented by finite sets.
Each inequality is checked over the 256 possible collections of these subsets. -/
private theorem triple_table : ∀ M : Finset (Finset (Fin 3)), Finset.univ ∈ M →
    (∀ U ∈ M, ∀ V ∈ M, U ∪ V ∈ M) →
    1 ≤ (M.card : ℤ) ∧ -1 ≤ margin M ∧ (margin M < 0 → 3 ≤ (M.card : ℤ)) ∧
    (∅ ∉ M → 3 * (M.card : ℤ) ≤ 7 * margin M) ∧
    ((∀ T ∈ M, T = ∅ ∨ T = Finset.univ) → (M.card : ℤ) ≤ 2 ∧ 0 ≤ margin M) := by
  decide

theorem three_le_of_rare {A : Set α} (hF : UnionClosed F)
    (hA : A ∈ F) (hne : A.Nonempty) (hfin : A.Finite)
    (hr : ∀ x ∈ A, 2 * occurrence F x < F.card) : 3 ≤ A.ncard := by
  have hpos := hne.ncard_pos hfin
  by_contra! h
  have h12 : A.ncard = 1 ∨ A.ncard = 2 := by omega
  obtain ⟨p, q, hpq⟩ : ∃ p q : α, A = {p,q} := by
    rcases h12 with h1 | h2
    · obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp h1
      exact ⟨p, p, by simpa using hp⟩
    · obtain ⟨p, q, _, hpq⟩ := Set.ncard_eq_two.mp h2
      exact ⟨p, q, hpq⟩
  rw [hpq] at hA hr
  obtain ⟨x, hx, hfreq⟩ := abundant_in_pair hF hA
  exact (hr x hx).not_ge hfreq

private theorem large_subsets_bound (X : Finset α) (hX : X.card ≤ 4) :
    (insert X (X.powersetCard 3)).card ≤ 5 := by
  have h := Finset.card_insert_le X (X.powersetCard 3)
  rw [Finset.card_powersetCard] at h
  have hchoose := Nat.choose_le_choose 3 hX
  have hfour : (4 : ℕ).choose 3 = 4 := by decide
  omega

/-- The empty remainder has allowance 4. A remainder of size at least three
inside X has allowance 2. There are at most five of the latter. -/
private noncomputable def charge (allowed : Finset (Set α)) (R : Set α) : ℤ :=
  (if R = ∅ then 4 else 0) + (if R ∈ allowed then 2 else 0)

private theorem total_charge (Rs allowed : Finset (Set α)) (h : allowed.card ≤ 5) :
    ∑ R ∈ Rs, charge allowed R ≤ 14 := by
  have hsub : Rs.filter (· ∈ allowed) ⊆ allowed := fun _ hR => (Finset.mem_filter.mp hR).2
  have hcard := Finset.card_le_card hsub
  have htwo : (∑ R ∈ Rs, (if R ∈ allowed then (2 : ℤ) else 0)) =
      ((Rs.filter (· ∈ allowed)).card : ℤ) * 2 := by
    rw [← Finset.sum_filter]; simp
  simp only [charge, Finset.sum_add_distrib, htwo, Finset.sum_ite_eq']
  split <;> omega

noncomputable def fiber (F : Finset (Set α)) (B R : Set α) :=
  F.filter (fun A => A \ B = R)

noncomputable def tripleWeight (p : Fin 3 → α) (A : Set α) : ℤ :=
  2 * ((traceOn Finset.univ p A).card : ℤ) - 3

theorem triple_fiber_bounds (p : Fin 3 → α) {B R : Set α}
    (hp : ∀ i, p i ∈ B) (honto : ∀ x ∈ B, ∃ i, p i = x)
    (hF : UnionClosed F) (hB : B ∈ F) (hR : R ∈ F.image (fun A => A \ B)) :
    let G := fiber F B R
    let d := ∑ A ∈ G, tripleWeight p A
    1 ≤ (G.card : ℤ) ∧ -1 ≤ d ∧ (d < 0 → 3 ≤ (G.card : ℤ)) ∧
      (R ∉ F → 3 * (G.card : ℤ) ≤ 7 * d) ∧
      ((∀ A ∈ G, A = ∅ ∨ A = B) → (G.card : ℤ) ≤ 2 ∧ 0 ≤ d) := by
  let G := fiber F B R
  let m := traceOn Finset.univ p
  let M := G.image m
  have hinj : Set.InjOn m (↑G) := by
    intro A hA C hC he
    have hext := (Finset.mem_filter.mp hA).2.trans (Finset.mem_filter.mp hC).2.symm
    ext x
    by_cases hx : x ∈ B
    · obtain ⟨i, rfl⟩ := honto x hx
      simpa [m, traceOn] using Finset.ext_iff.mp he i
    · simpa [hx] using Set.ext_iff.mp hext x
  have htop : Finset.univ ∈ M := by
    obtain ⟨A, hA, hrem⟩ := Finset.mem_image.mp hR
    refine Finset.mem_image.mpr ⟨A ∪ B, Finset.mem_filter.mpr ⟨hF _ hA _ hB, ?_⟩, ?_⟩
    · simpa only [Set.union_sdiff_right] using hrem
    · ext i; simp [m, traceOn, hp]
  have hclosed : ∀ U ∈ M, ∀ V ∈ M, U ∪ V ∈ M := by
    intro U hU V hV
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨hAF, ha⟩ := Finset.mem_filter.mp hA
    obtain ⟨hCF, hc⟩ := Finset.mem_filter.mp hC
    refine Finset.mem_image.mpr ⟨A ∪ C, Finset.mem_filter.mpr ⟨hF _ hAF _ hCF, ?_⟩, ?_⟩
    · rw [Set.union_sdiff_distrib, ha, hc, Set.union_self]
    · ext i; simp [m, traceOn]
  have hm : M.card = G.card := Finset.card_image_of_injOn hinj
  have hd : margin M = ∑ A ∈ G, tripleWeight p A := Finset.sum_image hinj
  obtain ⟨hn, hmin, hneg, hmissing, hbase⟩ := triple_table M htop hclosed
  rw [hm] at hn
  rw [hd] at hmin
  rw [hm, hd] at hneg hmissing hbase
  refine ⟨hn, hmin, hneg, fun hnot => hmissing ?_, fun hsmall => hbase ?_⟩
  · intro hzero
    obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hzero
    obtain ⟨hAF, ha⟩ := Finset.mem_filter.mp hA
    have hdis : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro x hxA hxB
      obtain ⟨i, rfl⟩ := honto x hxB
      have hi : i ∈ m A := by simp [m, traceOn, hxA]
      simp [he] at hi
    rw [sdiff_eq_self_iff_disjoint.mpr hdis.symm] at ha
    exact hnot (ha ▸ hAF)
  · intro T hT
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hT
    rcases hsmall A hA with rfl | rfl
    · left; simp [m, traceOn]
    · right; ext i; simp [m, traceOn, hp]

theorem empty_fiber_of_rare_triple {B : Finset α} (hF : UnionClosed F)
    (h3 : B.card = 3) (hrB : ∀ x ∈ B, 2 * occurrence F x < F.card) :
    ∀ A ∈ fiber F (B : Set α) ∅, A = ∅ ∨ A = (B : Set α) := by
  intro A hA
  obtain ⟨ha, hext⟩ := Finset.mem_filter.mp hA
  have hsub : A ⊆ (B : Set α) := Set.sdiff_eq_empty.mp hext
  by_cases he : A = ∅
  · exact Or.inl he
  right
  by_contra hne
  have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) B.finite_toSet
  have hge := three_le_of_rare hF ha (Set.nonempty_iff_ne_empty.mpr he)
    (B.finite_toSet.subset hsub) (fun x hx => hrB x (hsub hx))
  rw [Set.ncard_coe_finset, h3] at hlt
  omega

theorem traceOn_id_eq {X : Finset α} {R : Set α} (hRX : R ⊆ (X : Set α)) :
    (traceOn X id R : Set α) = R := by
  ext x
  exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun hx => Finset.mem_filter.mpr ⟨hRX hx, hx⟩⟩

theorem fiber_hits_lower (X : Finset α) (B R : Set α) :
    ((traceOn X id R).card : ℤ) * (fiber F B R).card ≤
      ∑ A ∈ fiber F B R, ((traceOn X id A).card : ℤ) := by
  calc
    _ = ∑ _A ∈ fiber F B R, ((traceOn X id R).card : ℤ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun A hA => by
      have hRA : R ⊆ A := (Finset.mem_filter.mp hA).2 ▸ (show A \ B ⊆ A from Set.sdiff_subset)
      have hsub : traceOn X id R ⊆ traceOn X id A := by
        intro x hx
        obtain ⟨hxX, hxR⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hxX, hRA hxR⟩
      exact_mod_cast Finset.card_le_card hsub

/-- Summing the triple term gives a deficit of at least 3 if all three points
are rare. Its coefficient 5 then forces total weight at least 15 if X is rare. -/
private noncomputable def weight (p : Fin 3 → α) (X : Finset α) (A : Set α) : ℤ :=
  2 - ((traceOn X id A).card : ℤ) - 5 * tripleWeight p A

private theorem fiber_bound (p : Fin 3 → α) {B X : Finset α} {R : Set α}
    (hp : ∀ i, p i ∈ B) (honto : ∀ x ∈ B, ∃ i, p i = x)
    (hF : UnionClosed F) (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hrB : ∀ x ∈ B, 2 * occurrence F x < F.card)
    (h4 : X.card ≤ 4) (hrX : ∀ x ∈ X, 2 * occurrence F x < F.card)
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α))
    (hR : R ∈ F.image (fun A => A \ (B : Set α))) :
    ∑ A ∈ fiber F (B : Set α) R, weight p X A ≤ charge (setsOf (insert X (X.powersetCard 3))) R := by
  let G := fiber F (B : Set α) R
  let allowed := setsOf (insert X (X.powersetCard 3))
  let s := ∑ A ∈ G, ((traceOn X id A).card : ℤ)
  let d := ∑ A ∈ G, tripleWeight p A
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have he : (∑ A ∈ G, weight p X A) = 2 * (G.card : ℤ) - s - 5 * d := by
    simp [weight, s, d, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
  change (∑ A ∈ G, weight p X A) ≤ charge allowed R
  rw [he]
  obtain ⟨hn, hmin, hneg, hm, hb⟩ := triple_fiber_bounds p (B := (B : Set α)) hp honto hF hB hR
  change 1 ≤ (G.card : ℤ) at hn
  change -1 ≤ d at hmin
  change d < 0 → 3 ≤ (G.card : ℤ) at hneg
  change R ∉ F → 3 * (G.card : ℤ) ≤ 7 * d at hm
  change (∀ A ∈ G, A = ∅ ∨ A = (B : Set α)) → (G.card : ℤ) ≤ 2 ∧ 0 ≤ d at hb
  by_cases hRF : R ∈ F
  · by_cases hzero : R = ∅
    · obtain ⟨hbnd, hd⟩ := hb (hzero ▸ empty_fiber_of_rare_triple hF h3 hrB)
      have hc : 4 ≤ charge allowed R := by
        simp only [charge, ite_eq_left hzero]; split <;> decide
      omega
    · have hdis : Disjoint R (B : Set α) := by
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hR
        exact Set.disjoint_sdiff_left
      have hRX := hcover R hRF hdis
      let T := traceOn X id R
      have hT : (T : Set α) = R := traceOn_id_eq hRX
      have hsize : 3 ≤ T.card := by
        rw [← Set.ncard_coe_finset, hT]
        exact three_le_of_rare hF hRF (Set.nonempty_iff_ne_empty.mpr hzero)
          (X.finite_toSet.subset hRX) (fun x hx => hrX x (hRX hx))
      have hsub : T ⊆ X := Finset.filter_subset _ _
      have hallowed : R ∈ allowed := by
        refine Finset.mem_image.mpr ⟨T, ?_, hT⟩
        by_cases ht3 : T.card = 3
        · exact Finset.mem_insert_of_mem (Finset.mem_powersetCard.mpr ⟨hsub, ht3⟩)
        · exact Finset.mem_insert.mpr (Or.inl (Finset.eq_of_subset_of_card_le hsub (by omega)))
      have hs3 : 3 * (G.card : ℤ) ≤ s :=
        (Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (Int.natCast_nonneg _)).trans
          (fiber_hits_lower X (B : Set α) R)
      simp only [charge, ite_eq_right hzero, ite_eq_left hallowed, zero_add]
      omega
  · have hmissing := hm hRF
    have hc : 0 ≤ charge allowed R := by unfold charge; split <;> split <;> decide
    omega

theorem fourExteriorClaim : FourExteriorClaim := by
  intro α F B X hF hB h3 hrB h4 hcover
  by_contra hno
  have hpos := Finset.card_pos.mpr ⟨(B : Set α), hB⟩
  have hrX (x : α) (hx : x ∈ X) : 2 * occurrence F x < F.card := by
    by_contra! hab
    have hocc : 0 < occurrence F x := by omega
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hocc
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hA
    exact hno ⟨x, hx, fun hxB => (hrB x hxB).not_ge hab, ⟨A, hAF, hxA⟩, hab⟩
  let e : B ≃ Fin 3 := Finset.equivFinOfCardEq h3
  let p (i : Fin 3) : α := e.symm i
  have hp (i : Fin 3) : p i ∈ B := (e.symm i).property
  have honto (x : α) (hx : x ∈ B) : ∃ i, p i = x := ⟨e ⟨x, hx⟩, by simp [p]⟩
  let Rs := F.image (fun A => A \ (B : Set α))
  let allowed := setsOf (insert X (X.powersetCard 3))
  have fee : allowed.card ≤ 5 := (setsOf_card _).trans_le (large_subsets_bound X h4)
  have partition : (∑ R ∈ Rs, ∑ A ∈ fiber F (B : Set α) R, weight p X A) =
      ∑ A ∈ F, weight p X A :=
    Finset.sum_fiberwise_of_maps_to (fun A hA => Finset.mem_image_of_mem _ hA) _
  have bound : (∑ A ∈ F, weight p X A) ≤ 14 := by
    rw [← partition]
    exact (Finset.sum_le_sum fun _ hR => fiber_bound p hp honto hF hB h3 hrB h4 hrX hcover hR).trans
      (total_charge Rs allowed fee)
  have hsumB := rare_sum Finset.univ p (fun i _ => hrB _ (hp i))
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hsumB
  have hsumX := rare_sum X id hrX
  have hxprod : (X.card : ℤ) * F.card ≤ 4 * F.card :=
    Int.mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (Int.natCast_nonneg _)
  simp only [weight, tripleWeight, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at bound
  omega

/-- The original abundance conclusion for this class, with the witness in B ∪ X. -/
theorem abundant_of_four_exterior {B X : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3) (h4 : X.card ≤ 4)
    (hcover : ∀ A ∈ F, Disjoint A (B : Set α) → A ⊆ (X : Set α)) :
    ∃ x ∈ B ∪ X, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  by_cases hr : ∀ b ∈ B, 2 * occurrence F b < F.card
  · obtain ⟨x, hx, _, hmem, hab⟩ := fourExteriorClaim α F B X hF hB h3 hr h4 hcover
    exact ⟨x, Finset.mem_union_right _ hx, hmem, hab⟩
  · push Not at hr
    obtain ⟨x, hx, hab⟩ := hr
    exact ⟨x, Finset.mem_union_left _ hx, ⟨B, hB, hx⟩, hab⟩

/-- A counterexample has five distinct exterior witnesses for each three-point
member, even when the ground type or some members are infinite. -/
theorem five_exterior_points_of_failure {B : Finset α} (hF : UnionClosed F)
    (hB : (B : Set α) ∈ F) (h3 : B.card = 3)
    (hfail : ¬ ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x) :
    ∃ Y : Finset α, Y.card = 5 ∧ ∀ x ∈ Y, ∃ A ∈ F, Disjoint A (B : Set α) ∧ x ∈ A := by
  let S : Set α := {x | ∃ A ∈ F, Disjoint A (B : Set α) ∧ x ∈ A}
  obtain ⟨Y, hYS, hY⟩ : ∃ Y : Finset α, (Y : Set α) ⊆ S ∧ Y.card = 5 := by
    by_cases hs : S.Finite
    · have h5 : 5 ≤ hs.toFinset.card := by
        by_contra! hsmall
        obtain ⟨x, _, hm, hx⟩ := abundant_of_four_exterior (X := hs.toFinset) hF hB h3
          (by omega) (fun A hA hd _ hx => hs.mem_toFinset.mpr ⟨A, hA, hd, hx⟩)
        exact hfail ⟨x, hm, hx⟩
      obtain ⟨Y, hsub, hY⟩ := Finset.exists_subset_card_eq h5
      exact ⟨Y, fun _ hx => hs.mem_toFinset.mp (hsub hx), hY⟩
    · exact (show S.Infinite from hs).exists_subset_card_eq 5
  exact ⟨Y, hY, fun _ hx => hYS hx⟩

namespace TraceExamples

/-- Figure 1 of van der Hout and Roos, with the seven used points labeled 0–6.
https://doi.org/10.23952/jano.8.2026.1.02 -/
def fourExteriorExample := ((family {6}).erase {6}).erase {0,1,2,6}

set_option maxRecDepth 8192 in
theorem fourExteriorExample_verified :
    let G := fourExteriorExample
    let B : Finset (Fin 9) := {0,1,2}
    let X : Finset (Fin 9) := {3,4,5,6}
    (∀ A ∈ G, ∀ C ∈ G, A ∪ C ∈ G) ∧ B ∈ G ∧ X ∈ G ∧ G.card = 19 ∧
    (∀ A ∈ G, A.Nonempty → 3 ≤ A.card) ∧ (∀ A ∈ G, Disjoint A B → A ⊆ X) ∧
    (G.filter (fun A => 0 ∉ A ∧ 1 ∉ A ∧ 2 ∉ A ∧ insert 2 A ∈ G)) = {{3,4,6}, X} ∧
    (∀ i : Fin 9, (G.filter (fun A => i ∈ A)).card =
      if i.val < 3 then 9 else if i.val < 6 then 14 else if i.val = 6 then 17 else 0) := by
  decide

end TraceExamples
end Frankl

#print axioms Frankl.fourExteriorClaim
#print axioms Frankl.abundant_of_four_exterior
#print axioms Frankl.five_exterior_points_of_failure
#print axioms Frankl.TraceExamples.fourExteriorExample_verified
