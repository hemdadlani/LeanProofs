import Frankl
import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

namespace Frankl

/-!
Continuation: remove the parity restriction from the one-collision result.
The target is a sufficient condition, not the full conjecture:
for a,b in a member B, if A ↦ A ∪ B loses at most one distinct image among
members avoiding a and b, then an element of B is abundant.
-/

def OneCollisionClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)), UnionClosed F →
    ∀ (a b : α) (B : Set α), B ∈ F → a ∈ B → b ∈ B →
      (avoiding F a b).card - (unionImages F a b B).card ≤ 1 →
      ∃ c ∈ B, F.card ≤ 2 * occurrence F c

theorem collision_supplies_element {α : Type*} (F : Finset (Set α))
    (a b : α) (B : Set α)
    (hd : 0 < (avoiding F a b).card - (unionImages F a b B).card) :
    ∃ A ∈ avoiding F a b, ∃ c ∈ B, c ∈ A := by
  classical
  by_contra h
  have hinj : Set.InjOn (fun A : Set α => A ∪ B) (↑(avoiding F a b)) := by
    intro A hA C hC heq
    change A ∪ B = C ∪ B at heq
    ext x
    constructor
    · intro hx
      have hx' : x ∈ C ∪ B := heq ▸ (show x ∈ A ∪ B from Or.inl hx)
      rcases hx' with hxC | hxB
      · exact hxC
      · exact False.elim (h ⟨A, hA, x, hxB, hx⟩)
    · intro hx
      have hx' : x ∈ A ∪ B := heq.symm ▸ (show x ∈ C ∪ B from Or.inl hx)
      rcases hx' with hxA | hxB
      · exact hxA
      · exact False.elim (h ⟨C, hC, x, hxB, hx⟩)
  have heq : (unionImages F a b B).card = (avoiding F a b).card :=
    Finset.card_image_of_injOn hinj
  omega

theorem covering_saturated {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 1)
    (hra : 2 * occurrence F a < F.card)
    (hrb : 2 * occurrence F b < F.card) :
    ∀ C ∈ F, a ∈ C → b ∈ C → B ⊆ C := by
  classical
  have hf := one_collision_failure F hF hB ha hb hd hra hrb
  have hbal := occurrence_balance F a b
  have himage : unionImages F a b B ⊆ covering F a b := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_filter.mpr
      ⟨hF A (Finset.mem_filter.mp hA).1 B hB, Or.inr ha, Or.inr hb⟩
  have heq : unionImages F a b B = covering F a b :=
    Finset.eq_of_subset_of_card_le himage (by omega)
  intro C hC haC hbC
  have hcover : C ∈ covering F a b := Finset.mem_filter.mpr ⟨hC, haC, hbC⟩
  rw [← heq] at hcover
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hcover
  exact Set.subset_union_right

theorem dominates_one {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) (a b c : α)
    (hc : ∀ A ∈ F, a ∈ A → b ∈ A → c ∈ A) :
    (∀ A ∈ F, a ∈ A → c ∈ A) ∨ (∀ A ∈ F, b ∈ A → c ∈ A) := by
  classical
  by_cases ha : ∀ A ∈ F, a ∈ A → c ∈ A
  · exact Or.inl ha
  right
  intro C hC hbC
  by_contra hcC
  apply ha
  intro A hA haA
  have hUnion := hc (A ∪ C) (hF A hA C hC) (Or.inl haA) (Or.inr hbC)
  exact hUnion.resolve_right hcC

theorem occurrence_strict_of_extra {α : Type*} (F : Finset (Set α))
    (a c : α) (hdom : ∀ A ∈ F, a ∈ A → c ∈ A)
    {C : Set α} (hC : C ∈ F) (hcC : c ∈ C) (haC : a ∉ C) :
    occurrence F a < occurrence F c := by
  classical
  have hnot : C ∉ F.filter (fun A => a ∈ A) := by simp [haC]
  have hsub : insert C (F.filter (fun A => a ∈ A)) ⊆
      F.filter (fun A => c ∈ A) := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA
    · exact Finset.mem_filter.mpr ⟨hC, hcC⟩
    · obtain ⟨hAF, haA⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hAF, hdom A hAF haA⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hcard
  unfold occurrence
  omega

theorem abundant_in_member_of_one_collision {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 1) :
    ∃ c ∈ B, F.card ≤ 2 * occurrence F c := by
  classical
  by_cases hra : F.card ≤ 2 * occurrence F a
  · exact ⟨a, ha, hra⟩
  by_cases hrb : F.card ≤ 2 * occurrence F b
  · exact ⟨b, hb, hrb⟩
  have hra' : 2 * occurrence F a < F.card := by omega
  have hrb' : 2 * occurrence F b < F.card := by omega
  obtain ⟨hn, hab, hdef⟩ := one_collision_failure F hF hB ha hb hd hra' hrb'
  obtain ⟨C, hC, c, hcB, hcC⟩ := collision_supplies_element F a b B (by omega)
  obtain ⟨hCF, haC, hbC⟩ := Finset.mem_filter.mp hC
  have hcover := covering_saturated F hF hB ha hb hd hra' hrb'
  have hdom := dominates_one F hF a b c (fun A hA haA hbA => hcover A hA haA hbA hcB)
  refine ⟨c, hcB, ?_⟩
  rcases hdom with hdom | hdom
  · have hlt := occurrence_strict_of_extra F a c hdom hCF hcC haC
    omega
  · have hlt := occurrence_strict_of_extra F b c hdom hCF hcC hbC
    omega

theorem oneCollisionClaim : OneCollisionClaim := by
  intro α F hF a b B hB ha hb hd
  exact abundant_in_member_of_one_collision F hF hB ha hb hd

-- A small extension: even-sized families may lose two images instead of one.
-- This remains a sufficient condition, not a proof of the full conjecture.
theorem abundant_in_member_of_two_collisions_even {α : Type*}
    (F : Finset (Set α)) (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (heven : ∃ k : ℕ, F.card = k + k)
    (hd : (avoiding F a b).card - (unionImages F a b B).card ≤ 2) :
    ∃ c ∈ B, F.card ≤ 2 * occurrence F c := by
  classical
  by_cases hra : F.card ≤ 2 * occurrence F a
  · exact ⟨a, ha, hra⟩
  by_cases hrb : F.card ≤ 2 * occurrence F b
  · exact ⟨b, hb, hrb⟩
  obtain ⟨k, hk⟩ := heven
  have hbound := collision_bound F hF hB ha hb
  have hbal := occurrence_balance F a b
  have hle := unionImages_card_le F hF hB ha hb
  have hcounts : occurrence F a + 1 = k ∧ occurrence F b + 1 = k := by omega
  have hpositive : 0 < (avoiding F a b).card - (unionImages F a b B).card := by
    omega
  have heqcard : (covering F a b).card = (unionImages F a b B).card := by omega
  have hsub : unionImages F a b B ⊆ covering F a b := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    exact Finset.mem_filter.mpr
      ⟨hF A (Finset.mem_filter.mp hA).1 B hB, Or.inr ha, Or.inr hb⟩
  have heq : unionImages F a b B = covering F a b :=
    Finset.eq_of_subset_of_card_le hsub heqcard.le
  have hcover : ∀ C ∈ F, a ∈ C → b ∈ C → B ⊆ C := by
    intro C hC haC hbC
    have hmem : C ∈ covering F a b := Finset.mem_filter.mpr ⟨hC, haC, hbC⟩
    rw [← heq] at hmem
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hmem
    exact Set.subset_union_right
  obtain ⟨C, hC, c, hcB, hcC⟩ := collision_supplies_element F a b B hpositive
  obtain ⟨hCF, haC, hbC⟩ := Finset.mem_filter.mp hC
  have hdom := dominates_one F hF a b c (fun A hA haA hbA => hcover A hA haA hbA hcB)
  refine ⟨c, hcB, ?_⟩
  rcases hdom with hdom | hdom
  · have hlt := occurrence_strict_of_extra F a c hdom hCF hcC haC
    omega
  · have hlt := occurrence_strict_of_extra F b c hdom hCF hcC hbC
    omega

-- A separating union-closed family which the one-collision criterion cannot cover.
-- It DOES satisfy Frankl's conjecture: each element appears 42 times out of 64.
def thresholdFamily : Finset (Finset (Fin 7)) :=
  Finset.univ.powerset.filter (fun A => 4 ≤ A.card)

theorem threshold_union_closed :
    ∀ A ∈ thresholdFamily, ∀ B ∈ thresholdFamily, A ∪ B ∈ thresholdFamily := by
  intro A hA B _
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
    (Finset.mem_filter.mp hA).2.trans (Finset.card_le_card Finset.subset_union_left)⟩

theorem threshold_card : thresholdFamily.card = 64 := by decide

theorem threshold_counts : ∀ i : Fin 7,
    (thresholdFamily.filter (fun A => i ∈ A)).card = 42 := by decide

theorem threshold_separating : ∀ a b : Fin 7, a ≠ b →
    ∃ A ∈ thresholdFamily, a ∈ A ∧ b ∉ A := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
theorem threshold_no_one_collision :
    ∀ B ∈ thresholdFamily, ∀ a ∈ B, ∀ b ∈ B,
      2 ≤ (thresholdFamily.filter (fun A => a ∉ A ∧ b ∉ A)).card -
        ((thresholdFamily.filter (fun A => a ∉ A ∧ b ∉ A)).image
          (fun A => A ∪ B)).card := by
  decide

theorem setsOf_avoiding_card {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (a b : α) :
    (avoiding (setsOf G) a b).card = (G.filter (fun A => a ∉ A ∧ b ∉ A)).card := by
  classical
  unfold avoiding setsOf
  rw [Finset.filter_image]
  simpa only [Finset.mem_coe] using
    (Finset.card_image_of_injective (f := fun A : Finset α => (A : Set α))
      (G.filter (fun A => a ∉ A ∧ b ∉ A)) Finset.coe_injective)

theorem setsOf_unionImages_card {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (a b : α) (B : Finset α) :
    (unionImages (setsOf G) a b (B : Set α)).card =
      ((G.filter (fun A => a ∉ A ∧ b ∉ A)).image (fun A => A ∪ B)).card := by
  classical
  unfold unionImages avoiding setsOf
  rw [Finset.filter_image, Finset.image_image]
  simpa only [Finset.mem_coe, Finset.image_image, Function.comp_def, Finset.coe_union] using
    (Finset.card_image_of_injective (f := fun A : Finset α => (A : Set α))
      ((G.filter (fun A => a ∉ A ∧ b ∉ A)).image (fun A => A ∪ B))
      Finset.coe_injective)

-- The failure of the sufficient condition, expressed in the original domain.
theorem threshold_barrier_verified :
    UnionClosed (setsOf thresholdFamily) ∧
    (setsOf thresholdFamily).card = 64 ∧
    (∀ c : Fin 7, occurrence (setsOf thresholdFamily) c = 42) ∧
    (∀ B ∈ setsOf thresholdFamily, ∀ a ∈ B, ∀ b ∈ B,
      2 ≤ (avoiding (setsOf thresholdFamily) a b).card -
        (unionImages (setsOf thresholdFamily) a b B).card) := by
  classical
  refine ⟨setsOf_unionClosed thresholdFamily threshold_union_closed,
    ?_, ?_, ?_⟩
  · simpa [setsOf_card] using threshold_card
  · intro c
    simpa [setsOf_occurrence] using threshold_counts c
  · intro B hB a ha b hb
    simp only [setsOf, Finset.mem_image] at hB
    obtain ⟨B, hB, rfl⟩ := hB
    simpa [setsOf_avoiding_card, setsOf_unionImages_card] using
      threshold_no_one_collision B hB a ha b hb

theorem threshold_satisfies_original :
    (∃ A ∈ setsOf thresholdFamily, Set.Nonempty A) ∧
    (∃ c : Fin 7, (∃ A ∈ setsOf thresholdFamily, c ∈ A) ∧
      (setsOf thresholdFamily).card ≤ 2 * occurrence (setsOf thresholdFamily) c) := by
  classical
  have htop : (Finset.univ : Finset (Fin 7)) ∈ thresholdFamily := by decide
  have hmem : ((Finset.univ : Finset (Fin 7)) : Set (Fin 7)) ∈ setsOf thresholdFamily :=
    Finset.mem_image.mpr ⟨_, htop, rfl⟩
  refine ⟨⟨_, hmem, 0, by simp⟩, 0, ⟨_, hmem, by simp⟩, ?_⟩
  rw [setsOf_card, setsOf_occurrence, threshold_card, threshold_counts]
  decide

end Frankl

#print axioms Frankl.oneCollisionClaim
#print axioms Frankl.abundant_in_member_of_two_collisions_even
#print axioms Frankl.threshold_barrier_verified
#print axioms Frankl.threshold_separating
#print axioms Frankl.threshold_satisfies_original
