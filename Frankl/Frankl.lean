import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic
import Lean.Elab.Tactic.Omega

/-!
Frankl's conjecture is stated below but is NOT proved in this file.
The checked partial results are the singleton/two-element-member case and
a collision-count extension of its injection argument. No novelty is claimed.

Literature consulted:
* Bruhn--Schaudt, Sections 2, 4, 5: separating-family reduction, small members,
  and the Poonen obstruction instantiated below.
  https://www.uni-ulm.de/fileadmin/website_uni_ulm/mawi.inst.081/Henning/UCSurvey.pdf
* Roberts--Simpson: a minimum-size counterexample has odd cardinality.
  https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf
* Costa--Sadhu (2026): a universal abundance bound below one half.
  https://arxiv.org/abs/2610.02295

The missing global step is to guarantee a useful choice of B, a, b with
sufficiently few collisions, or to find a different argument for other families.
The obstruction below disproves only the claim that a smallest three-element
member must contain an abundant element. It satisfies Frankl's conjecture.
-/

set_option autoImplicit false

namespace Frankl

def UnionClosed {α : Type*} (F : Finset (Set α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

noncomputable def occurrence {α : Type*} (F : Finset (Set α)) (x : α) : ℕ := by
  classical
  exact (F.filter (fun A => x ∈ A)).card

-- This is the conjecture's statement, not an asserted theorem.
def Conjecture : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)),
    UnionClosed F →
    (∃ A ∈ F, Set.Nonempty A) →
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

noncomputable def avoiding {α : Type*} (F : Finset (Set α)) (a b : α) := by
  classical
  exact F.filter (fun A => a ∉ A ∧ b ∉ A)

noncomputable def covering {α : Type*} (F : Finset (Set α)) (a b : α) := by
  classical
  exact F.filter (fun A => a ∈ A ∧ b ∈ A)

noncomputable def unionImages {α : Type*} (F : Finset (Set α)) (a b : α)
    (B : Set α) := by
  classical
  exact (avoiding F a b).image (fun A => A ∪ B)

-- Exact accounting of the four membership patterns of a and b.
theorem occurrence_balance {α : Type*} (F : Finset (Set α)) (a b : α) :
    F.card + (covering F a b).card =
      occurrence F a + occurrence F b + (avoiding F a b).card := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [occurrence, covering, avoiding]
  | @insert A F hA ih =>
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;>
      simp_all [occurrence, covering, avoiding, Finset.filter_insert] <;> omega

theorem unionImages_card_le {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B) :
    (unionImages F a b B).card ≤ (covering F a b).card := by
  classical
  apply Finset.card_le_card
  intro C hC
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
  have hAF := (Finset.mem_filter.mp hA).1
  exact Finset.mem_filter.mpr ⟨hF A hAF B hB, Or.inr ha, Or.inr hb⟩

-- The collision deficit is explicit; it is not silently assumed to vanish.
theorem collision_bound {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B) :
    F.card ≤ occurrence F a + occurrence F b +
      ((avoiding F a b).card - (unionImages F a b B).card) := by
  have h₁ := occurrence_balance F a b
  have h₂ := unionImages_card_le F hF hB ha hb
  omega

-- A sufficient condition for larger B, with its injectivity hypothesis explicit.
theorem abundant_of_injective_union {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hinj : Set.InjOn (fun A : Set α => A ∪ B) (↑(avoiding F a b))) :
    (F.card ≤ 2 * occurrence F a) ∨ (F.card ≤ 2 * occurrence F b) := by
  classical
  have heq : (unionImages F a b B).card = (avoiding F a b).card :=
    Finset.card_image_of_injOn hinj
  have h := collision_bound F hF hB ha hb
  omega

-- Includes the singleton case a = b.
theorem abundant_of_pair_mem {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} (hab : ({a, b} : Set α) ∈ F) :
    ∃ x : α, (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x := by
  classical
  have hinj : Set.InjOn (fun A : Set α => A ∪ {a, b}) (↑(avoiding F a b)) := by
    intro A hA C hC heq
    have hA' := (Finset.mem_filter.mp hA).2
    have hC' := (Finset.mem_filter.mp hC).2
    ext x
    have hx := Set.ext_iff.mp heq x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    by_cases hxa : x = a
    · subst x; simp [hA'.1, hC'.1]
    by_cases hxb : x = b
    · subst x; simp [hA'.2, hC'.2]
    simpa [hxa, hxb] using hx
  obtain h | h := abundant_of_injective_union F hF hab (by simp) (by simp) hinj
  · exact ⟨a, ⟨{a, b}, hab, by simp⟩, h⟩
  · exact ⟨b, ⟨{a, b}, hab, by simp⟩, h⟩

-- One collision is also harmless when the family has even cardinality.
theorem abundant_of_one_collision_even {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (heven : ∃ k : ℕ, F.card = k + k)
    (hcollision : (avoiding F a b).card - (unionImages F a b B).card ≤ 1) :
    (F.card ≤ 2 * occurrence F a) ∨ (F.card ≤ 2 * occurrence F b) := by
  have h := collision_bound F hF hB ha hb
  obtain ⟨k, hk⟩ := heven
  omega

-- Exact remaining obstruction when the loss of distinct images is at most one.
theorem one_collision_failure {α : Type*} (F : Finset (Set α))
    (hF : UnionClosed F) {a b : α} {B : Set α}
    (hB : B ∈ F) (ha : a ∈ B) (hb : b ∈ B)
    (hcollision : (avoiding F a b).card - (unionImages F a b B).card ≤ 1)
    (haRare : 2 * occurrence F a < F.card)
    (hbRare : 2 * occurrence F b < F.card) :
    F.card = 2 * occurrence F a + 1 ∧
    occurrence F a = occurrence F b ∧
    (avoiding F a b).card - (unionImages F a b B).card = 1 := by
  have h := collision_bound F hF hB ha hb
  omega

-- The k = 3 example from Bruhn--Schaudt, Section 4 (Poonen's construction).
-- This refutes a stronger local claim, NOT Frankl's conjecture.
def obstruction : Finset (Finset (Fin 9)) :=
  {{0, 1, 2},
   {4, 5, 6, 7, 8},
   {0, 4, 5, 6, 7, 8},
   {0, 1, 2, 4, 5, 6, 7, 8},
   {3, 5, 6, 7, 8},
   {0, 3, 5, 6, 7, 8},
   {0, 1, 2, 3, 5, 6, 7, 8},
   {3, 4, 6, 7, 8},
   {1, 3, 4, 6, 7, 8},
   {0, 1, 2, 3, 4, 6, 7, 8},
   {3, 4, 5, 7, 8},
   {1, 3, 4, 5, 7, 8},
   {0, 1, 2, 3, 4, 5, 7, 8},
   {3, 4, 5, 6, 8},
   {2, 3, 4, 5, 6, 8},
   {0, 1, 2, 3, 4, 5, 6, 8},
   {3, 4, 5, 6, 7},
   {2, 3, 4, 5, 6, 7},
   {0, 1, 2, 3, 4, 5, 6, 7},
   {3, 4, 5, 6, 7, 8},
   {0, 3, 4, 5, 6, 7, 8},
   {1, 3, 4, 5, 6, 7, 8},
   {0, 1, 3, 4, 5, 6, 7, 8},
   {2, 3, 4, 5, 6, 7, 8},
   {0, 2, 3, 4, 5, 6, 7, 8},
   {1, 2, 3, 4, 5, 6, 7, 8},
   {0, 1, 2, 3, 4, 5, 6, 7, 8}}

theorem obstruction_card : obstruction.card = 27 := by decide

theorem obstruction_union_closed :
    ∀ A ∈ obstruction, ∀ B ∈ obstruction, A ∪ B ∈ obstruction := by
  decide

theorem obstruction_counts : ∀ i : Fin 9,
    (obstruction.filter (fun A => i ∈ A)).card =
      if i.val < 3 then 13 else 23 := by
  decide

theorem obstruction_unique_smallest :
    ({0, 1, 2} : Finset (Fin 9)) ∈ obstruction ∧
    ∀ A ∈ obstruction, A ≠ {0, 1, 2} → 3 < A.card := by
  decide

theorem obstruction_smallest_has_no_abundant_element :
    ∀ i ∈ ({0, 1, 2} : Finset (Fin 9)),
      2 * (obstruction.filter (fun A => i ∈ A)).card < obstruction.card := by
  decide

theorem obstruction_satisfies_frankl :
    ∃ i : Fin 9, (∃ A ∈ obstruction, i ∈ A) ∧
      obstruction.card ≤ 2 * (obstruction.filter (fun A => i ∈ A)).card := by
  decide

-- Transfer the executable finite-set witness to the exact Set-based domain above.
noncomputable def setsOf {α : Type*} (G : Finset (Finset α)) : Finset (Set α) := by
  classical
  exact G.image (fun A : Finset α => (A : Set α))

theorem setsOf_card {α : Type*} (G : Finset (Finset α)) :
    (setsOf G).card = G.card := by
  classical
  exact Finset.card_image_of_injective G Finset.coe_injective

theorem setsOf_occurrence {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (x : α) :
    occurrence (setsOf G) x = (G.filter (fun A => x ∈ A)).card := by
  classical
  unfold occurrence setsOf
  rw [Finset.filter_image]
  simpa only [Finset.mem_coe] using
    (Finset.card_image_of_injective (f := fun A : Finset α => (A : Set α))
      (G.filter (fun A => x ∈ A)) Finset.coe_injective)

theorem setsOf_unionClosed {α : Type*} [DecidableEq α]
    (G : Finset (Finset α))
    (hG : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) : UnionClosed (setsOf G) := by
  classical
  intro A hA B hB
  simp only [setsOf, Finset.mem_image] at hA hB
  obtain ⟨A, hA, rfl⟩ := hA
  obtain ⟨B, hB, rfl⟩ := hB
  exact Finset.mem_image.mpr ⟨A ∪ B, hG A hA B hB, Finset.coe_union A B⟩

-- All hypotheses and all element counts in the original Set-based representation.
theorem obstruction_verified :
    UnionClosed (setsOf obstruction) ∧
    (∃ A ∈ setsOf obstruction, Set.Nonempty A) ∧
    (setsOf obstruction).card = 27 ∧
    (∀ i : Fin 9, occurrence (setsOf obstruction) i =
      if i.val < 3 then 13 else 23) ∧
    (∃ i : Fin 9, (∃ A ∈ setsOf obstruction, i ∈ A) ∧
      (setsOf obstruction).card ≤ 2 * occurrence (setsOf obstruction) i) := by
  classical
  have hmem : (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) ∈ setsOf obstruction :=
    Finset.mem_image.mpr ⟨_, obstruction_unique_smallest.1, rfl⟩
  refine ⟨setsOf_unionClosed obstruction obstruction_union_closed,
    ⟨_, hmem, 0, by simp⟩, ?_, ?_, ?_⟩
  · simpa [setsOf_card] using obstruction_card
  · intro i
    simpa [setsOf_occurrence] using obstruction_counts i
  · obtain ⟨i, ⟨A, hA, hi⟩, hc⟩ := obstruction_satisfies_frankl
    exact ⟨i, ⟨A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hi⟩,
      by simpa [setsOf_card, setsOf_occurrence] using hc⟩

end Frankl

-- Audit the proof dependencies, including the computational checks.
#print axioms Frankl.collision_bound
#print axioms Frankl.abundant_of_pair_mem
#print axioms Frankl.abundant_of_one_collision_even
#print axioms Frankl.one_collision_failure
#print axioms Frankl.obstruction_verified
#print axioms Frankl.obstruction_smallest_has_no_abundant_element
