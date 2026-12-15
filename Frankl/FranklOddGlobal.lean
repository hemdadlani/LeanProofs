import FranklOdd
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace Frankl

/-- In an odd union-closed family, a rare triple with exactly two lost images
has an abundant point somewhere outside it. -/
def OddTwoOutside : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (a b c : α) (B : Set α),
    B = {a, b, c} → a ≠ b → a ≠ c → b ≠ c →
    UnionClosed F → B ∈ F → (∃ k : ℕ, F.card = 2 * k + 1) →
    (avoiding F a b).card - (unionImages F a b B).card = 2 →
    (∀ x ∈ B, 2 * occurrence F x < F.card) →
    ∃ x : α, x ∉ B ∧ (∃ A ∈ F, x ∈ A) ∧ F.card ≤ 2 * occurrence F x

/-!
The reverse implication is by contraposition. Add the empty set to a
hypothetical counterexample and take products on disjoint copies of its ground
type. If the family has m members, squaring multiplies both the family size
and each point's occurrence count by m. Repeating gives an absolute deficit
m − 2·occ(x) of at least 16 for every point in the resulting family.

For each of its m members A take both A and A ∪ B, with B a fresh triple.
Adjoin 25 upper members, each containing the entire old ground type and one
of the 25 traces in oddObstruction other than ∅ and B. Closure is checked for
unions within and across these layers. Each old point now occurs 2·occ(x)+25
times out of 2m+25. Each point in B occurs m+12 times, and every remaining
point occurs at most 25 times. The m lower sets avoiding a,b give m distinct
images, while the 10 upper sets avoiding a,b give 8. Thus a counterexample
would also exist with the specified odd size, rare triple and two lost images.
-/

universe u
variable {α β : Type*}

-- Encode a pair of sets on disjoint ground types as a single set.
private def joinPair : (Set α × Set β) ↪ Set (α ⊕ β) where
  toFun p := {z | match z with
    | .inl x => x ∈ p.1
    | .inr y => y ∈ p.2}
  inj' := by
    intro p q heq
    exact Prod.ext (Set.ext fun x => Set.ext_iff.mp heq (.inl x))
      (Set.ext fun y => Set.ext_iff.mp heq (.inr y))

private def productFamily (F : Finset (Set α)) (G : Finset (Set β)) :
    Finset (Set (α ⊕ β)) := (F.product G).map joinPair

private theorem prod_mem {F : Finset (Set α)} {G : Finset (Set β)}
    {A : Set α} {S : Set β} (hA : A ∈ F) (hS : S ∈ G) :
    joinPair (A, S) ∈ productFamily F G :=
  Finset.mem_map.mpr ⟨(A, S), Finset.mem_product.mpr ⟨hA, hS⟩, rfl⟩

private theorem mem_prod {F : Finset (Set α)} {G : Finset (Set β)} {C}
    (h : C ∈ productFamily F G) : ∃ A ∈ F, ∃ S ∈ G, joinPair (A, S) = C := by
  obtain ⟨⟨A, S⟩, hp, rfl⟩ := Finset.mem_map.mp h
  exact ⟨A, (Finset.mem_product.mp hp).1, S, (Finset.mem_product.mp hp).2, rfl⟩

private theorem join_union (A D : Set α) (S T : Set β) :
    joinPair (A, S) ∪ joinPair (D, T) = joinPair (A ∪ D, S ∪ T) := by
  ext x
  cases x <;> rfl

private theorem product_closed {F : Finset (Set α)} {G : Finset (Set β)}
    (hF : UnionClosed F) (hG : UnionClosed G) : UnionClosed (productFamily F G) := by
  intro C hC D hD
  obtain ⟨A, hA, S, hS, rfl⟩ := mem_prod hC
  obtain ⟨A', hA', T, hT, rfl⟩ := mem_prod hD
  rw [join_union]
  exact prod_mem (hF _ hA _ hA') (hG _ hS _ hT)

@[simp] private theorem prod_card (F : Finset (Set α)) (G : Finset (Set β)) :
    (productFamily F G).card = F.card * G.card := by simp [productFamily]

private theorem occ_left (F : Finset (Set α)) (G : Finset (Set β)) (x : α) :
    occurrence (productFamily F G) (.inl x) = occurrence F x * G.card := by
  classical
  unfold occurrence productFamily
  rw [Finset.filter_map, Finset.card_map]
  change ((F.product G).filter (fun p => x ∈ p.1)).card = _
  exact (congrArg Finset.card (Finset.filter_product_left (s := F) (t := G)
    (fun A => x ∈ A))).trans (Finset.card_product _ _)

private theorem occ_right (F : Finset (Set α)) (G : Finset (Set β)) (y : β) :
    occurrence (productFamily F G) (.inr y) = F.card * occurrence G y := by
  classical
  unfold occurrence productFamily
  rw [Finset.filter_map, Finset.card_map]
  change ((F.product G).filter (fun p => y ∈ p.2)).card = _
  exact (congrArg Finset.card (Finset.filter_product_right (s := F) (t := G)
    (fun A => y ∈ A))).trans (Finset.card_product _ _)

-- A putative counterexample whose absolute deficit is at least d at every point.
private def Deficit (d : ℕ) : Prop :=
  ∃ (α : Type u) (F : Finset (Set α)), UnionClosed F ∧ ∅ ∈ F ∧ 2 ≤ F.card ∧ d ≤ F.card ∧
    ∀ x : α, 2 * occurrence F x + d ≤ F.card

private theorem deficit_of_failure (h : ¬ Conjecture.{u}) : Deficit.{u} 1 := by
  classical
  unfold Conjecture at h
  push Not at h
  obtain ⟨α, F, hF, ⟨A, hA, x, hx⟩, hfail⟩ := h
  let G := insert (∅ : Set α) F
  have hmono : F.card ≤ G.card := Finset.card_le_card (Finset.subset_insert _ _)
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨A, hA⟩
  refine ⟨α, G, ?_, Finset.mem_insert_self _ _, ?_, by omega, ?_⟩
  · intro C hC D hD
    rcases Finset.mem_insert.mp hC with rfl | hCF
    · simpa using hD
    rcases Finset.mem_insert.mp hD with rfl | hDF
    · simpa using hC
    · exact Finset.mem_insert_of_mem (hF _ hCF _ hDF)
  · apply Finset.one_lt_card.mpr
    exact ⟨∅, Finset.mem_insert_self _ _, A, Finset.mem_insert_of_mem hA,
      fun heq => (show x ∉ (∅ : Set α) from Set.notMem_empty x) (heq ▸ hx)⟩
  · intro y
    have heq : occurrence G y = occurrence F y := by simp [G, occurrence, Finset.filter_insert]
    rw [heq]
    by_contra! hab
    have hocc : 0 < occurrence F y := by omega
    obtain ⟨C, hC⟩ := Finset.card_pos.mp hocc
    obtain ⟨hCF, hy⟩ := Finset.mem_filter.mp hC
    have := hfail y ⟨C, hCF, hy⟩
    omega

private theorem double_deficit {d : ℕ} (h : Deficit.{u} d) : Deficit.{u} (2 * d) := by
  classical
  obtain ⟨α, F, hF, hemp, hm, hdcard, hr⟩ := h
  have hzero : joinPair ((∅ : Set α), (∅ : Set α)) = ∅ := by ext y; cases y <;> rfl
  have hmul (t : ℕ) (ht : 2 * t + d ≤ F.card) :
      2 * (t * F.card) + 2 * d ≤ F.card * F.card := by
    have hd : 2 * d ≤ d * F.card := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d hm
    have hh := Nat.mul_le_mul_right F.card ht
    rw [Nat.add_mul, Nat.mul_assoc] at hh
    omega
  refine ⟨α ⊕ α, productFamily F F, product_closed hF hF, hzero ▸ prod_mem hemp hemp,
    ?_, ?_, ?_⟩
  · rw [prod_card]
    exact (show 2 ≤ 2 * 2 by decide).trans (Nat.mul_le_mul hm hm)
  · simpa only [prod_card] using Nat.mul_le_mul hm hdcard
  · intro y
    cases y with
    | inl x => simpa only [occ_left, prod_card] using hmul _ (hr x)
    | inr x => rw [occ_right, prod_card, Nat.mul_comm F.card (occurrence F x)]; exact hmul _ (hr x)

open scoped Classical

private theorem products_disjoint {F F' : Finset (Set α)} {G G' : Finset (Set β)}
    (h : Disjoint G G') : Disjoint (productFamily F G) (productFamily F' G') :=
  (Finset.disjoint_map joinPair).mpr (Finset.disjoint_product.mpr (Or.inr h))

private theorem occ_disjoint_union {F G : Finset (Set α)} (h : Disjoint F G) (x : α) :
    occurrence (F ∪ G) x = occurrence F x + occurrence G x := by
  classical
  unfold occurrence
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private theorem product_avoiding (F : Finset (Set α)) (G : Finset (Set β)) (a b : β) :
    avoiding (productFamily F G) (.inr a) (.inr b) = productFamily F (avoiding G a b) := by
  classical
  unfold avoiding productFamily
  rw [Finset.filter_map]
  exact congrArg (fun t => t.map joinPair) (Finset.filter_product_right (s := F) (t := G)
    (fun A => a ∉ A ∧ b ∉ A))

private theorem product_images (F : Finset (Set α)) (G : Finset (Set β)) (a b : β) (B : Set β) :
    unionImages (productFamily F G) (.inr a) (.inr b) (joinPair ((∅ : Set α), B)) =
      productFamily F (unionImages G a b B) := by
  classical
  unfold unionImages
  rw [product_avoiding]
  ext C
  constructor
  · intro h
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨A, hA, S, hS, rfl⟩ := mem_prod hD
    rw [join_union, Set.union_empty]
    exact prod_mem hA (Finset.mem_image_of_mem _ hS)
  · intro h
    obtain ⟨A, hA, T, hT, rfl⟩ := mem_prod h
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨_, prod_mem hA hS, by rw [join_union, Set.union_empty]⟩

-- The fixed right-hand traces. Every upper trace contains an element outside
-- the triple, which keeps the two layers disjoint after union with the triple.
private def triple : Finset (Fin 9) := {0, 1, 2}
private def lower : Finset (Finset (Fin 9)) := {∅, triple}
private def upper : Finset (Finset (Fin 9)) := oddObstruction \ lower

private theorem lower_card : lower.card = 2 := by decide
private theorem upper_card : upper.card = 25 := by decide
private theorem lower_occ : ∀ y : Fin 9, (lower.filter (fun S => y ∈ S)).card =
    if y ∈ triple then 1 else 0 := by decide
private theorem upper_core_occ : ∀ y ∈ triple, (upper.filter (fun S => y ∈ S)).card = 12 := by decide

set_option maxRecDepth 8192 in
private theorem upper_absorbs :
    ∀ S ∈ oddObstruction, ∀ T ∈ upper, S ∪ T ∈ upper := by
  intro S hS T hT
  have hn : ¬ T ⊆ triple := (by decide : ∀ R ∈ upper, ¬ R ⊆ triple) T hT
  refine Finset.mem_sdiff.mpr ⟨oddObstruction_union_closed _ hS _ (Finset.mem_sdiff.mp hT).1, ?_⟩
  exact fun h => hn (Finset.subset_union_right.trans ((by decide : ∀ R ∈ lower, R ⊆ triple) _ h))

private theorem lift_unions {P Q R : Finset (Finset (Fin 9))}
    (h : ∀ S ∈ P, ∀ T ∈ Q, S ∪ T ∈ R) :
    ∀ S ∈ setsOf P, ∀ T ∈ setsOf Q, S ∪ T ∈ setsOf R := by
  intro S hS T hT
  simp only [setsOf, Finset.mem_image] at hS hT
  obtain ⟨S, hS, rfl⟩ := hS
  obtain ⟨T, hT, rfl⟩ := hT
  exact Finset.mem_image.mpr ⟨S ∪ T, h _ hS _ hT, Finset.coe_union S T⟩

private noncomputable def combined (F : Finset (Set α)) : Finset (Set (α ⊕ Fin 9)) :=
  productFamily F (setsOf lower) ∪ productFamily {Set.univ} (setsOf upper)

private theorem layers_disjoint (F : Finset (Set α)) :
    Disjoint (productFamily F (setsOf lower)) (productFamily {(Set.univ : Set α)} (setsOf upper)) :=
  products_disjoint ((Finset.disjoint_image Finset.coe_injective).mpr
    (by decide : Disjoint lower upper))

set_option maxRecDepth 8192 in
private theorem combined_closed {F : Finset (Set α)} (hF : UnionClosed F) :
    UnionClosed (combined F) := by
  have hlow : UnionClosed (productFamily F (setsOf lower)) :=
    product_closed hF (setsOf_unionClosed lower (by decide))
  have htop : UnionClosed {(Set.univ : Set α)} := by
    intro A hA D hD
    simp_all
  have hu : UnionClosed (productFamily {(Set.univ : Set α)} (setsOf upper)) :=
    product_closed htop (setsOf_unionClosed upper
      (fun S hS T hT => upper_absorbs S (Finset.mem_sdiff.mp hS).1 T hT))
  have mixed {C D} (hC : C ∈ productFamily F (setsOf lower))
      (hD : D ∈ productFamily {(Set.univ : Set α)} (setsOf upper)) :
      C ∪ D ∈ productFamily {(Set.univ : Set α)} (setsOf upper) := by
    obtain ⟨A, _, S, hS, rfl⟩ := mem_prod hC
    obtain ⟨W, hW, T, hT, rfl⟩ := mem_prod hD
    have hw := Finset.mem_singleton.mp hW
    subst W
    rw [join_union, Set.union_univ]
    exact prod_mem (Finset.mem_singleton_self _) (lift_unions
      (fun s hs t ht => upper_absorbs s ((by decide : lower ⊆ oddObstruction) hs) t ht) S hS T hT)
  intro C hC D hD
  rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hD with hD | hD
  · exact Finset.mem_union_left _ (hlow _ hC _ hD)
  · exact Finset.mem_union_right _ (mixed hC hD)
  · rw [Set.union_comm]; exact Finset.mem_union_right _ (mixed hD hC)
  · exact Finset.mem_union_right _ (hu _ hC _ hD)

private theorem combined_card (F : Finset (Set α)) : (combined F).card = 2 * F.card + 25 := by
  rw [combined, Finset.card_union_of_disjoint (layers_disjoint F)]
  simp [setsOf_card, lower_card, upper_card, Nat.mul_comm]

private theorem combined_left (F : Finset (Set α)) (x : α) :
    occurrence (combined F) (.inl x) = 2 * occurrence F x + 25 := by
  rw [combined, occ_disjoint_union (layers_disjoint F), occ_left, occ_left]
  simp [setsOf_card, lower_card, upper_card, occurrence, Finset.filter_singleton, Nat.mul_comm]

private theorem combined_right (F : Finset (Set α)) (y : Fin 9) :
    occurrence (combined F) (.inr y) =
      F.card * (if y ∈ triple then 1 else 0) + (upper.filter (fun S => y ∈ S)).card := by
  rw [combined, occ_disjoint_union (layers_disjoint F), occ_right, occ_right]
  simp [setsOf_occurrence, lower_occ]

private def avoidTags (T : Finset (Finset (Fin 9))) :=
  T.filter (fun A => (0 : Fin 9) ∉ A ∧ 1 ∉ A)

private def imageTags (T : Finset (Finset (Fin 9))) :=
  (avoidTags T).image (fun A => A ∪ triple)

private theorem avoid_tags (T : Finset (Finset (Fin 9))) :
    avoiding (setsOf T) 0 1 = setsOf (avoidTags T) := by
  classical
  simp only [avoiding, setsOf, avoidTags, Finset.filter_image, Finset.mem_coe]

private theorem image_tags (T : Finset (Finset (Fin 9))) :
    unionImages (setsOf T) 0 1 (triple : Set (Fin 9)) = setsOf (imageTags T) := by
  classical
  rw [unionImages, avoid_tags]
  simp only [setsOf, imageTags, Finset.image_image, Function.comp_def, Finset.coe_union]

private theorem combined_loss (F : Finset (Set α)) :
    (avoiding (combined F) (.inr 0) (.inr 1)).card -
    (unionImages (combined F) (.inr 0) (.inr 1)
      (joinPair ((∅ : Set α), (triple : Set (Fin 9))))).card = 2 := by
  classical
  have av_union (L U : Finset (Set (α ⊕ Fin 9))) :
      avoiding (L ∪ U) (.inr 0) (.inr 1) =
        avoiding L (.inr 0) (.inr 1) ∪ avoiding U (.inr 0) (.inr 1) := by
    simp only [avoiding, Finset.filter_union]
  have im_union (L U : Finset (Set (α ⊕ Fin 9))) (B : Set (α ⊕ Fin 9)) :
      unionImages (L ∪ U) (.inr 0) (.inr 1) B =
        unionImages L (.inr 0) (.inr 1) B ∪ unionImages U (.inr 0) (.inr 1) B := by
    simp only [unionImages, av_union, Finset.image_union]
  have ha : Disjoint (setsOf (avoidTags lower)) (setsOf (avoidTags upper)) :=
    (Finset.disjoint_image Finset.coe_injective).mpr (by decide : Disjoint (avoidTags lower) (avoidTags upper))
  have hi : Disjoint (setsOf (imageTags lower)) (setsOf (imageTags upper)) :=
    (Finset.disjoint_image Finset.coe_injective).mpr (by decide : Disjoint (imageTags lower) (imageTags upper))
  simp only [combined, av_union, im_union, product_avoiding, product_images, avoid_tags, image_tags]
  rw [Finset.card_union_of_disjoint (products_disjoint ha),
    Finset.card_union_of_disjoint (products_disjoint hi)]
  simp only [prod_card, setsOf_card, Finset.card_singleton,
    (by decide : (avoidTags lower).card = 1), (by decide : (imageTags lower).card = 1),
    (by decide : (avoidTags upper).card = 10), (by decide : (imageTags upper).card = 8),
    Nat.one_mul, Nat.mul_one]
  omega

/-- The global odd two-collision assertion, even with a rare triple prescribed,
is equivalent to Frankl's full conjecture. -/
theorem conjecture_iff_oddTwoOutside : Conjecture.{u} ↔ OddTwoOutside.{u} := by
  classical
  constructor
  · intro h α F a b c B htriple _ _ _ hF hB _ _ hrare
    obtain ⟨x, hx, hc⟩ := h α F hF ⟨B, hB, a, by simp [htriple]⟩
    exact ⟨x, fun hxB => (hrare x hxB).not_ge hc, hx, hc⟩
  · intro h
    by_contra hbad
    have d := deficit_of_failure hbad
    have d16 : Deficit.{u} 16 := double_deficit (double_deficit (double_deficit (double_deficit d)))
    obtain ⟨α, F, hF, hemp, _, hm, hr⟩ := d16
    let a : α ⊕ Fin 9 := .inr 0
    let b : α ⊕ Fin 9 := .inr 1
    let c : α ⊕ Fin 9 := .inr 2
    let B := joinPair ((∅ : Set α), (triple : Set (Fin 9)))
    have htriple : B = {a, b, c} := by
      ext z
      cases z with
      | inl x =>
        change x ∈ (∅ : Set α) ↔ _
        simp [a, b, c]
      | inr y =>
        change y ∈ (triple : Set (Fin 9)) ↔ _
        simp [triple, a, b, c]
    have hB : B ∈ combined F := Finset.mem_union_left _
      (prod_mem hemp (Finset.mem_image.mpr ⟨triple, (by decide : triple ∈ lower), rfl⟩))
    have hn : ∃ k : ℕ, (combined F).card = 2 * k + 1 :=
      ⟨F.card + 12, by rw [combined_card]; omega⟩
    have hrare : ∀ z, 2 * occurrence (combined F) z < (combined F).card := by
      intro z
      rw [combined_card]
      cases z with
      | inl x =>
        rw [combined_left]
        have := hr x
        omega
      | inr y =>
        rw [combined_right]
        by_cases hy : y ∈ triple
        · rw [ite_eq_left hy, Nat.mul_one, upper_core_occ y hy]
          omega
        · rw [ite_eq_right hy, Nat.mul_zero, Nat.zero_add]
          have hle : (upper.filter (fun S => y ∈ S)).card ≤ 25 :=
            (Finset.card_filter_le _ _).trans_eq upper_card
          omega
    obtain ⟨z, _, _, hz⟩ := h (α ⊕ Fin 9) (combined F) a b c B htriple
      (by simp [a, b]) (by simp [a, c]) (by simp [b, c]) (combined_closed hF)
      hB hn (combined_loss F) (fun x _ => hrare x)
    exact (hrare z).not_ge hz

end Frankl

#print axioms Frankl.conjecture_iff_oddTwoOutside
