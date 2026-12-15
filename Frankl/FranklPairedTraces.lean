import FranklOddReduction
import Mathlib.Data.Set.Card

/-!
The singleton and two-element member theorem used below is proved in §3 of
van der Hout and Roos, *Some results and conjectures related to Frankl's union
closed conjecture*. The finite examples adapt the incidence matrix in §4.
https://doi.org/10.23952/jano.8.2026.1.02
-/

set_option autoImplicit false

namespace Frankl

section

open scoped Classical

variable {α : Type*} {F : Finset (Set α)} {a b c : α}

/-- A trace counts once when S and S ∪ {c} are both members and S avoids a,b,c. -/
noncomputable def pairedTraces (F : Finset (Set α)) (a b c : α) : Finset (Set α) := by
  classical
  exact (avoiding F a b).filter (fun S => c ∉ S ∧ insert c S ∈ F)

/-- With two losses and c rare, if the members disjoint from the triple together
use at most three points, an abundant point occurs in one of those members. -/
def SmallExteriorClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)) (a b c : α) (X : Finset α),
    a ≠ b → a ≠ c → b ≠ c → UnionClosed F → ({a,b,c} : Set α) ∈ F →
    2 * occurrence F c < F.card →
    (avoiding F a b).card - (unionImages F a b {a,b,c}).card = 2 →
    X.card ≤ 3 → (∀ A ∈ F, Disjoint A {a,b,c} → A ⊆ (X : Set α)) →
    ∃ x ∈ X, x ∉ ({a,b,c} : Set α) ∧
      (∃ A ∈ F, Disjoint A {a,b,c} ∧ x ∈ A) ∧ F.card ≤ 2 * occurrence F x

/-- For a triple the loss is exactly the number of paired traces, for any finite family. -/
theorem triple_loss_eq_paired (hac : a ≠ c) (hbc : b ≠ c) :
    (avoiding F a b).card - (unionImages F a b {a,b,c}).card = (pairedTraces F a b c).card := by
  classical
  let N := avoiding F a b
  let D := pairedTraces F a b c
  let f := fun A : Set α => A ∪ {a,b,c}
  have sub : D ⊆ N := Finset.filter_subset _ _
  -- Discard the lower member of every double fibre and retain all other members.
  have hrep : (N \ D).image f = N.image f := by
    apply Finset.Subset.antisymm (Finset.image_subset_image Finset.sdiff_subset)
    intro Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
    by_cases hd : A ∈ D
    · obtain ⟨_, hcA, hU⟩ := Finset.mem_filter.mp hd
      obtain ⟨_, haA, hbA⟩ := Finset.mem_filter.mp hA
      have huN : insert c A ∈ N := Finset.mem_filter.mpr ⟨hU,
        by simp [hac, haA], by simp [hbc, hbA]⟩
      have huD : insert c A ∉ D := fun h => (Finset.mem_filter.mp h).2.1 (Set.mem_insert c A)
      exact Finset.mem_image.mpr ⟨insert c A, Finset.mem_sdiff.mpr ⟨huN, huD⟩, by
        change insert c A ∪ ({a,b,c} : Set α) = A ∪ {a,b,c}
        rw [Set.insert_union]
        exact Set.insert_eq_of_mem (Or.inr (by simp))⟩
    · exact Finset.mem_image.mpr ⟨A, Finset.mem_sdiff.mpr ⟨hA, hd⟩, rfl⟩
  have inj : Set.InjOn f (↑(N \ D)) := by
    intro A hA C hC heq
    obtain ⟨hAN, hAD⟩ := Finset.mem_sdiff.mp hA
    obtain ⟨hCN, hCD⟩ := Finset.mem_sdiff.mp hC
    obtain ⟨hAF, haA, hbA⟩ := Finset.mem_filter.mp hAN
    obtain ⟨hCF, haC, hbC⟩ := Finset.mem_filter.mp hCN
    have outside (x : α) (hx : x ≠ c) : x ∈ A ↔ x ∈ C := by
      by_cases hxa : x = a
      · subst x; simp [haA, haC]
      by_cases hxb : x = b
      · subst x; simp [hbA, hbC]
      simpa [f, hxa, hxb, hx] using Set.ext_iff.mp heq x
    have insertEq : insert c A = insert c C := by
      ext x
      by_cases hc : x = c
      · simp [hc]
      · simpa [hc] using outside x hc
    ext x
    by_cases hc : x = c
    · subst x
      constructor
      · intro hcA
        by_contra hcC
        exact hCD (Finset.mem_filter.mpr ⟨hCN, hcC,
          by rwa [← insertEq, Set.insert_eq_of_mem hcA]⟩)
      · intro hcC
        by_contra hcA
        exact hAD (Finset.mem_filter.mpr ⟨hAN, hcA,
          by rwa [insertEq, Set.insert_eq_of_mem hcC]⟩)
    · exact outside x hc
  have hcard := Finset.card_image_of_injOn inj
  rw [hrep, Finset.card_sdiff_of_subset sub] at hcard
  have hle := Finset.card_le_card sub
  change N.card - (N.image f).card = D.card
  omega

private theorem trace_union {S A : Set α}
    (hF : UnionClosed F) (hS : S ∈ pairedTraces F a b c) (hA : A ∈ avoiding F a b)
    (hcA : c ∉ A) : S ∪ A ∈ pairedTraces F a b c := by
  classical
  obtain ⟨hSN, hcS, hiS⟩ := Finset.mem_filter.mp hS
  obtain ⟨hSF, haS, hbS⟩ := Finset.mem_filter.mp hSN
  obtain ⟨hAF, haA, hbA⟩ := Finset.mem_filter.mp hA
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨hF _ hSF _ hAF, fun h => h.elim haS haA, fun h => h.elim hbS hbA⟩,
    fun h => h.elim hcS hcA, by rw [← Set.insert_union]; exact hF _ hiS _ hAF⟩

/-- The two paired traces form a strict chain. Every member avoiding the triple
is contained in H and is either contained in L or contains all of H ∖ L. -/
theorem paired_trace_chain (hF : UnionClosed F) (hac : a ≠ c) (hbc : b ≠ c)
    (hd : (avoiding F a b).card - (unionImages F a b {a,b,c}).card = 2) :
    ∃ L H : Set α, L ⊂ H ∧ pairedTraces F a b c = {L,H} ∧
      ∀ A ∈ avoiding F a b, c ∉ A → A ⊆ H ∧ (A ⊆ L ∨ H \ L ⊆ A) := by
  classical
  have h2 := (triple_loss_eq_paired hac hbc).symm.trans hd
  obtain ⟨S, T, hne, hpair⟩ := Finset.card_eq_two.mp h2
  have hS : S ∈ pairedTraces F a b c := by simp [hpair]
  have hT : T ∈ pairedTraces F a b c := by simp [hpair]
  have hU := trace_union hF hS (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2.1
  have ordered : ∃ L H : Set α, L ⊂ H ∧ pairedTraces F a b c = {L,H} := by
    simp only [hpair, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with h | h
    · exact ⟨T, S, Set.ssubset_iff_subset_ne.mpr
        ⟨h ▸ (show T ⊆ S ∪ T from Set.subset_union_right), hne.symm⟩,
        hpair.trans (Finset.pair_comm S T)⟩
    · exact ⟨S, T, Set.ssubset_iff_subset_ne.mpr
        ⟨h ▸ (show S ⊆ S ∪ T from Set.subset_union_left), hne⟩, hpair⟩
  obtain ⟨L, H, hLH, htr⟩ := ordered
  refine ⟨L, H, hLH, htr, ?_⟩
  intro A hA hcA
  have hun := trace_union hF (show L ∈ pairedTraces F a b c by simp [htr]) hA hcA
  simp only [htr, Finset.mem_insert, Finset.mem_singleton] at hun
  rcases hun with h | h
  · have hAL : A ⊆ L := h ▸ (show A ⊆ L ∪ A from Set.subset_union_right)
    exact ⟨hAL.trans hLH.le, Or.inl hAL⟩
  · refine ⟨h ▸ (show A ⊆ L ∪ A from Set.subset_union_right), Or.inr ?_⟩
    intro x hx
    have hmem : x ∈ L ∪ A := h.symm ▸ hx.1
    exact hmem.resolve_left hx.2

private theorem trace_members {S : Set α} (h : S ∈ pairedTraces F a b c) :
    S ∈ F ∧ Disjoint S {a,b,c} ∧ insert c S ∈ F := by
  obtain ⟨hN, hc, hi⟩ := Finset.mem_filter.mp h
  obtain ⟨hSF, ha, hb⟩ := Finset.mem_filter.mp hN
  refine ⟨hSF, Set.disjoint_left.mpr ?_, hi⟩
  intro x hx hB
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hB with rfl | rfl | rfl <;> contradiction

theorem abundant_in_pair (hF : UnionClosed F) {p q : α}
    (h : ({p,q} : Set α) ∈ F) :
    ∃ x ∈ ({p,q} : Set α), F.card ≤ 2 * occurrence F x := by
  apply abundant_in_member_of_one_collision F hF (a := p) (b := q) h (by simp) (by simp)
  by_contra! hpos
  obtain ⟨A, hA, x, hx, hxA⟩ := collision_supplies_element F p q ({p,q} : Set α) (by omega)
  obtain ⟨_, hp, hq⟩ := Finset.mem_filter.mp hA
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> contradiction

/-- A paired trace with at most two points contains an abundant point if c is rare. -/
theorem abundant_in_small_trace {S : Set α} (hF : UnionClosed F)
    (hS : S ∈ pairedTraces F a b c) (hr : 2 * occurrence F c < F.card)
    (hfin : S.Finite) (hsize : S.ncard ≤ 2) :
    ∃ x ∈ S, F.card ≤ 2 * occurrence F x := by
  obtain ⟨hSF, _, hi⟩ := trace_members hS
  have hne : S.Nonempty := by
    by_contra hempty
    have he := Set.not_nonempty_iff_eq_empty.mp hempty
    have hs : ({c,c} : Set α) ∈ F := by simpa [he] using hi
    obtain ⟨x, hx, hfreq⟩ := abundant_in_pair hF hs
    have hxc : x = c := by simpa using hx
    exact hr.not_ge (hxc ▸ hfreq)
  have hpos := hne.ncard_pos hfin
  have h12 : S.ncard = 1 ∨ S.ncard = 2 := by omega
  obtain ⟨p, q, hS'⟩ : ∃ p q : α, S = {p,q} := by
    rcases h12 with h1 | h2
    · obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp h1
      exact ⟨p, p, by simpa using hp⟩
    · obtain ⟨p, q, _, hpq⟩ := Set.ncard_eq_two.mp h2
      exact ⟨p, q, hpq⟩
  rw [hS'] at hSF ⊢
  exact abundant_in_pair hF hSF

theorem smallExteriorClaim : SmallExteriorClaim := by
  intro α F a b c X _hab hac hbc hF _hB hr hd h3 hX
  obtain ⟨L, H, hLH, htr, _⟩ := paired_trace_chain hF hac hbc hd
  have hL : L ∈ pairedTraces F a b c := by simp [htr]
  have hH : H ∈ pairedTraces F a b c := by simp [htr]
  obtain ⟨hLF, hdisL, _⟩ := trace_members hL
  obtain ⟨hHF, hdisH, _⟩ := trace_members hH
  have hHX := hX H hHF hdisH
  have hfin := X.finite_toSet.subset hHX
  have hlt := Set.ncard_lt_ncard hLH hfin
  have hbound : H.ncard ≤ X.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hHX X.finite_toSet
  obtain ⟨x, hxL, hx⟩ := abundant_in_small_trace hF hL hr
    (hfin.subset hLH.le) (by omega)
  exact ⟨x, hHX (hLH.le hxL), Set.disjoint_left.mp hdisL hxL, ⟨L, hLF, hdisL, hxL⟩, hx⟩

/-- Apply the bound to the unique member E that contains a,b and misses c. -/
theorem abundant_in_small_exception {E : Set α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hF : UnionClosed F)
    (hB : ({a,b,c} : Set α) ∈ F)
    (hr : 2 * occurrence F c < F.card)
    (hd : (avoiding F a b).card - (unionImages F a b {a,b,c}).card = 2)
    (hE : E ∈ F) (haE : a ∈ E) (hbE : b ∈ E) (hcE : c ∉ E)
    (hunique : ∀ A ∈ F, a ∈ A → b ∈ A → c ∉ A → A = E)
    (hfin : (E \ {a,b,c}).Finite) (hsize : (E \ {a,b,c}).ncard ≤ 3) :
    ∃ x ∈ E \ ({a,b,c} : Set α), F.card ≤ 2 * occurrence F x := by
  have cover (A : Set α) (hA : A ∈ F) (hdis : Disjoint A {a,b,c}) :
      A ⊆ (hfin.toFinset : Set α) := by
    have hcA : c ∉ A := fun h => Set.disjoint_left.mp hdis h (by simp)
    have hu := hunique (E ∪ A) (hF _ hE _ hA) (Or.inl haE) (Or.inl hbE)
      (fun h => h.elim hcE hcA)
    have hAE : A ⊆ E := hu ▸ (show A ⊆ E ∪ A from Set.subset_union_right)
    intro x hx
    exact hfin.mem_toFinset.mpr ⟨hAE hx, Set.disjoint_left.mp hdis hx⟩
  obtain ⟨x, hx, _, _, hfreq⟩ := smallExteriorClaim α F a b c hfin.toFinset
    hab hac hbc hF hB hr hd (by simpa only [← Set.ncard_eq_toFinset_card _ hfin] using hsize) cover
  exact ⟨x, hfin.mem_toFinset.mp hx, hfreq⟩

end

/-- Compute the same paired traces when the members are presented as finite sets. -/
theorem pairedTraces_setsOf {α : Type*} [DecidableEq α] (G : Finset (Finset α)) (a b c : α) :
    pairedTraces (setsOf G) a b c =
      setsOf (G.filter (fun T => a ∉ T ∧ b ∉ T ∧ c ∉ T ∧ insert c T ∈ G)) := by
  classical
  have hcoe (T : Finset α) : (T : Set α) ∈ setsOf G ↔ T ∈ G := by
    constructor
    · intro h
      obtain ⟨U, hU, he⟩ := Finset.mem_image.mp h
      exact Finset.coe_injective he ▸ hU
    · exact fun h => Finset.mem_image.mpr ⟨T, h, rfl⟩
  ext S
  simp only [pairedTraces, avoiding, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hS, ha, hb⟩, hc, hi⟩
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    have hiT := (hcoe (insert c T)).mp (by simpa only [Finset.coe_insert] using hi)
    exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, ha, hb, hc, hiT⟩, rfl⟩
  · intro hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hT, ha, hb, hc, hi⟩ := Finset.mem_filter.mp hT
    exact ⟨⟨(hcoe T).mpr hT, ha, hb⟩, hc, by
      simpa only [Finset.coe_insert] using (hcoe (insert c T)).mpr hi⟩

namespace TraceExamples

/-- Adjoin two of 3,4,5 to P and allow three extensions inside the triple.
Adjoining all three gives all eight extensions. -/
def family (P : Finset (Fin 9)) : Finset (Finset (Fin 9)) :=
  let B : Finset (Fin 9) := {0,1,2}
  let block (S : Finset (Fin 9)) (i : Fin 9) := ({S, insert i S, S ∪ B} : Finset _)
  P.powerset ∪ P.powerset.image (fun S => S ∪ B) ∪
    block (P ∪ {3,4}) 2 ∪ block (P ∪ {3,5}) 0 ∪ block (P ∪ {4,5}) 1 ∪
    B.powerset.image (fun T => P ∪ {3,4,5} ∪ T)

set_option maxRecDepth 8192 in
/-- An instance where the three-point hypothesis holds. Points 6,7,8 are unused. -/
theorem three_point_example :
    let G := family ∅
    let N := G.filter (fun A => 0 ∉ A ∧ 1 ∉ A)
    (∀ A ∈ G, ∀ C ∈ G, A ∪ C ∈ G) ∧ ({0,1,2} : Finset (Fin 9)) ∈ G ∧
    G.card = 19 ∧ N.card = 7 ∧ (N.image (fun A => A ∪ {0,1,2})).card = 5 ∧
    (∀ i : Fin 9, (G.filter (fun A => i ∈ A)).card =
      if i.val < 3 then 9 else if i.val < 6 then 14 else 0) ∧
    (G.filter (fun A => 0 ∉ A ∧ 1 ∉ A ∧ 2 ∉ A ∧ insert 2 A ∈ G)) = {{3,4}, {3,4,5}} ∧
    (∀ A ∈ G, Disjoint A {0,1,2} → A ⊆ {3,4,5}) := by decide

def padded := family {6,7,8}
def lower : Finset (Fin 9) := {3,4,6,7,8}
def upper : Finset (Fin 9) := insert 5 lower

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem padded_closed : ∀ A ∈ padded, ∀ C ∈ padded, A ∪ C ∈ padded := by decide

open scoped Classical in
/-- The single point in the difference can be rare. All nine counts and both
image-map cardinalities are verified for this explicit union-closed family. -/
theorem gap_example :
    let F := setsOf padded
    let B : Set (Fin 9) := {0,1,2}
    let L : Set (Fin 9) := lower
    let H : Set (Fin 9) := upper
    UnionClosed F ∧ B ∈ F ∧ F.card = 33 ∧
    (∀ i : Fin 9, occurrence F i = if i.val < 3 then 16 else if i.val < 6 then 14 else 25) ∧
    (avoiding F 0 1).card = 14 ∧ (unionImages F 0 1 B).card = 12 ∧
    pairedTraces F 0 1 2 = {L,H} ∧ L ⊂ H ∧ H \ L = {5} ∧
    (∀ x ∈ B, 2 * occurrence F x < F.card) ∧ 2 * occurrence F 5 < F.card := by
  let B : Finset (Fin 9) := {0,1,2}
  have hB : (B : Set (Fin 9)) = {0,1,2} := by simp [B]
  have hn : padded.card = 33 := by decide
  have hcnt : ∀ i : Fin 9, (padded.filter (fun A => i ∈ A)).card =
      if i.val < 3 then 16 else if i.val < 6 then 14 else 25 := by decide
  refine ⟨setsOf_unionClosed padded padded_closed, ?_, (setsOf_card _).trans hn,
    fun i => (setsOf_occurrence _ _).trans (hcnt i), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hB]
    exact Finset.mem_image.mpr ⟨B, by decide, rfl⟩
  · rw [setsOf_avoiding_card]; decide
  · rw [← hB, setsOf_unionImages_card]; decide
  · rw [pairedTraces_setsOf]
    have hp : padded.filter (fun A => 0 ∉ A ∧ 1 ∉ A ∧ 2 ∉ A ∧ insert 2 A ∈ padded) =
        {lower,upper} := by decide
    simp [hp, setsOf]
  · exact_mod_cast (show lower ⊂ upper by decide)
  · exact_mod_cast (show upper \ lower = {5} by decide)
  · intro x hx
    rw [setsOf_card, hn, setsOf_occurrence, hcnt]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  · rw [setsOf_card, hn, setsOf_occurrence, hcnt]; decide

end TraceExamples
end Frankl

#print axioms Frankl.triple_loss_eq_paired
#print axioms Frankl.paired_trace_chain
#print axioms Frankl.abundant_in_small_trace
#print axioms Frankl.smallExteriorClaim
#print axioms Frankl.abundant_in_small_exception
#print axioms Frankl.TraceExamples.three_point_example
#print axioms Frankl.TraceExamples.gap_example
