import FranklFurther

set_option autoImplicit false

namespace Frankl

-- The proposed extension of the even-size result. This proposition is FALSE.
def OddTwoCollisionClaim : Prop :=
  ∀ (α : Type*) (F : Finset (Set α)), UnionClosed F →
    (∃ k : ℕ, F.card = k + k + 1) →
    ∀ (a b : α) (B : Set α), B ∈ F → a ∈ B → b ∈ B →
      (avoiding F a b).card - (unionImages F a b B).card ≤ 2 →
      ∃ c ∈ B, F.card ≤ 2 * occurrence F c

-- The witness for the local claim, on the ground set {0, …, 8}.
def oddObstruction : Finset (Finset (Fin 9)) :=
  {∅,
   {0, 1, 2},
   {3, 5, 6, 7},
   {0, 1, 2, 3, 5, 6, 7},
   {4, 5, 6, 7},
   {0, 1, 2, 4, 5, 6, 7},
   {3, 4, 5, 6, 7},
   {1, 3, 4, 5, 6, 7},
   {0, 1, 2, 3, 4, 5, 6, 7},
   {3, 4, 5, 7, 8},
   {2, 3, 4, 5, 7, 8},
   {0, 1, 2, 3, 4, 5, 7, 8},
   {3, 4, 6, 7, 8},
   {0, 1, 2, 3, 4, 6, 7, 8},
   {3, 5, 6, 7, 8},
   {0, 3, 5, 6, 7, 8},
   {0, 1, 2, 3, 5, 6, 7, 8},
   {4, 5, 6, 7, 8},
   {0, 1, 2, 4, 5, 6, 7, 8},
   {3, 4, 5, 6, 7, 8},
   {0, 3, 4, 5, 6, 7, 8},
   {1, 3, 4, 5, 6, 7, 8},
   {0, 1, 3, 4, 5, 6, 7, 8},
   {2, 3, 4, 5, 6, 7, 8},
   {0, 2, 3, 4, 5, 6, 7, 8},
   {1, 2, 3, 4, 5, 6, 7, 8},
   {0, 1, 2, 3, 4, 5, 6, 7, 8}}

theorem oddObstruction_card : oddObstruction.card = 27 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem oddObstruction_union_closed :
    ∀ A ∈ oddObstruction, ∀ B ∈ oddObstruction, A ∪ B ∈ oddObstruction := by decide

theorem oddObstruction_counts : ∀ i : Fin 9,
    (oddObstruction.filter (fun A => i ∈ A)).card =
      (match i.val with
       | 0 | 1 | 2 => 13
       | 3 => 21
       | 4 => 20
       | 5 => 23
       | 6 => 22
       | 7 => 25
       | _ => 18) := by decide

theorem oddObstruction_member :
    ({0, 1, 2} : Finset (Fin 9)) ∈ oddObstruction := by decide

theorem oddObstruction_rare_member :
    ∀ i ∈ ({0, 1, 2} : Finset (Fin 9)),
      2 * (oddObstruction.filter (fun A => i ∈ A)).card < oddObstruction.card := by
  decide

theorem oddObstruction_two_collisions :
    (oddObstruction.filter (fun A => (0 : Fin 9) ∉ A ∧ 1 ∉ A)).card = 11 ∧
    ((oddObstruction.filter (fun A => (0 : Fin 9) ∉ A ∧ 1 ∉ A)).image
      (fun A => A ∪ {0, 1, 2})).card = 9 := by decide

-- The one exceptional both-containing member explains the failed saturation step.
theorem oddObstruction_exception :
    (oddObstruction.filter (fun A => (0 : Fin 9) ∈ A ∧ 1 ∈ A)) \
      ((oddObstruction.filter (fun A => (0 : Fin 9) ∉ A ∧ 1 ∉ A)).image
        (fun A => A ∪ {0, 1, 2})) = {{0, 1, 3, 4, 5, 6, 7, 8}} := by decide

theorem not_oddTwoCollisionClaim : ¬ OddTwoCollisionClaim.{0} := by
  classical
  intro h
  have hF := setsOf_unionClosed oddObstruction oddObstruction_union_closed
  have hodd : ∃ k : ℕ, (setsOf oddObstruction).card = k + k + 1 :=
    ⟨13, by rw [setsOf_card, oddObstruction_card]⟩
  have hB : (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9)) ∈ setsOf oddObstruction :=
    Finset.mem_image.mpr ⟨_, oddObstruction_member, rfl⟩
  have hd : (avoiding (setsOf oddObstruction) 0 1).card -
      (unionImages (setsOf oddObstruction) 0 1
        (({0, 1, 2} : Finset (Fin 9)) : Set (Fin 9))).card ≤ 2 := by
    rw [setsOf_avoiding_card, setsOf_unionImages_card,
      oddObstruction_two_collisions.1, oddObstruction_two_collisions.2]
  obtain ⟨c, hcB, hc⟩ := h (Fin 9) (setsOf oddObstruction) hF hodd 0 1 _ hB
    (by simp) (by simp) hd
  have hr := oddObstruction_rare_member c hcB
  rw [setsOf_card, setsOf_occurrence] at hc
  omega

-- Explicitly verify the original hypotheses and conclusion to prevent confusion.
theorem oddObstruction_satisfies_original :
    UnionClosed (setsOf oddObstruction) ∧
    (∃ A ∈ setsOf oddObstruction, Set.Nonempty A) ∧
    (∃ c : Fin 9, (∃ A ∈ setsOf oddObstruction, c ∈ A) ∧
      (setsOf oddObstruction).card ≤ 2 * occurrence (setsOf oddObstruction) c) := by
  classical
  have htop : (Finset.univ : Finset (Fin 9)) ∈ oddObstruction := by decide
  have hmem : ((Finset.univ : Finset (Fin 9)) : Set (Fin 9)) ∈ setsOf oddObstruction :=
    Finset.mem_image.mpr ⟨_, htop, rfl⟩
  refine ⟨setsOf_unionClosed oddObstruction oddObstruction_union_closed,
    ⟨_, hmem, 0, by simp⟩, 7, ⟨_, hmem, by simp⟩, ?_⟩
  rw [setsOf_card, setsOf_occurrence, oddObstruction_card, oddObstruction_counts]
  decide

end Frankl

#print axioms Frankl.not_oddTwoCollisionClaim
#print axioms Frankl.oddObstruction_counts
#print axioms Frankl.oddObstruction_exception
#print axioms Frankl.oddObstruction_satisfies_original
