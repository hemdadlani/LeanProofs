import Std

namespace ChainClosure

variable {α : Type}

-- Inclusion on remainders, without any finiteness assumption on points.
def below (p q : α → Prop) := ∀ a, p a → q a

private theorem trans {p q r : α → Prop} (h : below p q) (k : below q r) :
    below p r := fun a ha => k a (h a ha)

private theorem minimal (xs : List (α → Prop)) (y : α → Prop)
    (hne : ∃ t ∈ xs, below t y) :
    ∃ q ∈ xs, below q y ∧ ∀ t ∈ xs, below t q → below q t := by
  induction xs with
  | nil => simp at hne
  | cons p ps ih =>
    by_cases hex : ∃ t ∈ ps, below t y
    · obtain ⟨q, hq, hy, hm⟩ := ih hex
      by_cases h : below p q
      · refine ⟨p, by simp, trans h hy, ?_⟩
        intro t ht htp
        rcases List.mem_cons.mp ht with rfl | ht
        · exact htp
        · exact trans h (hm t ht (trans htp h))
      · refine ⟨q, by simp [hq], hy, ?_⟩
        intro t ht htq
        rcases List.mem_cons.mp ht with rfl | ht
        · exact False.elim (h htq)
        · exact hm t ht htq
    · obtain ⟨t, ht, hty⟩ := hne
      rcases List.mem_cons.mp ht with rfl | ht
      · refine ⟨t, by simp, hty, ?_⟩
        intro q hq hqt
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hqt
        · exact False.elim (hex ⟨q, hq, trans hqt hty⟩)
      · exact False.elim (hex ⟨t, ht, hty⟩)

-- xs lists all high members of D outside K = D ∩ C.
theorem excluded (B C D V high : (α → Prop) → Prop)
    (xs : List (α → Prop)) (x : α)
    (listed : ∀ t, t ∈ xs ↔ D t ∧ ¬ C t ∧ high t)
    (cover : ∀ t, B t → D t ∨ C t)
    (meet : ∀ t, B t → C t → V t)
    (present : ∀ t, B t → t x)
    (witness : ∀ t, D t → t x → high t)
    (side : ∀ q ∈ xs, (∀ t ∈ xs, below t q → below q t) → V q)
    (join : ∀ q y, V q → D y → V (fun a => q a ∨ y a))
    (supply : ∃ y, B y ∧ ¬ V y) : False := by
  obtain ⟨y, byy, nvy⟩ := supply
  have nc : ¬ C y := fun hy => nvy (meet y byy hy)
  have dy := (cover y byy).resolve_right nc
  have hy := (listed y).mpr ⟨dy, nc, witness y dy (present y byy)⟩
  obtain ⟨q,hq,hqy,hm⟩ := minimal xs y ⟨y,hy,fun _ h => h⟩
  have hv := join q y (side q hq hm) dy
  have he : (fun a => q a ∨ y a) = y := by
    funext a
    exact propext ⟨fun h => h.elim (hqy a) id, Or.inr⟩
  exact nvy (he ▸ hv)

end ChainClosure
