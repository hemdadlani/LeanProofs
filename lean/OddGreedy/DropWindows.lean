import Std

/- Abstract no-drop argument from DropWindows.md.
   A records phase 3 as two bits. Its first bit also encodes phase 5.
   C records phase 7. The residue calculations are in the paper. -/
namespace DropWindows

def Propagates {α : Type} (x : Nat → α) (s n : Nat) :=
  ∀ j, j ≤ n → x j = x (j+s) → x (j+s) = x (j+s+s)

theorem carry (a b c d : Nat)
    (left : a = 1+c) (right : b = 1+d) (noDrop : a ≤ b) :
    1 ≤ c → 1 ≤ d := by omega

theorem triple (a b c : Bool) : a=b ∨ b=c ∨ a=c := by
  cases a <;> cases b <;> cases c <;> decide

theorem five {α : Type} {a b c d e : α} (p : a=b ∨ b=c ∨ a=c)
    (ab : a=b → b=c) (bc : b=c → c=d) (cd : c=d → d=e)
    (ac : a=c → c=e) : c=e := by
  rcases p with h|h|h
  · exact (bc (ab h)).trans (cd (bc (ab h)))
  · exact (bc h).trans (cd (bc h))
  · exact ac h

theorem bits {x : Nat → Bool} (p : Propagates x 1 6) (q : Propagates x 2 6)
    (j : Nat) (hj : j ≤ 4) : x (j+2) = x (j+4) :=
  five (triple (x j) (x (j+1)) (x (j+2))) (p j (by omega))
    (p (j+1) (by omega)) (p (j+2) (by omega)) (q j (by omega))

theorem samePair {a b c : Bool × Bool} (h : a.1=b.1) (k : b.1=c.1) :
    a=b ∨ b=c ∨ a=c := by
  rcases triple a.2 b.2 c.2 with e|e|e
  · exact Or.inl (Prod.ext h e)
  · exact Or.inr (Or.inl (Prod.ext k e))
  · exact Or.inr (Or.inr (Prod.ext (h.trans k) e))

theorem seven (A : Nat → Bool × Bool) (C : Nat → Bool)
    (a1 : Propagates A 1 6) (a2 : Propagates A 2 6) (a4 : Propagates A 4 6)
    (b1 : Propagates (fun j => (A j).1) 1 6)
    (b2 : Propagates (fun j => (A j).1) 2 6)
    (c1 : Propagates C 1 6) (c2 : Propagates C 2 6) (c4 : Propagates C 4 6)
    (extra : A 7 = A 9 → A 9 = A 11) :
    ∃ s ∈ [2,4], ∀ j, 4 ≤ j → j < 4+s → A j = A (j+s) ∧ C j = C (j+s) := by
  let B := fun j => (A j).1
  have c (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 6) : C j = C (j+2) := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    exact bits c1 c2 k (by omega)
  have b (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 6) : B j = B (j+2) := by
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    exact bits b1 b2 k (by omega)
  by_cases eq : B 2 = B 3
  · refine ⟨2,by decide,?_⟩
    have adj (j : Nat) (lo : 2 ≤ j) (hi : j ≤ 5) : B j = B (j+1) := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases h : j=1
        · subst j; exact eq
        · exact b1 j (by omega) (ih (by omega) (by omega))
    intro j lo hi
    refine ⟨?_,c j (by omega) (by omega)⟩
    obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2,by omega⟩
    exact five (samePair (adj k (by omega) (by omega)) (adj (k+1) (by omega) (by omega)))
      (a1 k (by omega)) (a1 (k+1) (by omega)) (a1 (k+2) (by omega)) (a2 k (by omega))
  · have n12 : B 1 ≠ B 2 := fun h => eq (b1 1 (by decide) h)
    have n01 : B 0 ≠ B 1 := fun h => n12 (b1 0 (by decide) h)
    have parity (j : Nat) (hj : j ≤ 5) : B j = B (j+2) := by
      match j with
      | 0 => exact ((triple (B 0) (B 1) (B 2)).resolve_left n01).resolve_left n12
      | 1 => exact ((triple (B 1) (B 2) (B 3)).resolve_left n12).resolve_left eq
      | k+2 => exact b _ (by omega) (by omega)
    have ext2 : Propagates A 2 7 := by
      intro j hj
      by_cases h : j=7
      · subst j; exact extra
      · exact a2 j (by omega)
    refine ⟨4,by decide,?_⟩
    intro j lo hi
    constructor
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+4 := ⟨j-4,by omega⟩
      exact five (samePair (parity k (by omega)) (parity (k+2) (by omega)))
        (ext2 k (by omega)) (ext2 (k+2) (by omega)) (ext2 (k+4) (by omega)) (a4 k (by omega))
    · by_cases h : j=7
      · subst j
        exact c4 3 (by decide) ((c 3 (by decide) (by decide)).trans (c 5 (by decide) (by decide)))
      · have z := c j (by omega) (by omega)
        exact z.trans (c2 j (by omega) z)

end DropWindows
