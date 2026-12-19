import Std

/- Abstract bridge in §21.1. Indices run from 0 to n inclusive.
   bad i refers to the edge i -> i+1. Held i s means some stored box
   contains the actual numerator and denominator at index i with bound s.
   Connecting this relation to the finite program requires the arithmetic
   argument in the report. No axiom or result of native evaluation is used. -/
namespace Stability

def high (a : Nat → Nat) : Nat → Nat
  | 0 => if a 0 < 16 then 0 else 1
  | i+1 => high a i + if a (i+1) < 16 then 0 else 1

def exceptions (bad : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => exceptions bad i + if bad i then 1 else 0

def advance (a : Nat → Nat) (bad : Nat → Bool) (i s : Nat) :=
  let t := s + if bad i then 1 else 0
  if a (i+1) < 16 then t + 6 else t - 18

structure Cover (a : Nat → Nat) (bad : Nat → Bool) (n : Nat)
    (Held : Nat → Nat → Prop) : Prop where
  start : ∀ i, i ≤ n → a i < 16 → ∃ s, Held i s ∧ 7 ≤ s
  step : ∀ i s, i < n → Held i s → 0 < advance a bad i s →
    ∃ t, Held (i+1) t ∧ advance a bad i s ≤ t

variable {a : Nat → Nat} {bad : Nat → Bool} {n : Nat} {Held : Nat → Nat → Prop}

-- No positivity assumption on the earlier partial sums is needed.
theorem invariant (C : Cover a bad n Held) (i : Nat) (hi : i ≤ n) :
    6*(i+1) + exceptions bad i + 1 ≤ 24*high a i ∨
    ∃ s, Held i s ∧ 6*(i+1) + exceptions bad i + 1 ≤ 24*high a i + s := by
  induction i with
  | zero =>
    by_cases h : a 0 < 16
    · obtain ⟨s,H,hs⟩ := C.start 0 hi h
      exact Or.inr ⟨s,H,by simp [exceptions,high,h]; omega⟩
    · left
      simp [exceptions,high,h]
  | succ i ih =>
    simp only [exceptions, high]
    rcases ih (by omega) with hz | ⟨s,H,hs⟩
    · by_cases h : a (i+1) < 16
      · obtain ⟨t,T,ht⟩ := C.start _ hi h
        right
        exact ⟨t,T,by split <;> omega⟩
      · left
        split <;> omega
    · by_cases h : 0 < advance a bad i s
      · obtain ⟨t,T,ht⟩ := C.step i s hi H h
        right
        refine ⟨t,T,?_⟩
        simp only [advance] at ht
        by_cases h' : a (i+1) < 16 <;> simp only [h',↓reduceIte] at ht ⊢ <;> omega
      · left
        simp only [advance] at h
        by_cases h' : a (i+1) < 16 <;> simp only [h',↓reduceIte] at h ⊢ <;> omega

theorem bound (C : Cover a bad n Held) (i cap : Nat) (hi : i ≤ n)
    (limit : ∀ s, Held i s → s ≤ cap+1) :
    6*(i+1) + exceptions bad i ≤ 24*high a i + cap := by
  rcases invariant C i hi with hz | ⟨s,H,hs⟩
  · omega
  · have := limit s H
    omega

-- A consequence for every finite prefix under the computed score cap.
theorem stability (C : Cover a bad n Held) (limit : ∀ s, Held n s → s ≤ 135) :
    6*(n+1) + exceptions bad n ≤ 24*high a n + 134 :=
  bound C n 134 (by omega) limit

end Stability
