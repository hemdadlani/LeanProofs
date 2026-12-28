import Std

namespace Dominance

-- The estimates of WeightedProof.lifts, before specializing γ.
theorem supply (a b l δ r g d D θ μ low : Nat)
    (high : d+2 ≤ b) (overlap : b+1 ≤ l) (gap : a+b+δ+2 ≤ r)
    (deficit : D+b+2*a = 2*g+2*r+2*l+d+30)
    (counts : 2*θ+2*D+4 ≤ a ∧ 2*(r-a)+l+40+2*D ≤ μ)
    (fibres : μ ≤ (2^d-1)*θ)
    (trim : low+l = a+b+δ+2) :
    4*g+135+11*d ≤ μ ∧ 4*g+92+9*d+2*θ ≤ r ∧ 1 ≤ θ ∧ 4*g < low := by
  have ht : 1 ≤ θ := by
    by_cases h : θ = 0
    · rw [h, Nat.mul_zero] at fibres
      omega
    · omega
  omega

-- q private witnesses, u hits in a least-hit low trim member.
theorem cover (q u g low B μ : Nat)
    (budget : 4*B + 3*u*low ≤ 4*q*g)
    (supply : 4*g < μ) (hits : μ ≤ B) (trim : 4*g ≤ low) :
    4+3*u < q := by
  by_cases h : q ≤ 4 + 3*u
  · have hq := Nat.mul_le_mul_right g h
    have hu := Nat.mul_le_mul_left (3*u) trim
    rw [Nat.add_mul, Nat.mul_assoc] at hq
    rw [Nat.mul_assoc, Nat.mul_left_comm u 4 g, ← Nat.mul_assoc 3 4] at hu
    rw [Nat.mul_assoc 4 q] at budget
    omega
  · omega

-- B is total incidence, h is the maximum hᵢ, d counts extra high D members.
-- The small-cover alternatives distinguish the two kinds of C rows.
theorem bound (q u g d B h μ r : Nat)
    (size : 4+3*u < q)
    (lifts : 4*g+135+11*d ≤ μ)
    (overlap : 4*g+94+9*d ≤ r)
    (patterns : 2^(q-u) ≤ d+2)
    (incidence : μ+(q-2)*2^(q-1)+1 ≤ B)
    (upper : B ≤ q*h) (single : 2^(q-1) ≤ h ∧ h+3 ≤ g)
    (small : q ≤ 6 →
      B ≤ (q-1)*(g-3) ∨
      4*h + 5*2^(q-1)+1 ≤ 4*(g-4-2^(q-1))) :
    30 ≤ d ∧ 512 ≤ g ∧ 3240 ≤ r := by
  by_cases hs : q ≤ 6
  · specialize small hs
    have hu : u = 0 := by omega
    have hc : q=5 ∨ q=6 := by omega
    rcases hc with rfl | rfl <;> rw [hu] at patterns <;>
      simp at patterns incidence upper small <;> omega
  have hd := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 7 ≤ q-u by omega)
  have hd' : 126 ≤ d := by omega
  by_cases hb : 10 ≤ q
  · have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 9 ≤ q-1 by omega)
    omega
  have hc : q=7 ∨ q=8 ∨ q=9 := by omega
  rcases hc with rfl | rfl | rfl <;> simp at incidence upper <;> omega

end Dominance
