import Std

/- Finite certificates for the two-family test. The valuation reductions
   and the passage from the recurrence to these tests are in PrimeGap.md. -/
namespace PrimeGap

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def w (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

-- The leading denominator after j successive quadratics.
def leading (a : Nat → Nat) : Nat → Nat
  | 0 => 1
  | j+1 => (leading a j)^2 * a j

-- Compare a shifted output with the square of the shifted input.
theorem one_step {a d q b c : Nat} (pos : 0 < a)
    (raw : a*q = d+b) (small : c < b*q) : a*(d*q+c) < (d+b)^2 := by
  calc
    _ < a*(d*q+b*q) := Nat.mul_lt_mul_of_pos_left (by omega) pos
    _ = (d+b)^2 := by rw [← Nat.add_mul, Nat.mul_left_comm, raw, Nat.pow_two]

-- B may be any divisor of L. For a genuine run use the product outside
-- S and A = q 0. The hypotheses include no assumption on the ratio.
theorem genuine_gap {a d q : Nat → Nat} {L B : Nat}
    (sizes : ∀ i, 8 ≤ a i ∧ a i ≤ 16) (period : a 8 = a 0)
    (start : 205 ≤ d 0)
    (raw : ∀ i, i < 8 → a i*q i = d i+a (i+1))
    (step : ∀ i, i < 8 → d (i+1) = d i*q i)
    (eqL : q 0 ^ 2 * L = d 8 + a 0*q 0) (part : B ∣ L) :
    leading a 8 * B < (a 0)^256 * (q 0)^254 := by
  have three (j : Nat) (hj : j < 8) (hd : 205 ≤ d j) : 3 ≤ q j := by
    have le := Nat.mul_le_mul_right (q j) (sizes j).2
    rw [raw j hj] at le
    omega
  have large (j : Nat) (hj : j ≤ 8) : 205 ≤ d j ∧ (0 < j → d 1 ≤ d j) := by
    induction j with
    | zero => exact ⟨start, by omega⟩
    | succ j ih =>
      obtain ⟨hd, h⟩ := ih (by omega)
      have inc : d j ≤ d (j+1) := by
        rw [step j hj]
        have le := Nat.mul_le_mul_left (d j) (three j hj hd)
        omega
      cases j <;> simp_all only [Nat.zero_lt_succ, true_implies] <;> omega
  have late : q 0 < q 7 := by
    have le := Nat.mul_le_mul_right (q 7) (sizes 7).2
    rw [raw 7 (by decide)] at le
    have h := (large 7 (by decide)).2 (by decide)
    rw [step 0 (by decide)] at h
    have h' := Nat.mul_le_mul_right (q 0) start
    have hq := three 0 (by decide) start
    omega
  have pos (j : Nat) : 0 < leading a j := by
    induction j with
    | zero => exact Nat.zero_lt_one
    | succ j ih =>
      exact Nat.mul_pos (Nat.pow_pos ih) (Nat.lt_of_lt_of_le (by decide) (sizes j).1)
  let shift := fun j => if j = 8 then a 0*q 0 else a (j+1)
  have bound (j : Nat) (hj : j ≤ 8) :
      leading a j * (d j + shift j) ≤ (d 0 + a 1)^(2^j) ∧
      (0 < j → leading a j * (d j + shift j) < (d 0 + a 1)^(2^j)) := by
    induction j with
    | zero => simp [shift, leading]
    | succ j ih =>
      have small : shift (j+1) < a (j+1)*q j := by
        simp only [shift]
        split
        · next he =>
          have : j = 7 := by omega
          subst j
          rw [show 7+1=8 by decide, period]
          exact Nat.mul_lt_mul_of_pos_left late (Nat.lt_of_lt_of_le (by decide) (sizes 0).1)
        · have h := Nat.mul_le_mul_left (a (j+1)) (three j hj (large j (by omega)).1)
          have lo := (sizes (j+1)).1
          have hi := (sizes (j+1+1)).2
          omega
      have lt : leading a (j+1) * (d (j+1)+shift (j+1)) < (d 0+a 1)^(2^(j+1)) := by
        rw [leading, step j hj, Nat.mul_assoc, Nat.pow_succ 2 j, Nat.pow_mul]
        have sq := one_step (Nat.lt_of_lt_of_le (by decide) (sizes j).1) (raw j hj) small
        apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left sq (Nat.pow_pos (pos j)))
        rw [← Nat.mul_pow, ← show shift j = a (j+1) from ite_eq_right (by omega)]
        exact Nat.pow_le_pow_left (ih (by omega)).1 _
      exact ⟨Nat.le_of_lt lt, fun _ => lt⟩
  have h := (bound 8 (by decide)).2 (by decide)
  change leading a 8 * (d 8 + a 0*q 0) < (d 0+a 1)^256 at h
  have lp : 0 < L := by
    have hd := (large 8 (by decide)).1
    cases L with
    | zero => simp only [Nat.mul_zero] at eqL; omega
    | succ => omega
  rw [← eqL, Nat.mul_comm (q 0 ^ 2), ← Nat.mul_assoc, ← raw 0 (by decide), Nat.mul_pow,
      show q 0 ^ 256 = q 0 ^ 254 * q 0 ^ 2 from Nat.pow_add _ 254 2, ← Nat.mul_assoc] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_dvd lp part))
    (Nat.lt_of_mul_lt_mul_right h)

-- A homogeneous lift, with no cancellations. A strict excess of each
-- denominator valuation forces all three local trajectories negative.
def lift205 : Nat × Nat :=
  (List.range 8).foldl (fun (n,m) i =>
    (n*(n+w (i+1)*m),w i*m*m)) (205,1)

theorem example205 : 286 ∣ lift205.2 / Nat.gcd lift205.1 lift205.2 := by
  decide +kernel

-- At a positive odd-prime valuation the normalized coordinate modulo p
-- changes only at the two visits to a next letter equal to p.
def hit (p a y : Nat) := (y+a*y*y)%p
def lap (p y : Nat) := hit p 8 (hit p 16 y)

theorem at13 : ∀ y : Fin 13,
    lap 13 (lap 13 (lap 13 (lap 13 (lap 13 y)))) = 0 := by decide +kernel

theorem at11 : (∀ y : Fin 11, lap 11 (lap 11 y) ∈ [0,7,8]) ∧
    (∀ y ∈ [7,8], lap 11 y = y ∧ hit 11 16 y ≠ 0 ∧
      (2*16*y+1)%11 ≠ 0 ∧ (2*8*hit 11 16 y+1)%11 ≠ 0) := by
  decide +kernel

-- At odd letters 0..4 are exact binary valuations, 5 means >= 5,
-- 6 means negative and 7 means odd with residue 3 modulo 8.
-- The output from an unspecified odd input is deliberately overestimated.
def pair (l u : Nat) : List Nat :=
  if u == 0 then [0,1,2,3,4,5,6]
  else if u == 7 then (if l == 4 then [6] else [1,2,3,4,5])
  else if u > l then [u]
  else if u == l then (if l == 4 then [5] else [4,5])
  else if 2*u < l then [6]
  else if 2*u == l then [7]
  else [2*u-l]

def binary (u : Nat) := ([4,3,3,4] : List Nat).foldl
  (fun states l => (states.flatMap (pair l)).eraseDups) [u]

theorem binary_exit :
    (∀ u ∈ [1,2,3,4,5,6,7], (binary u).all (fun x => x == 5 || x == 6) = true) ∧
    (∀ l ∈ [3,4], ∀ u ∈ [1,2,3,4,5,6,7], 0 ∉ pair l u) ∧
    pair 4 7 = [6] := by decide +kernel

-- If a large valuation occurs at the second visit, the first one
-- can be no larger than the losses between the visits.
theorem two_visits {m₁ m₂ t₁ t₂ loss : Nat}
    (balance : m₁ + t₁ ≤ m₂ + loss) (budget : loss ≤ 2)
    (regular : m₂ = 0 ∨ t₂ = 0) : t₁ ≤ 2 ∨ t₂ ≤ 2 := by omega

-- A window starting at s needs either a settled failure or units
-- through s+18. The three settling times are 14, 23, 47 in some order.
def clear (s f d : Nat) : Prop := f + d ≤ s ∨ s + 18 < f
def usable (n a f b g c s : Nat) : Prop :=
  n+a ≤ s ∧ s+7 < n+128 ∧ clear s f b ∧ clear s g c

theorem windows (n a f b g c : Nat) (total : a+b+c = 84) :
    usable n a f b g c (n+a) ∨ usable n a f b g c (f+b) ∨
    usable n a f b g c (g+c) := by
  unfold usable clear
  omega

-- A bit set in mask means positive at this prime, an unset bit negative.
-- Each letter is a prime power, so the masking can be done on letters.
def positive (mask a : Nat) : Bool :=
  mask.testBit (if a == 11 then 1 else if a == 13 then 2 else 0)

def cost (mask i : Nat) : Nat :=
  let b := w (i+1)
  let base := if positive mask b then b^255 else 1
  base * (List.range 8).foldl (fun d j =>
    let a := w (i+j)
    if positive mask a then d else d*a^(2^(7-j))) 1

def kNum := 2^218
def kDen := 11^68 * 13^17
def witness (mask : Nat) := (#[5,6,5,0,3,6,3,3] : Array Nat)[mask]!

theorem mixed_bound : 13^2 * kDen < 2^192 * kNum := by decide +kernel

theorem all_failed : ∀ m : Fin 8, let i := witness m
    (w i)^256 * kDen ≤ kNum * cost m i := by decide +kernel

theorem sharp :
    (∀ i : Fin 8, kNum * cost 0 i ≤ (w i)^256 * kDen) ∧
    kNum * cost 0 5 = (w 5)^256 * kDen ∧
    2^81 * kNum > kDen ∧ 16 * 2^80 * kNum < 15 * kDen := by decide +kernel

end PrimeGap
