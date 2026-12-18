import Std

namespace OddGreedy
-- A prefix can be padded arbitrarily beyond n. Only the hypotheses for i<n matter.
def hist (q : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | i+1 => Nat.lcm (hist q start i) (q i)

def prod (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | i+1 => prod f i * f i

def overlap (q : Nat → Nat) (start i : Nat) := Nat.gcd (hist q start i) (q i)

structure Prefix (a d q g : Nat → Nat) (n : Nat) : Prop where
  dp : ∀ i, i ≤ n → 0 < d i
  qp : ∀ i, i < n → 0 < q i
  cancel : ∀ i, i < n → g i = Nat.gcd (a i*q i-d i) (d i*q i)
  den : ∀ i, i < n → g i*d (i+1) = d i*q i
  raw : ∀ i, i < n → g i*a (i+1) < 2*a i

variable {a d q g : Nat → Nat} {n : Nat}

theorem accounting (P : Prefix a d q g n) (i : Nat) (hi : i ≤ n) :
    d i ∣ hist q (d 0) i ∧
    prod g i * d i = prod (overlap q (d 0)) i * hist q (d 0) i := by
  induction i with
  | zero => simp [hist,prod]
  | succ i ih =>
    obtain ⟨hd,he⟩ := ih (by omega)
    have hk : Nat.gcd (d i) (q i) ∣ g i := by
      rw [P.cancel i hi]
      have h := Nat.gcd_dvd_right (d i) (q i)
      exact Nat.dvd_gcd (Nat.dvd_sub (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
        (Nat.gcd_dvd_left _ _)) (Nat.dvd_trans h (Nat.dvd_mul_left _ _))
    have hv : d (i+1) ∣ Nat.lcm (d i) (q i) := by
      apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (q i) (P.dp i (by omega)))
      rw [Nat.gcd_mul_lcm, ← P.den i hi]
      exact Nat.mul_dvd_mul hk (Nat.dvd_refl _)
    constructor
    · exact Nat.dvd_trans hv (Nat.lcm_dvd (Nat.dvd_trans hd (Nat.dvd_lcm_left _ _))
        (Nat.dvd_lcm_right _ _))
    · simp only [prod, hist, overlap, Nat.mul_assoc, P.den i hi, Nat.gcd_mul_lcm]
      simpa only [Nat.mul_assoc] using congrArg (fun z => z * q i) he

theorem budget (P : Prefix a d q g n) (hn : 0 < n) :
    prod (overlap q (d 0)) n * a n < 2^n * a 0 := by
  obtain ⟨h,e⟩ := accounting P n (by omega)
  have le : prod (overlap q (d 0)) n ≤ prod g n := by
    apply (Nat.mul_le_mul_right_iff (P.dp n (by omega))).mp
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (by
      have : ∀ i, i ≤ n → 0 < hist q (d 0) i := by
        intro i hi
        induction i with
        | zero => exact P.dp 0 (by omega)
        | succ j ih => exact Nat.lcm_pos (ih (by omega)) (P.qp j hi)
      exact this n (by omega)) h)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (a n) le)
  suffices H : ∀ i, i ≤ n → 0 < prod g i ∧ prod g i * a i ≤ 2^i * a 0 by
    obtain _|i := n
    · omega
    obtain ⟨hp,hh⟩ := H i (by omega)
    rw [prod,Nat.mul_assoc]
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (P.raw i (by omega)) hp)
    rw [Nat.pow_succ]
    calc
      _ = 2 * (prod g i * a i) := by ac_rfl
      _ ≤ 2 * (2^i * a 0) := Nat.mul_le_mul_left 2 hh
      _ = _ := by ac_rfl
  intro i hi
  induction i with
  | zero => simp [prod]
  | succ i ih =>
    obtain ⟨hp,hh⟩ := ih (by omega)
    constructor
    · apply Nat.mul_pos hp
      rw [P.cancel i hi, Nat.gcd_comm]
      exact Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (P.dp i (by omega)) (P.qp i hi))
    · rw [prod,Nat.mul_assoc,Nat.pow_succ]
      apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (P.raw i hi)))
      calc
        _ = 2 * (prod g i * a i) := by ac_rfl
        _ ≤ 2 * (2^i * a 0) := Nat.mul_le_mul_left 2 hh
        _ = _ := by ac_rfl
end OddGreedy

