import Std

namespace LongReturns

-- The two valuation inputs are proved for odd denominator segments
-- in LongReturns.md. All lag indices used here are at most T.
def Comparison (T : Nat) (m : Nat → Nat) : Prop :=
  ∀ a b, 0 < a → a < b → b ≤ T →
    min (m b + 10 * (b-a)) (m a) ≤ m (b-a) + 10 * (b-a)

def Multiples (T : Nat) (m : Nat → Nat) : Prop :=
  ∀ a b, 0 < a → a ∣ b → b ≤ T → 0 < b →
    10 * b < m a + 10 * a → m b + 10 * b = m a + 10 * a

variable {T : Nat} {m : Nat → Nat}

private theorem descend (hc : Comparison T m) (hm : Multiples T m) (n : Nat)
    (a b : Nat) (ha : 0 < a) (hb : 0 < b) (ta : a ≤ T) (tb : b ≤ T)
    (hn : a + b ≤ n) (pa : 10*b < m a + 10*Nat.gcd a b)
    (pb : 10*a < m b + 10*Nat.gcd a b) :
    10*(a+b) < m (Nat.gcd a b) + 20*Nat.gcd a b := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    by_cases h : a < b
    · have e := hc a b ha h tb
      have r := ih a (b-a) ha (by omega) ta (by omega) (by omega)
      rw [Nat.gcd_sub_self_right (Nat.le_of_lt h)] at r
      have ans := r (by omega) (by omega)
      have g := Nat.gcd_le_right a (show 0 < b-a by omega)
      rw [Nat.gcd_sub_self_right (Nat.le_of_lt h)] at g
      have step := hm (Nat.gcd a b) a (Nat.gcd_pos_of_pos_left b ha)
        (Nat.gcd_dvd_left a b) ta ha (by omega)
      omega
    · by_cases k : b < a
      · have e := hc b a hb k ta
        have r := ih (a-b) b (by omega) hb (by omega) tb (by omega)
        rw [Nat.gcd_sub_self_left (Nat.le_of_lt k)] at r
        have ans := r (by omega) (by omega)
        have g := Nat.gcd_le_left b (show 0 < a-b by omega)
        rw [Nat.gcd_sub_self_left (Nat.le_of_lt k)] at g
        have step := hm (Nat.gcd a b) b (Nat.gcd_pos_of_pos_left b ha)
          (Nat.gcd_dvd_right a b) tb hb (by omega)
        omega
      · have e : a = b := by omega
        subst b
        simp [Nat.gcd_self] at pa ⊢
        omega

theorem synchronize (hc : Comparison T m) (hm : Multiples T m)
    (s t : Nat) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
    let g := Nat.gcd s t
    (10*t < m s + 10*g ∧ 10*s < m t + 10*g) ↔
    (10*(s+t) < m g + 20*g ∧ m s + 10*s = m g + 10*g ∧
      m t + 10*t = m g + 10*g) := by
  dsimp only
  constructor
  · rintro ⟨a,b⟩
    have d := descend hc hm (s+t) s t hs (by omega) (by omega) ht (by omega) a b
    have g := Nat.gcd_le_left t hs
    have p := Nat.gcd_pos_of_pos_left t hs
    exact ⟨d, hm _ _ p (Nat.gcd_dvd_left s t) (by omega) hs (by omega),
      hm _ _ p (Nat.gcd_dvd_right s t) ht (by omega) (by omega)⟩
  · omega

end LongReturns
