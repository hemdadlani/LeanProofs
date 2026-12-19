import Std

namespace PolynomialSteps

-- Exact recurrence a*q=d+b, d'=d*q. After one step, both d' and
-- the error d'+b*q have the required divisibilities.
theorem initial {a b d q : Nat} (raw : a*q=d+b) :
    q ∣ d*q ∧ q^2 ∣ d*q+b*q := by
  refine ⟨Nat.dvd_mul_left _ _, a, ?_⟩
  rw [← Nat.add_mul, ← raw, Nat.pow_two]
  grind

theorem propagate {a b d u q : Nat} (raw : a*u=d+b)
    (cop : q.Coprime a) (inv : q ∣ d ∧ q^2 ∣ d+a*q) :
    q ∣ d*u ∧ q^2 ∣ d*u+b*q := by
  refine ⟨Nat.dvd_trans inv.1 (Nat.dvd_mul_right d u), ?_⟩
  apply (cop.pow_left 2).dvd_of_dvd_mul_left
  have id : a*(d*u+b*q) = d*d+b*(d+a*q) := by
    calc
      _ = d*(a*u)+a*b*q := by grind
      _ = _ := by rw [raw]; grind
  rw [id]
  have sq : q^2 ∣ d*d := by rw [Nat.pow_two]; exact Nat.mul_dvd_mul inv.1 inv.1
  exact Nat.dvd_add sq (Nat.dvd_trans inv.2 (Nat.dvd_mul_left _ _))

-- The running denominators are reduced. This supplies q coprime
-- to every subsequent numerator, even if the letters are not periodic.
theorem square {a d q : Nat → Nat} {n : Nat}
    (raw : ∀ i, i < n → a i*q i=d i+a (i+1))
    (update : ∀ i, i < n → d (i+1)=d i*q i)
    (reduced : ∀ i, i < n → Nat.Coprime (d i) (a i))
    (i j : Nat) (ij : i < j) (jn : j ≤ n) :
    q i ∣ d j ∧ q i ^ 2 ∣ d j + a j*q i := by
  induction ij with
  | refl =>
    rw [update i (by omega)]
    exact initial (raw i (by omega))
  | @step j h ih =>
    have prev := ih (by omega)
    rw [update j (by omega)]
    exact propagate (raw j (by omega))
      ((reduced j (by omega)).coprime_dvd_left prev.1) prev

-- A full period telescopes the first-order coefficient. If x divides d
-- and x² divides a₀*d - a*x, then the same holds for the next step.
theorem tangent {a b d y x c k : Nat} (raw : a*y=d*(d+b)) (pos : 0<a) (cop : x.Coprime a)
    (dx : x ∣ d) (inv : c*d = a*x + x^2 * k) :
    x ∣ y ∧ ∃ h, c*y = b*x + x^2*h := by
  have eq : a*(c*y) = a*(b*x) + (c*(d*d)+b*(x^2*k)) := by
    calc
      _ = c*(d*d)+b*(c*d) := by
        rw [Nat.mul_left_comm, raw]
        grind
      _ = _ := by rw [inv]; grind
  have xy : x ∣ y := by
    apply cop.dvd_of_dvd_mul_left
    rw [raw]
    exact Nat.dvd_trans dx (Nat.dvd_mul_right d _)
  refine ⟨xy, ?_⟩
  have sq : x^2 ∣ d*d := by rw [Nat.pow_two]; exact Nat.mul_dvd_mul dx dx
  have prod : x^2 ∣ c*(d*d)+b*(x^2*k) :=
    Nat.dvd_add (Nat.dvd_trans sq (Nat.dvd_mul_left _ _))
      (Nat.dvd_trans (Nat.dvd_mul_right (x^2) k) (Nat.dvd_mul_left _ _))
  have le : b*x ≤ c*y := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [eq]
    omega
  have sub : x^2 ∣ c*y-b*x := by
    apply (cop.pow_left 2).dvd_of_dvd_mul_left
    rw [Nat.mul_sub, eq, Nat.add_sub_cancel_left]
    exact prod
  obtain ⟨h, hh⟩ := sub
  exact ⟨h, by omega⟩

theorem jump {a d : Nat → Nat} {n : Nat} (period : a n = a 0)
    (update : ∀ i, i < n → a i*d (i+1)=d i*(d i+a (i+1)))
    (pos : ∀ i, 0 < a i) (cop : ∀ i, Nat.Coprime (d 0) (a i)) :
    d 0 ^ 2 ∣ d n - d 0 := by
  have step : ∀ i, i ≤ n → d 0 ∣ d i ∧ ∃ h, a 0*d i = a i*d 0 + d 0^2*h := by
    intro i hi
    induction i with
    | zero => exact ⟨Nat.dvd_refl _, 0, by simp⟩
    | succ i ih =>
      obtain ⟨dv, h, eq⟩ := ih (by omega)
      exact tangent (update i hi) (pos i) (cop i) dv eq
  obtain ⟨_, h, hh⟩ := step n (Nat.le_refl n)
  apply ((cop 0).pow_left 2).dvd_of_dvd_mul_left
  rw [period] at hh
  rw [Nat.mul_sub, hh, Nat.add_sub_cancel_left]
  exact Nat.dvd_mul_right _ _

def w (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

theorem checkpoint_jump {d : Nat → Nat} {z t : Nat}
    (start : d 0 = 205 + 286*z) (finish : d 8 = 205 + 286*t)
    (update : ∀ i, i < 8 → w i*d (i+1)=d i*(d i+w (i+1))) :
    (205+286*z)^2 ∣ t-z := by
  have unit : (205+286*z).Coprime 286 := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.mul_comm 286 z,
      Nat.gcd_add_mul_right_right]
    decide
  have factors : ∀ j : Fin 8, 0 < w j ∧ w j ∣ 286^4 := by decide +kernel
  have h (i : Nat) : 0 < w i ∧ w i ∣ 286^4 := by
    have v := factors ⟨i%8, by omega⟩
    simp only [w, Nat.mod_mod] at v ⊢
    exact v
  have cp (i : Nat) : (d 0).Coprime (w i) := by
    rw [start]
    exact (unit.pow_right 4).coprime_dvd_right (h i).2
  have dv := jump (by decide : w 8 = w 0) update (fun i => (h i).1) cp
  rw [finish, start, Nat.add_sub_add_left, ← Nat.mul_sub] at dv
  exact (unit.pow_left 2).dvd_of_dvd_mul_left dv

-- Compute each of the first eight checkpoints. A failed exact division
-- makes all later values nonintegral. Keep one factor 286 after step 64.
def checkpoints (z : Nat) : Nat × Nat := Id.run do
  let mut m := 286*(13*16*11*8*13*8*11*16)^8
  let mut x := 205+286*z
  let mut firstEven := 8
  for i in [:64] do
    let a := w i
    let r := x*(x+w (i+1))
    if r%a != 0 then return (i/8,firstEven)
    m := m/a
    x := r/a%m
    if x%2 == 0 then firstEven := min firstEven (i/8)
    if i%8 == 7 && x%286 != 205 then return (i/8,firstEven)
  return (8,firstEven)

def starts := [64783979283151853364488527573539,71405136627408122614097070222010,
  148540241275643918594474820575458,224874656402047427787959093647418,
  466899923103713897120943193758059]

set_option maxRecDepth 4096 in
theorem results : starts.map (fun z => (checkpoints z).1) = [7,7,7,7,7] ∧
    starts.map (fun z => min 7 (checkpoints z).2) = [7,6,6,7,7] := by decide +kernel

end PolynomialSteps
