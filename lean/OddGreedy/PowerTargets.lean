import Std

namespace PowerTargets

def a (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

theorem constants : ∀ i : Fin 8,
    let K := 2 * (a i : Int) * a (i.val+2) - (a (i.val+1) : Int)^2
    (-343 : Int) ≤ K ∧ K ≤ 343 ∧ (i.val = 0 → K = 30) ∧
    8 ≤ a i ∧ a i ≤ 16 ∧ (1 + a (i.val+1)) % 2 = a i % 2 := by
  decide +kernel

-- First three steps. first z = D₁, twice z = 2D₂, four z = 4D₃.
def first (z : Nat) := (205+286*z)*(17+22*z)
def twice (z : Nat) := first z*(first z+11)/8
def four (z : Nat) := twice z*((twice z+16)/11)

theorem cancellations (z : Nat) :
    8 * twice z = first z*(first z+11) ∧
    11 * four z = twice z*(twice z+16) := by
  have odd : first z % 8 = 5 := by
    have h : ∀ i : Fin 8, first i % 8 = 5 := by decide +kernel
    have eq : first z % 8 = first (z%8) % 8 := by
      unfold first
      simp [Nat.mul_mod, Nat.add_mod]
    exact eq.trans (h ⟨_, Nat.mod_lt _ (by decide)⟩)
  have el : first z % 11 = 9 := by
    have h : ∀ i : Fin 11, first i % 11 = 9 := by decide +kernel
    have eq : first z % 11 = first (z%11) % 11 := by
      unfold first
      simp [Nat.mul_mod, Nat.add_mod]
    exact eq.trans (h ⟨_, Nat.mod_lt _ (by decide)⟩)
  have div8 : first z*(first z+11) % 8 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod, odd]
  have div11 : first z*(first z+11) % 11 = 4 := by
    rw [Nat.mul_mod, Nat.add_mod, el]
  have eq8 : 8 * twice z = first z*(first z+11) := by
    unfold twice
    omega
  have eq11 : 11 * ((twice z+16)/11) = twice z+16 := by omega
  exact ⟨eq8, by rw [four, Nat.mul_left_comm, eq11]⟩

theorem floor_three (z : Nat) : 209200000000 ≤ four z := by
  have h : 3485 ≤ first z := Nat.mul_le_mul
    (show 205 ≤ 205+286*z by omega) (show 17 ≤ 17+22*z by omega)
  have h2 := Nat.mul_le_mul h (show 3496 ≤ first z+11 by omega)
  have h3 := cancellations z
  have h4 := Nat.mul_le_mul (show 1520000 ≤ twice z by omega)
    (show 1520016 ≤ twice z+16 by omega)
  omega

-- Clear denominators without further cancellation, starting at index 3.
def M : Nat → Nat
  | 0 => 4
  | k+1 => a (k+3) * (M k)^2

def N (z : Nat) : Nat → Nat
  | 0 => four z
  | k+1 => N z k * (N z k + a (k+4)*M k)

theorem square (z k : Nat) : (N z k)^2 ≤ N z (k+1) := by
  rw [N, Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem growth (z k : Nat) : 209200000000 ^ (2^k) ≤ N z k := by
  induction k with
  | zero => simpa [N] using floor_three z
  | succ k ih =>
    rw [Nat.pow_succ 2, Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left ih 2) (square z k)

theorem separation (z t : Nat) : (16 * M (4+t))^7 ≤ N z (4+t) := by
  induction t with
  | zero =>
    exact Nat.le_trans (show (16*M 4)^7 ≤ 209200000000 ^ (2^4) by decide +kernel)
      (growth z 4)
  | succ t ih =>
    have ha : a (4+t+3) ≤ 16 := by
      simpa [a] using (constants ⟨(4+t+3)%8, Nat.mod_lt _ (by decide)⟩).2.2.2.2.1
    have hm : 16*M (4+t+1) ≤ (16*M (4+t))^2 := by
      rw [M, Nat.mul_pow, Nat.pow_two 16, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    calc
      _ ≤ ((16*M (4+t))^2)^7 := Nat.pow_le_pow_left hm _
      _ = ((16*M (4+t))^7)^2 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
      _ ≤ (N z (4+t))^2 := Nat.pow_le_pow_left ih _
      _ ≤ _ := square z (4+t)

-- If the error in the integer recurrence has magnitude below two,
-- the parity of the letters and the two denominators forces equality.
theorem round (x y a b : Nat) (hx : x%2=1) (hy : y%2=1)
    (hab : (1+b)%2=a%2) (h1 : x*(x+b) < a*y+2)
    (h2 : a*y < x*(x+b)+2) : x*(x+b)=a*y := by
  have hp : x*(x+b)%2 = a*y%2 := by
    rw [Nat.mul_mod, Nat.add_mod, hx, Nat.mul_mod a y, hy, Nat.one_mul, Nat.mul_one]
    omega
  omega

end PowerTargets
