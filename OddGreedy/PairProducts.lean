import Std

/- A window of W, with choices q₀ through q₁₂. The denominator at the
   next numerator, 11, has to be prime to 11. -/
namespace PairProducts

def w (i : Nat) := (#[8,11,16,13,16,11,8,13] : Array Nat)[i%8]!
def chain (q : Nat → Nat) : Prop :=
  ∀ i, i < 12 → w i * q i * q i + w (i+2) = w (i+1) * (q i + q (i+1))

-- Recover y mod m from (x+y) mod m and x mod m.
def diff (m z x : Nat) := (z+(m-x%m))%m

theorem undo {m : Nat} (hm : 0 < m) (x y : Nat) :
    diff m ((x+y)%m) x = y%m := by
  unfold diff
  rw [Nat.mod_add_mod, Nat.add_comm x y, Nat.add_assoc, ← Nat.add_mod_mod]
  have h : (x + (m - x%m))%m = 0 := by
    rw [← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.le_of_lt (Nat.mod_lt x hm)), Nat.mod_self]
  rw [h, Nat.add_zero]

def poly (a c x : Nat) := a*x*x+c

theorem reduce (a c x m : Nat) : poly a c (x%m)%m = poly a c x%m := by
  unfold poly
  rw [Nat.add_mod, Nat.mul_mod_mod, Nat.mul_mod, Nat.mul_mod_mod a x m,
    ← Nat.mul_mod, ← Nat.add_mod]

-- u is the inverse of b mod m.
def step (m a c u x : Nat) := diff m (poly a c x * u % m) x

theorem advance {a b c x y : Nat} (m u : Nat) (hm : 1 < m)
    (hu : b*u%m = 1) (h : a*x*x+c = b*(x+y)) :
    step m a c u (x%m) = y%m := by
  change poly a c x = _ at h
  unfold step diff
  rw [← Nat.mod_mul_mod, reduce, Nat.mod_mul_mod, Nat.mod_mod, h,
    Nat.mul_comm b, Nat.mul_assoc, ← Nat.mul_mod_mod, hu, Nat.mul_one]
  exact undo (by omega) x y

-- The fourth step divides by p itself, so one digit is lost.
def dropDigit (p a c x : Nat) := diff p (poly a c x % (p*p) / p) x

theorem drop_ok {a c x y p : Nat} (hp : 0 < p) (h : a*x*x+c = p*(x+y)) :
    dropDigit p a c (x%(p*p)) = y%p := by
  change poly a c x = _ at h
  unfold dropDigit diff
  rw [reduce, h, Nat.mod_mul_right_div_self, Nat.mul_div_cancel_left _ hp,
    Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p p)]
  exact undo hp x y

theorem last_ok {a c x y p : Nat} (h : a*x*x+c = p*(x+y)) :
    poly a c (x%p)%p = 0 := by
  rw [reduce, poly, h, Nat.mul_mod_right]

-- Starting at a 13, the next four letters are 16,11,8,13.
def from3 (x : Nat) :=
  let y := step 169 13 11 74 x
  let z := step 169 16 8 123 y
  let t := step 169 11 13 148 z
  let r := dropDigit 13 8 8 t
  let s := step 13 13 11 148 r
  let v := step 13 8 16 123 s
  let u := step 13 11 13 74 v
  (poly 8 8 t % 13, poly 16 16 u % 13, x*y%169, z*t%13)

-- Starting at the second 11, the next four letters are 8,13,8,11.
def from5 (x : Nat) :=
  let y := step 121 11 13 106 x
  let z := step 121 8 8 28 y
  let t := step 121 13 11 106 z
  let r := dropDigit 11 8 16 t
  let s := step 11 11 13 53 r
  let v := step 11 16 16 28 s
  let u := step 11 13 11 53 v
  (poly 8 16 t % 11, u, x*y%121)

-- If the first product fails to lift at 11, recover q₅ mod 11.
def lift11 (x : Nat) :=
  let y := step 121 13 11 53 x
  (x*y%121, dropDigit 11 16 8 y)

def from1 (x : Nat) :=
  let y := step 11 11 13 53 x
  let z := step 11 16 16 28 y
  let t := step 11 13 11 53 z
  (poly 16 8 t % 11, z*t%11)

def good13 (A B : Nat) : Prop :=
  A%13 = 6 ∧ A^12%169 ≠ 1 ∧ B%13 = 12
def good11 (A B : Nat) : Prop :=
  A%11 = 2 ∧ (B%11 = 2 ∨ B%11 = 7) ∧ (A^10%121 ≠ 1 ∨ B^10%121 ≠ 1)

instance (A B : Nat) : Decidable (good13 A B) := by unfold good13; infer_instance

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

theorem table1 : ∀ x : Fin 11, (from1 x).1 = 0 → (from1 x).2 = 2 := by
  decide +kernel
theorem table3 : ∀ x : Fin 169, (from3 x).1 = 0 → (from3 x).2.1 = 0 →
    good13 (from3 x).2.2.1 (from3 x).2.2.2 := by decide +kernel
theorem table5 : ∀ x : Fin 121, (from5 x).1 = 0 → (from5 x).2.1 ≠ 0 →
    ((from5 x).2.2%11 = 2 ∨ (from5 x).2.2%11 = 7) ∧
    (x.val%11 ≠ 1 ∨ (from5 x).2.2^10%121 ≠ 1) := by decide +kernel
theorem tableLift : ∀ x : Fin 121, (lift11 x).1%11 = 2 →
    (lift11 x).1^10%121 ≠ 1 ∨ (lift11 x).2 = 1 := by decide +kernel

-- Replace the finite-state computation by exact residues of an arbitrary chain.
theorem window {q : Nat → Nat} (h : chain q) (unit : q 12%11 ≠ 0) :
    good11 (q 3*q 4) (q 5*q 6) ∧ good13 (q 3*q 4) (q 5*q 6) := by
  have h1 := table1 ⟨q 1%11, by omega⟩
  have h3 := table3 ⟨q 3%169, by omega⟩
  have h5 := table5 ⟨q 5%121, by omega⟩
  unfold from1 at h1
  unfold from3 at h3
  unfold from5 at h5
  dsimp only at h1
  rw [advance 11 53 (a:=11) (c:=13) (by decide) (by decide) (h 1 (by decide))] at h1
  rw [advance 11 28 (a:=16) (c:=16) (by decide) (by decide) (h 2 (by decide))] at h1
  rw [advance 11 53 (a:=13) (c:=11) (by decide) (by decide) (h 3 (by decide))] at h1
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod] at h1
  dsimp only at h3
  rw [advance 169 74 (a:=13) (c:=11) (by decide) (by decide) (h 3 (by decide))] at h3
  rw [advance 169 123 (a:=16) (c:=8) (by decide) (by decide) (h 4 (by decide))] at h3
  rw [advance 169 148 (a:=11) (c:=13) (by decide) (by decide) (h 5 (by decide))] at h3
  rw [drop_ok (p:=13) (a:=8) (c:=8) (by decide) (h 6 (by decide))] at h3
  rw [advance 13 148 (a:=13) (c:=11) (by decide) (by decide) (h 7 (by decide))] at h3
  rw [advance 13 123 (a:=8) (c:=16) (by decide) (by decide) (h 8 (by decide))] at h3
  rw [advance 13 74 (a:=11) (c:=13) (by decide) (by decide) (h 9 (by decide))] at h3
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod] at h3
  dsimp only at h5
  rw [advance 121 106 (a:=11) (c:=13) (by decide) (by decide) (h 5 (by decide))] at h5
  rw [advance 121 28 (a:=8) (c:=8) (by decide) (by decide) (h 6 (by decide))] at h5
  rw [advance 121 106 (a:=13) (c:=11) (by decide) (by decide) (h 7 (by decide))] at h5
  rw [drop_ok (p:=11) (a:=8) (c:=16) (by decide) (h 8 (by decide))] at h5
  rw [advance 11 53 (a:=11) (c:=13) (by decide) (by decide) (h 9 (by decide))] at h5
  rw [advance 11 28 (a:=16) (c:=16) (by decide) (by decide) (h 10 (by decide))] at h5
  rw [advance 11 53 (a:=13) (c:=11) (by decide) (by decide) (h 11 (by decide))] at h5
  rw [Nat.mul_mod_mod, Nat.mod_mul_mod] at h5
  have final {a c x y p : Nat} (hp : p ∣ p*p) (e : a*x*x+c = p*(x+y)) :
      poly a c (x%(p*p))%p = 0 := by
    rw [← reduce a c (x%(p*p)) p, Nat.mod_mod_of_dvd _ hp]
    exact last_ok e
  have A := h1 (last_ok (h 4 (by decide)))
  have B := h3 (final (Nat.dvd_mul_right _ _) (h 6 (by decide))) (last_ok (h 10 (by decide)))
  have C := h5 (final (Nat.dvd_mul_right _ _) (h 8 (by decide))) unit
  have rem (x y : Nat) : (x%169)*(y%169)%13 = x*y%13 := by
    rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (show 13 ∣ 169 by decide),
      Nat.mod_mod_of_dvd _ (show 13 ∣ 169 by decide), ← Nat.mul_mod]
  rw [rem] at B
  unfold good13 at B
  rw [Nat.mod_mod_of_dvd _ (show 13 ∣ 169 by decide), ← Nat.pow_mod, Nat.mod_mod] at B
  have link := tableLift ⟨q 3%121, by omega⟩
  unfold lift11 at link
  dsimp only at link
  rw [advance 121 53 (a:=13) (c:=11) (by decide) (by decide) (h 3 (by decide)),
    drop_ok (p:=11) (a:=16) (c:=8) (by decide) (h 4 (by decide)),
    Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mod_mod_of_dvd _ (show 11 ∣ 121 by decide),
    ← Nat.pow_mod] at link
  simp only [Nat.mod_mod_of_dvd _ (show 11 ∣ 121 by decide), ← Nat.pow_mod] at C
  refine ⟨⟨A, C.1, ?_⟩, B⟩
  rcases link A with lifts | one
  · exact Or.inl lifts
  · exact Or.inr (C.2.resolve_left (fun f => f one))

-- The 13 exact denominator updates imply the congruences with no size bound.
theorem pair_products {d q : Nat → Nat}
    (raw : ∀ i, i < 13 → w i * q i = d i + w (i+1))
    (update : ∀ i, i < 13 → d (i+1) = d i * q i)
    (unit : d 13%11 ≠ 0) :
    good11 (q 3*q 4) (q 5*q 6) ∧ good13 (q 3*q 4) (q 5*q 6) := by
  have h : chain q := by
    intro i hi
    have e := raw (i+1) (by omega)
    rw [update i (by omega), show i+1+1 = i+2 by rfl] at e
    rw [raw i (by omega), Nat.add_mul, Nat.mul_add, e]
    omega
  apply window h
  intro bad
  apply unit
  change d (12+1)%11 = 0
  rw [update 12 (by decide), Nat.mul_mod, bad, Nat.mul_zero]

end PairProducts
