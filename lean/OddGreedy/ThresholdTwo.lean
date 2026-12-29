import Std

namespace ThresholdTwo

-- x is the entry just BEFORE the aligned block, at phase 7.  The
-- residual there is zero.  The next three residuals are -e, -e, d.
def Start (x e d : Nat) : Prop :=
  ∃ m₀ m₁ m₂ m₃ : Nat,
    16*m₀ = x*(x+13) ∧ 13*m₁+e = m₀*(m₀+16) ∧
    16*m₂+e = m₁*(m₁+11) ∧ 11*m₃ = m₂*(m₂+8)+d ∧
    m₀%11 ≠ 0 ∧ m₁%11 ≠ 0

def Allowed (x : Nat) : Prop :=
  Start x 0 0 ∨ Start x 2 2 ∨ Start x 0 2

-- An actual C block in naturals, ending at the next phase 7.
def C (x y : Nat) : Prop :=
  ∃ m₀ m₁ m₂ m₃ m₄ m₅ m₆ : Nat,
    16*m₀ = x*(x+13) ∧ 13*m₁ = m₀*(m₀+16) ∧
    16*m₂ = m₁*(m₁+11) ∧ 11*m₃ = m₂*(m₂+8)+2 ∧
    8*m₄ = m₃*(m₃+13)+2 ∧ 13*m₅ = m₄*(m₄+8) ∧
    8*m₆ = m₅*(m₅+11) ∧ 11*y = m₆*(m₆+16)

def quad (x b d : Nat) := x*(x+b)+d

theorem reduce (x b d q : Nat) :
    quad x b d % q = quad (x%q) b d % q := by
  simp [quad, Nat.mul_mod, Nat.add_mod]

-- For denominators prime to 11 multiply by an inverse modulo the
-- current precision. Each denominator 11 instead costs one digit.
def step (x b d inv q : Nat) := inv * quad x b d % q

theorem unit_step {x y a b d inv q : Nat}
    (eq : a*y = quad x b d) (unit : inv*a%q = 1) :
    y%q = step (x%q) b d inv q := by
  unfold step
  conv => rhs; rw [Nat.mul_mod, ← reduce, ← eq, ← Nat.mul_mod,
    ← Nat.mul_assoc, Nat.mul_mod, unit, Nat.one_mul, Nat.mod_mod]

theorem drop_digit {x y b d q : Nat} (eq : 11*y = quad x b d) :
    y%q = (quad (x%(11*q)) b d % (11*q))/11 := by
  rw [← reduce, ← eq, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ (by decide)]

-- Three unit divisions, a loss of one digit, then the same pattern.
def ret (x : Nat) : Nat :=
  let m₀ := step x 13 0 13726 14641
  let m₁ := step m₀ 16 0 4505 14641
  let m₂ := step m₁ 11 0 13726 14641
  let m₃ := (quad m₂ 8 2 % 14641)/11
  let m₄ := step m₃ 13 2 832 1331
  let m₅ := step m₄ 8 0 512 1331
  let m₆ := step m₅ 11 0 832 1331
  (quad m₆ 16 0 % 1331)/11

set_option maxHeartbeats 1500000 in
theorem return_mod {x y : Nat} (h : C x y) :
    y%121 = ret (x%14641) := by
  obtain ⟨m₀,m₁,m₂,m₃,m₄,m₅,m₆,h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  have v₀ := unit_step (b := 13) (d := 0) (inv := 13726) (q := 14641) h₀ (by decide)
  have v₁ := unit_step (b := 16) (d := 0) (inv := 4505) (q := 14641) h₁ (by decide)
  have v₂ := unit_step (b := 11) (d := 0) (inv := 13726) (q := 14641) h₂ (by decide)
  have v₃ : m₃%1331 = (quad (m₂%14641) 8 2 % 14641)/11 :=
    drop_digit (b := 8) (d := 2) (q := 1331) h₃
  have v₄ := unit_step (b := 13) (d := 2) (inv := 832) (q := 1331) h₄ (by decide)
  have v₅ := unit_step (b := 8) (d := 0) (inv := 512) (q := 1331) h₅ (by decide)
  have v₆ := unit_step (b := 11) (d := 0) (inv := 832) (q := 1331) h₆ (by decide)
  have v₇ : y%121 = (quad (m₆%1331) 16 0 % 1331)/11 :=
    drop_digit (b := 16) (d := 0) (q := 121) h₇
  simp only [ret, ← v₀, ← v₁, ← v₂, ← v₃, ← v₄, ← v₅, ← v₆, ← v₇]

def row (j : Nat) := (#[1,7,5,6,10,6,5,7,1,9,9] : Array Nat)[j]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem digits : ∀ j k l : Fin 11,
    let y := ret (10 + 11*j.val + 121*k.val + 1331*l.val)
    y%11 = row j.val ∧ (y%11 = 10 → y = 43) := by
  decide +kernel

-- The entry calculation uses the phase-7 unit tests at the two
-- intermediate values. With e=d=0 these distinguish the two usable roots.
def entry (x e d : Nat) : Prop :=
  let m₀ := step x 13 0 9 11
  let m₁ := step m₀ 16 (11-e) 6 11
  let m₂ := step m₁ 11 (11-e) 9 11
  quad m₂ 8 d % 11 = 0 ∧ m₀ ≠ 0 ∧ m₁ ≠ 0

theorem entry_test {x e d : Nat} (h : Start x e d) (he : e ≤ 11) :
    entry (x%11) e d := by
  obtain ⟨m₀,m₁,m₂,m₃,h₀,h₁,h₂,h₃,n₀,n₁⟩ := h
  have v₀ := unit_step (b := 13) (d := 0) (inv := 9) (q := 11) h₀ (by decide)
  have t₁ : 13*(m₁+11) = quad m₀ 16 (11-e+132) := by unfold quad; omega
  have t₂ : 16*(m₂+11) = quad m₁ 11 (11-e+165) := by unfold quad; omega
  have v₁ := unit_step (b := 16) (d := 11-e+132) (inv := 6) (q := 11) t₁ (by decide)
  have v₂ := unit_step (b := 11) (d := 11-e+165) (inv := 9) (q := 11) t₂ (by decide)
  have w₁ : m₁%11 = step (m₀%11) 16 (11-e) 6 11 := by
    unfold step quad at v₁ ⊢
    omega
  have w₂ : m₂%11 = step (m₁%11) 11 (11-e) 9 11 := by
    unfold step quad at v₂ ⊢
    omega
  have last : quad (m₂%11) 8 d % 11 = 0 := by
    rw [← reduce]; unfold quad; omega
  simp only [entry, ← v₀, ← w₁, ← w₂]
  exact ⟨last,n₀,n₁⟩

theorem allowed_residues {x : Nat} (h : Allowed x) :
    x%11 = 2 ∨ x%11 = 4 ∨ x%11 = 5 ∨ x%11 = 7 ∨ x%11 = 10 := by
  have table : ∀ i : Fin 11,
      (entry i.val 0 0 ∨ entry i.val 2 2 ∨ entry i.val 0 2) →
      i.val = 2 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 7 ∨ i.val = 10 := by
    unfold entry
    decide +kernel
  apply table ⟨x%11, Nat.mod_lt _ (by decide)⟩
  rcases h with h | h | h
  · exact .inl (entry_test h (by decide))
  · exact .inr (.inl (entry_test h (by decide)))
  · exact .inr (.inr (entry_test h (by decide)))

-- C has only one possible entry residue, even before excluding nonunits.
set_option maxHeartbeats 1500000 in
theorem c_entry {x y : Nat} (h : C x y) : x%11 = 10 := by
  obtain ⟨m₀,m₁,m₂,m₃,_,_,_,h₀,h₁,h₂,h₃,_⟩ := h
  have v₀ := unit_step (b := 13) (d := 0) (inv := 9) (q := 11) h₀ (by decide)
  have v₁ := unit_step (b := 16) (d := 0) (inv := 6) (q := 11) h₁ (by decide)
  have v₂ := unit_step (b := 11) (d := 0) (inv := 9) (q := 11) h₂ (by decide)
  have table : ∀ i : Fin 11,
      quad (step (step (step i.val 13 0 9 11) 16 0 6 11) 11 0 9 11) 8 2 % 11 = 0 →
      i.val = 10 := by decide +kernel
  apply table ⟨x%11, Nat.mod_lt _ (by decide)⟩
  dsimp only
  rw [← v₀, ← v₁, ← v₂, ← reduce]
  unfold quad
  omega

theorem c_digits {x y : Nat} (h : C x y) :
    y%11 = row (x/11%11) ∧ (y%11 = 10 → y%121 = 43) := by
  have hx := c_entry h
  have t := digits ⟨x/11%11, by omega⟩ ⟨x/121%11, by omega⟩ ⟨x/1331%11, by omega⟩
  have dec : 10 + 11*(x/11%11) + 121*(x/121%11) + 1331*(x/1331%11) = x%14641 := by
    omega
  dsimp only at t
  rw [dec, ← return_mod h] at t
  have eq : (y%121)%11 = y%11 := by omega
  rw [eq] at t
  exact t

-- This is a three-block obstruction. The following block must itself
-- have an admissible start for the consecutive C's to be ruled out.
theorem noCC {x y z : Nat} (first : C x y) (second : C y z)
    (next : Allowed z) : False := by
  have forced := (c_digits first).2 (c_entry second)
  have digit : y/11%11 = 3 := by omega
  have last := (c_digits second).1
  rw [digit, show row 3 = 6 by decide] at last
  have := allowed_residues next
  omega

end ThresholdTwo
