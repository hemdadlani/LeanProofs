import Std

/- Finite checks and the abstract nonperiodicity argument for §26.
   A return starts at the first 13 (phase 3) and ends at phase 3 again. -/
namespace ProductRuns

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def w (i : Nat) := (#[8,11,16,13,16,11,8,13] : Array Nat)[i%8]!

-- The input to the first 13 must be 7 mod 11. For each possible
-- denominator at phase 2 carry out the three steps before the second 11.
def first11 (d : Nat) : Nat × Nat :=
  let x := d*(d+13)*9%11
  let y := x*(x+16)*6%11
  (x,y*(y+11)*9%11)

theorem anchor : ∀ d : Fin 11, (first11 d).2 = 3 → (first11 d).1 = 7 := by
  decide +kernel

def seed (p : Nat) := if p == 11 then 7 else 10
def inv (p a : Nat) :=
  if p == 11 then (if a == 8 then 832 else if a == 16 then 416 else 512)
  else (if a == 8 then 824 else if a == 16 then 412 else 799)

theorem inverses :
    (∀ p ∈ [11,13], ∀ a ∈ [8,11,13,16], a ≠ p → a*inv p a%p^3 = 1) ∧
    11*2979%4096 = 1 ∧ 13*3781%4096 = 1 := by decide +kernel

structure Row where
  x : Nat
  a : Nat
  b : Nat
  regular : Bool
  deriving DecidableEq, Repr

-- For an isolated window the endpoint at phase 3 need only lead to
-- a unit after two more steps at 11. Otherwise require the same anchor.
def oddRow (p x : Nat) (last : Bool) : Option Row := Id.run do
  let mut m := p^3
  let mut d := x
  let mut a := 1
  let mut b := 1
  let mut reg := true
  for i in [3:11] do
    let u := w i
    let v := w (i+1)
    if (2*d+v)%p == 0 then reg := false
    let mut q := d+v
    if u == p then
      if q%p != 0 then return none
      q := q/p
      m := m/p
    else q := q * inv p u % m
    if i < 5 then a := a*q%(p*p)
    else if i < 7 then b := b*q%(p*p)
    d := d*q%m
  if last && p == 11 then
    let y := d*(d+16)*6%11
    if y*(y+11)*9%11 == 0 then return none
  else if d != seed p then return none
  return some ⟨x,a,b,reg⟩

def odds (p : Nat) (last : Bool) :=
  (List.range (p*p)).filterMap fun k => oddRow p (seed p + p*k) last

def eleven := odds 11 false
def thirteen := odds 13 false
def terminal := odds 11 true

theorem eleven_rows : eleven.map (fun r => (r.x,r.b)) =
    [(29,57),(161,90),(183,95),(491,7),(755,2),(887,24),(975,106),(1030,73)] ∧
    eleven.all (·.regular) = true ∧ (eleven.map (·.b)).eraseDups.length = 8 := by
  decide +kernel
theorem thirteen_rows : thirteen.map (fun r => (r.x,r.a)) =
    [(114,149),(1648,6),(1817,162),(2142,136)] ∧
    thirteen.all (·.regular) = true ∧ (thirteen.map (·.a)).eraseDups.length = 4 := by
  decide +kernel
theorem terminal_rows : terminal.length = 28 ∧
    (terminal.map fun r => (r.a,r.b)).eraseDups.length = 28 := by decide +kernel

-- At the odd letter the denominator map gains a bit. Take a representative
-- at double the current modulus to compute the output with this extra bit.
def binaryRow (x : Nat) : Option Row := Id.run do
  let mut d := x
  let mut m := 2048
  let mut a := 0
  let mut b := 0
  for j in [:4] do
    let i := 3+2*j
    let e := w (i+1)
    let q := (d+e)*(if w i == 11 then 2979 else 3781)%(2*m)
    let y := d*q%(2*m)
    if (y+w (i+2))%(2*e) != e then return none
    let r := (y+w (i+2))/e
    if j == 0 then a := q*r%128
    if j == 1 then b := q*r%16
    m := 2*m/e
    d := y*r%m
  return some ⟨x,a,b,true⟩

def binary := (List.range 1024).filterMap fun k => binaryRow (2*k+1)

theorem binary_rows : binary.map (fun r => (r.x,r.a,r.b)) =
    [(73,111,1),(265,71,15),(409,121,7),(473,65,1),(679,97,9),(791,111,9),(855,55,15),(999,73,7),(1033,39,7),(1177,89,15),(1241,33,9),(1353,15,9),(1559,79,1),(1623,23,7),(1767,41,15),(1959,1,1) ] ∧
    (binary.map fun r => (r.a,r.b)).eraseDups.length = 16 := by decide +kernel

-- A general argument independent of the table computation. For one prime
-- take m = p and R = p^loss. A matching letter and an output congruence
-- at depth n are equivalent to an input congruence at depth n+1.
section
variable {α : Type} {X : Nat → Nat} {S : Nat → α} {m R : Nat}

def atDepth (m R n x y : Nat) : Prop := x % (m*R^n) = y % (m*R^n)

def ReturnLaw (m R : Nat) (X : Nat → Nat) (S : Nat → α) : Prop :=
  (∀ i j, atDepth m R 0 (X i) (X j)) ∧
  ∀ i j n, atDepth m R (n+1) (X i) (X j) ↔
    S i = S j ∧ atDepth m R n (X (i+1)) (X (j+1))

theorem block_agreement (law : ReturnLaw m R X S) (n i j : Nat) :
    atDepth m R n (X i) (X j) ↔ ∀ k, k < n → S (i+k) = S (j+k) := by
  induction n generalizing i j with
  | zero => exact iff_of_true (law.1 i j) (by intro k h; omega)
  | succ n ih =>
    rw [law.2, ih]
    constructor
    · rintro ⟨h, t⟩ (_|k) hk
      · exact h
      · rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm i k 1, Nat.add_right_comm j k 1]
        exact t k (by omega)
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      intro k hk
      rw [Nat.add_right_comm i 1 k, Nat.add_right_comm j 1 k]
      exact h (k+1) (by omega)

theorem no_period (law : ReturnLaw m R X S) (hm : 0 < m) (hr : 1 < R)
    (growth : ∀ i j, i < j → X i < X j) (i j : Nat) (lt : i < j) :
    ¬ ∀ k, S (i+k) = S (j+k) := by
  intro tail
  have eq := (block_agreement law (X j) i j).mpr (fun k _ => tail k)
  have big : X j < m*R^(X j) := by
    have h := Nat.lt_pow_self (n:=X j) hr
    have bound := Nat.mul_le_mul_right (R^(X j)) hm
    omega
  unfold atDepth at eq
  rw [Nat.mod_eq_of_lt big, Nat.mod_eq_of_lt (Nat.lt_trans (growth i j lt) big)] at eq
  exact (Nat.ne_of_lt (growth i j lt)) eq
end

end ProductRuns
