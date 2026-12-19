import Std

/- Selected proofs for ReturnGcd.md. No external solver is used.
   The reductions to local labels and valuations are written arguments. -/
namespace ReturnGcd

-- On a genuine segment let x = D_i, y = D_(i+8s), and t be the
-- product of all choices strictly between the two starting positions.
theorem genuine_gcd {a b x y q r t u v : Nat}
    (ha : 0 < a) (hu : 0 < u) (unit : Nat.Coprime a y)
    (first : a*q = x+b) (last : a*r = y+b)
    (prod : u+1 = q*t) (next : v+1 = t*r) (jump : y = x*(u+1)) :
    u / Nat.gcd u v = a := by
  have d : x*t ∣ y := ⟨q, by rw [jump, prod]; grind⟩
  have co : Nat.Coprime a (x*t+a) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_self_right]
    exact Nat.Coprime.coprime_dvd_right d unit
  have eq : a*v = u*(x*t+a) := by
    have e1 : a*(v+1) = t*(y+b) := by rw [next, ← last]; grind
    have e2 : a*(u+1) = t*(x+b) := by rw [prod, ← first]; grind
    rw [jump] at e1
    grind
  have dv := co.dvd_of_dvd_mul_right (show a ∣ u*(x*t+a) from ⟨v,eq.symm⟩)
  obtain ⟨k,hk⟩ := dv
  have pos : k > 0 := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [show k = 0 by omega, Nat.mul_zero] at hk
    omega
  rw [hk, Nat.mul_assoc] at eq
  have kv := Nat.mul_left_cancel ha eq
  rw [hk, kv, Nat.mul_comm a k, Nat.gcd_mul_left, co.gcd_eq_one, Nat.mul_one,
      Nat.mul_div_cancel_left _ pos]

-- At the binary pairs, states 1,2,3 are exact valuations, 4 means >= 4,
-- 5 is negative and 6 is the special odd residue 3 modulo 8.
def pair (l u : Nat) : List Nat :=
  if u == 6 then (if l == 4 then [5] else [1,2,3,4])
  else if u == 5 || u == 4 then [u]
  else if u == l then [4]
  else if 2*u < l then [5]
  else if 2*u == l then [6]
  else [2*u-l]

def paths (phase u : Nat) : List (List Nat) :=
  (List.range 5).foldl (fun paths j =>
    let l := (#[4,3,3,4] : Array Nat)[(phase+j)%4]!
    paths.flatMap fun path => (pair l path.getLast!).map fun v => path ++ [v]) [[u]]

theorem short_return :
    (∀ l ∈ [3,4], pair l 4 = [4] ∧ pair l 5 = [5]) ∧
    (∀ k : Fin 4, ∀ u ∈ [1,2,3,4,5],
      (paths k u).all (fun path =>
        (path.getLast! == 4 || path.getLast! == 5) &&
        (path.drop 3).all (· != 6) && decide (path.count 6 ≤ 1)) = true) := by
  decide +kernel

-- The exponents of the gcd quotient when v_p(F) = -alpha.
theorem truncated_loss (h alpha : Nat) :
    h - (h - alpha) = min h alpha := by omega

-- One monic quadratic reads the three factors at the checkpoint.
-- Local rational inputs with a unit denominator can be reduced first.
def quad (d : Nat) := (d+224)^2 + 143

theorem at_two : ∀ x : Fin 16,
    Nat.gcd 16 (quad x) = Nat.gcd 16 (x.val*(x.val+16) + 143) ∧
    Nat.gcd 16 (quad x) = (if x.val%2 = 0 then 1
      else if x.val%8 ∈ [1,7] then 16 else 8) := by decide +kernel

theorem at_thirteen : ∀ x : Fin 13,
    Nat.gcd 13 (quad x) = Nat.gcd 13 (x.val+16) ∧
    (Nat.gcd 13 (quad x) = 13 ↔ x.val = 10) := by decide +kernel

theorem at_eleven : ∀ w : Fin 11,
    let x := w.val*(w.val+13)*9%11
    let y := x*(x+16)*6%11
    let d := y*(y+11)*9%11
    Nat.gcd 11 (quad x) = Nat.gcd 11 (d+8) ∧
    (Nat.gcd 11 (quad x) = 11 ↔ x = 7) := by decide +kernel

theorem initial : ∀ z : Fin 4,
    let x := 205 + 286*z.val
    Nat.gcd 2288 (quad x) = (if z.val < 2 then 1144 else 2288) := by
  decide +kernel

theorem counts : 2^10 * 11^2 * 13^2 = 512 * 40898 ∧
    16 * 8 * 4 = 512 ∧ 16 * 11 * 13 = 2288 := by decide +kernel

-- The propagation argument is independent of the recurrence. H j s t is
-- the valuation for period j, lag s, phase t. A drop means the next
-- comparison s periods later has a smaller valuation.
abbrev Heights := Nat → Nat → Nat → Nat

def Drop (H : Heights) (j s : Nat) : Prop :=
  ∃ t, t < 8 ∧ H (j+s) s t < H j s t

def Visible {α : Type} (H : Heights) (x : Nat → α) : Prop :=
  ∃ t b, t < 8 ∧ ∀ j s, 0 < s → (x j = x (j+s) ↔ b ≤ H j s t)

def Copies {α : Type} (x : Nat → α) (j s : Nat) : Prop :=
  ∀ k, k < s → x (j+k) = x (j+k+s)

def Expands {α : Type} (H : Heights) (x : Nat → α) : Prop :=
  ∀ j s, 0 < s → Copies x j s → H (j+s) s 0 < H j s 0

def Pass (H : Heights) (n : Nat) (lags : List Nat) : Prop :=
  ∃ j s, j < n ∧ s ∈ lags ∧ Drop H j s

theorem propagate {α : Type} {H : Heights} {x : Nat → α}
    (vis : Visible H x) {j s : Nat} (hs : 0 < s) (h : ¬Drop H j s)
    (e : x j = x (j+s)) : x (j+s) = x (j+s+s) := by
  obtain ⟨t,b,ht,v⟩ := vis
  apply (v (j+s) s hs).mpr
  exact Nat.le_trans ((v j s hs).mp e) (Nat.le_of_not_lt fun lt => h ⟨t,ht,lt⟩)

theorem triple (x y z : Bool) : x=y ∨ y=z ∨ x=z := by
  cases x <;> cases y <;> cases z <;> decide

theorem five {α : Type} {a b c d e : α} (somePair : a=b ∨ b=c ∨ a=c)
    (ab : a=b → b=c) (bc : b=c → c=d) (cd : c=d → d=e)
    (ac : a=c → c=e) : c=e := by
  rcases somePair with h|h|h
  · exact (bc (ab h)).trans (cd (bc (ab h)))
  · exact (bc h).trans (cd (bc h))
  · exact ac h

theorem binary {H : Heights} {x : Nat → Bool} (vis : Visible H x)
    (j : Nat) (no : ∀ k, j ≤ k → k ≤ j+2 → ¬Drop H k 1)
    (skip : ¬Drop H j 2) : x (j+2) = x (j+4) :=
  five (triple (x j) (x (j+1)) (x (j+2)))
    (propagate vis (by decide) (no j (by omega) (by omega)))
    (propagate vis (by decide) (no (j+1) (by omega) (by omega)))
    (propagate vis (by decide) (no (j+2) (by omega) (by omega)))
    (propagate vis (by decide) skip)

-- The four bits at 2, or the two at 13, may be any finite family.
theorem width_four {ι : Type} {H : Heights} {x : Nat → ι → Bool}
    (vis : ∀ i, Visible H (fun j => x j i)) (expands : Expands H x) :
    Pass H 4 [1,2] := by
  apply Classical.byContradiction
  intro h
  have no (j s : Nat) (hj : j < 4) (hs : s ∈ [1,2]) : ¬Drop H j s :=
    fun e => h ⟨j,s,hj,hs,e⟩
  apply no 2 2 (by decide) (by decide)
  refine ⟨0,by decide,expands 2 2 (by decide) ?_⟩
  intro k hk
  funext i
  have e := binary (vis i) k (fun j _ _ => no j 1 (by omega) (by decide))
    (no k 2 (by omega) (by decide))
  rw [Nat.add_comm 2 k, Nat.add_assoc]
  exact e

-- At 11 the first bit of u encodes D_5. The full u encodes D_3,
-- and v encodes D_7. All three are visible separately.
theorem width_ten {H : Heights} {u : Nat → Bool × Bool} {v : Nat → Bool}
    (vu : Visible H u) (vb : Visible H (fun j => (u j).1)) (vv : Visible H v)
    (expands : Expands H (fun j => (u j,v j))) : Pass H 10 [1,2,4] := by
  apply Classical.byContradiction
  intro h
  have no (j s : Nat) (hj : j < 10) (hs : s ∈ [1,2,4]) : ¬Drop H j s :=
    fun e => h ⟨j,s,hj,hs,e⟩
  have bit {x : Nat → Bool} (vis : Visible H x) (j : Nat) (hj : j ≤ 7) :
      x (j+2) = x (j+4) :=
    binary vis j (fun k _ _ => no k 1 (by omega) (by decide)) (no j 2 (by omega) (by decide))
  apply no 6 4 (by decide) (by decide)
  refine ⟨0,by decide,expands 6 4 (by decide) ?_⟩
  intro k hk
  rw [Nat.add_comm 6 k]
  apply Prod.ext
  · have a : (u (k+2)).1 = (u (k+4)).1 := bit vb k (by omega)
    have b : (u (k+4)).1 = (u (k+6)).1 := bit vb (k+2) (by omega)
    have somePair : u (k+2) = u (k+4) ∨ u (k+4) = u (k+6) ∨ u (k+2) = u (k+6) := by
      rcases triple (u (k+2)).2 (u (k+4)).2 (u (k+6)).2 with e|e|e
      · exact Or.inl (Prod.ext a e)
      · exact Or.inr (Or.inl (Prod.ext b e))
      · exact Or.inr (Or.inr (Prod.ext (a.trans b) e))
    exact five somePair (propagate vu (by decide) (no (k+2) 2 (by omega) (by decide)))
      (propagate vu (by decide) (no (k+4) 2 (by omega) (by decide)))
      (propagate vu (by decide) (no (k+6) 2 (by omega) (by decide)))
      (propagate vu (by decide) (no (k+2) 4 (by omega) (by decide)))
  · have e := bit vv (k+2) (by omega)
    have p (j : Nat) (hj : j < 10) := propagate vv (by decide) (no j 2 hj (by decide))
    have e' := p (k+4) (by omega) e
    exact e'.trans (p (k+6) (by omega) e')

-- Replay each finalist directly. The modulus always contains 2288
-- times every divisor still to be used through the ninth period.
def letter (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

def replay (z : Nat) : Nat × Nat × Nat := Id.run do
  let mut m := 2288 * (13*16*11*8*13*8*11*16)^9
  let mut d := 205+286*z
  let mut g := 0
  for i in [:72] do
    if i == 64 then g := Nat.gcd 2288 (quad d)
    let a := letter i
    let h := d+letter (i+1)
    if h%a != 0 then return (g,i+1,0)
    let q := h/a
    if q%2 == 0 || q%11 == 0 || q%13 == 0 then return (g,i+1,Nat.gcd 286 q)
    m := m/a
    d := d*q%m
  return (g,73,1)

-- Evaluate the quadratic even on a failed continuation. Here u/v is
-- the local rational with v prime to p. A nonexact division of the
-- whole numerator forces negative valuation permanently.
def part (z p : Nat) : Nat := Id.run do
  let factor := fun a : Nat => if a%p == 0 then a else 1
  let target := if p == 2 then 16 else p
  let mut m := target
  for i in [:72] do m := m*factor (letter i)
  let mut u := (205+286*z)%m
  let mut v := 1
  for i in [:72] do
    let a := letter i
    let c := factor a
    let t := u*(u+letter (i+1)*v)
    if t%c != 0 then return 1
    m := m/c
    u := t/c%m
    v := v*v*(a/c)%m
  return Nat.gcd target ((u+224*v)^2+143*v^2)

def ninth (z : Nat) := part z 2 * part z 11 * part z 13

theorem sieve_sizes : 11^8 = 214358881 ∧ 11^4 = 14641 ∧
    10^38 / (11^8*13^16) < 2^40 ∧
    10^38 + 2*(11^8*13^16) < 2^128 ∧
    16*11^17 < 2^64 ∧ 2*(11^8)^2 < 2^64 ∧
    13^17 < 2^63 ∧ 2^40*11^4 + 11^8 < 2^64 := by decide +kernel

def eight : List Nat := [
  736986124252773359536260150589877443,
  5493679919465845739193228980775290603,
  17194224967565453232536265086616272139,
  28259254589399154042991031199236320451,
  52447090437004999029310962002950551066,
  61574759787239690617856801650501543659,
  75012275407244732464755023057498535066,
  99175679879643136993493709267588134435]

-- Compute the gcd with the reduced numerator of D_(i+8)+a_(i+1),
-- even when another prime already failed.
def lossAt (z i : Nat) : Nat := Id.run do
  let a := letter i
  let p := if a%2 == 0 then 2 else a
  let factor := fun b : Nat => if b%p == 0 then b else 1
  let mut m := a
  for j in [:i+8] do m := m*factor (letter j)
  let mut u := (205+286*z)%m
  let mut v := 1
  for j in [:i+8] do
    let d := letter j
    let c := factor d
    let t := u*(u+letter (j+1)*v)
    if t%c != 0 then return 1
    m := m/c
    u := t/c%m
    v := v*v*(d/c)%m
  return Nat.gcd a (u+letter (i+1)*v)

-- G_8 = 2288 forces genuine steps through 64, excluding indices < 56
-- by the genuine gcd lemma. Check the first divisibility from 56 on.
def firstFrom56 (z : Nat) : Nat := Id.run do
  for i in [56:61] do
    if lossAt z i == 1 then return i
  return 61

set_option maxHeartbeats 20000000 in
theorem eight_replay :
    eight.length = 8 ∧ eight.eraseDups.length = 8 ∧
    eight.all (fun z => decide (z ≤ 10^38)) = true ∧
    (eight.map replay).map (fun r => (r.1,r.2.1)) =
      [(2288,68),(2288,66),(2288,66),(2288,66),
       (2288,66),(2288,66),(2288,66),(2288,68)] ∧
    ((eight.map replay).filter (fun r => r.2.1 == 68)).map (fun r => r.2.2) = [2,22] ∧
    eight.map ninth = [1,1,1,1,1,13,1,1] ∧
    eight.map firstFrom56 = [60,60,59,59,59,59,60,60] := by
  decide +kernel

end ReturnGcd
