import Std

/- Second sieve for the first six periods of W. Uses fewer binary digits
   than sixBlocks.cjs, integer buckets, and an 11^8 test. -/
namespace SixBlocks

def w : Array Nat := #[8,11,16,13,16,11,8,13]
def A (i : Nat) := w[i%8]!
def X := 10^29
def sole := 28884359134893534944640755037

-- Full prescribed raw remainders, with coprimality checked at every step.
def follows (start n : Nat) : Bool := Id.run do
  if start ≤ 12 || start%2 != 1 then return false
  let base := 16*11*13
  let mut m := base^(n+1)
  let mut d := start
  for i in [:n] do
    let a := A i
    let b := A (i+1)
    if m%(2*a*b) != 0 || b >= 2*a || (d+b)%(2*a) != a then return false
    let q := (d+b)/a
    if Nat.gcd (d*q) b != 1 then return false
    m := m/base
    d := d*q%m
  return true

theorem example_checked : follows sole 48 = true ∧ follows sole 49 = false := by
  native_decide

def P := 2^47
def B := 11^6
def Q := 13^12
def L := B*Q
def stride := 2^32
def buckets := 2^15
def i11 := 38382951369635
def i13 := 119085567069893
def iQ := 621063
def iL := 89030156466921

theorem constants : (11*i11)%P = 1 ∧ (13*i13)%P = 1 ∧
    (Q*iQ)%B = 1 ∧ (L*iL)%P = 1 ∧ X/L < stride ∧
    stride*buckets = P ∧ L < X ∧ X < L*P := by decide +kernel

-- Advance pairs on the binary side with a fixed working modulus.
-- Precision losses are accounted for by the list of lifting depths.
def evenPass (x j : Nat) : Bool := Id.run do
  let mut d := x
  for i in [:j] do
    let a := A (2*i)
    let b := A (2*i+1)
    let c := A (2*i+2)
    let y := d*((d+b)/a)%P
    let u := if b == 11 then i11 else i13
    d := y*(y+c)%P*u%P
  return (d+A (2*j+1))%(2*A (2*j)) == A (2*j)

def evens : Array Nat := Id.run do
  let mut m := 16
  let mut xs := #[13]
  for j in [1:18] do
    let r := A (2*j)/2
    let mut ys := #[]
    for x in xs do
      for z in [:r] do
        let y := x+z*m
        if evenPass y j then ys := ys.push y
    m := m*r
    xs := ys
  if m != P then return #[]
  return xs

-- Track each local denominator as x/y. Never invert a unit during the
-- odd-prime test. At each division by p discard one digit.
def oddPass (d p m0 n : Nat) : Bool := Id.run do
  let mut m := m0
  let mut x := d
  let mut y := 1
  for i in [:n] do
    let a := A i
    let z := x+A (i+1)*y
    if a == p then
      if z%p != 0 then return false
      m := m/p
      if m == 1 then return true
      x := x*(z/p)%m
      y := y*y%m
    else
      x := x*z%m
      y := y*y*a%m
  return true

def odds (p digits : Nat) : Array Nat := Id.run do
  let mut xs := #[0]
  let mut m := 1
  for j in [:digits] do
    let n := 4*j + (if p == 11 then 2 else 4)
    let mut ys := #[]
    for x in xs do
      for r in [:p] do
        let z := x+m*r
        if oddPass z p (m*p) n then ys := ys.push z
    xs := ys
    m := m*p
  return xs

def search : Nat × Nat × Nat × Nat × Nat × Nat × List Nat := Id.run do
  let ev := evens
  let mut bins : Array (List Nat) := Array.replicate buckets []
  for x in ev do
    let r := x*iL%P
    let i := r/stride
    bins := bins.set! i (r :: bins[i]!)
  let xs := odds 11 6
  let ys := odds 13 12
  let us := odds 11 8
  let more := Std.HashSet.ofList us.toList
  let mut count := 0
  let mut left := 0
  let mut hits := []
  for y in ys do
    for x in xs do
      let z := y+Q*((x+B-y%B)*iQ%B)
      let start := z*iL%P
      let bin := start/stride
      for off in [:2] do
        for r in bins[(bin+off)%buckets]! do
          let t := (P+r-start)%P
          let d := z+t*L
          if d > X || d ≤ 12 then continue
          count := count+1
          if !more.contains (d%214358881) then continue
          left := left+1
          if follows d 48 then hits := d::hits
  return (ev.size,xs.size,ys.size,us.size,count,left,hits)

theorem finite_search : search =
    (131072,256,4096,2048,2365855,155873,[sole]) := by native_decide

-- A second, recursive check for the survivor. Remaining modulus
-- contains 48 so the final residue determines the next raw numerator.
def trace : Nat → Nat → Nat → Nat → Bool
  | 0, _, d, _ => d%48 == 21
  | k+1, i, d, m =>
    let a := A i
    let b := A (i+1)
    let mm := m/a
    let q := (d+b)/a
    m%(2*a*b) == 0 && mm%48 == 0 && (d+b)%(2*a) == a &&
      Nat.gcd (d*q) b == 1 && trace k (i+1) (d*q%mm) mm

set_option maxRecDepth 8192 in
theorem survivor_residue : trace 48 0 sole (48*2288^49) = true := by decide +kernel


-- Actual (unbounded) integers. The choice is the least odd q with a*q ≥ d.
def greedy (a d q : Nat) : Prop :=
  q%2 = 1 ∧ d ≤ a*q ∧ ∀ r, r%2 = 1 → d ≤ a*r → q ≤ r

-- The next two subtractions are 1/q and 1/u, in that order.
def exitAtUnit (d : Nat) : Prop :=
  ∃ q u, greedy 8 d q ∧ u%2 = 1 ∧ q < u ∧ (8*q-d)*u = d*q

def actual : Nat → Nat → Nat → Prop
  | 0, _, d => exitAtUnit d
  | n+1, i, d =>
    ∃ q, greedy (A i) d q ∧ A i*q = d + A (i+1) ∧
      Nat.gcd (d*q) (A (i+1)) = 1 ∧ actual n (i+1) (d*q)

theorem exit_of_residue {d : Nat} (hd : d%48 = 21) : exitAtUnit d := by
  let k := d/48
  have h : d = 48*k+21 := by unfold k; omega
  refine ⟨6*k+3, d*(2*k+1), ?_, ?_, ?_, ?_⟩
  · refine ⟨by omega, by omega, ?_⟩
    intro r hr fits
    omega
  · rw [Nat.mul_mod, show d%2 = 1 by omega, show (2*k+1)%2 = 1 by omega]
  · have aux := Nat.mul_le_mul_left d (show 1 ≤ 2*k+1 by omega)
    omega
  · rw [show 8*(6*k+3)-d = 3 by omega]
    grind

theorem no_cancel {q s : Nat} (odd : q%2 = 1) :
    13*q*q+33 ≠ 24*(q+s) := by
  have h : q*q%8 = 1 := by
    rw [Nat.mul_mod]
    have : q%8 = 1 ∨ q%8 = 3 ∨ q%8 = 5 ∨ q%8 = 7 := by omega
    rcases this with h|h|h|h <;> rw [h] <;> decide
  rw [Nat.mul_assoc]
  omega

theorem sizes (i : Nat) : 0 < A i ∧ A (i+1) < 2*A i := by
  have f : ∀ j : Fin 8, 0 < A j ∧ A (j.val+1) < 2*A j := by decide +kernel
  have h := f ⟨i%8, by omega⟩
  simp only [A, Nat.mod_mod] at h ⊢
  rwa [show (i%8+1)%8 = (i+1)%8 by omega] at h

theorem odd_quotient {a x : Nat} (ha : 0 < a) (r : x%(2*a) = a) :
    a*(x/a) = x ∧ (x/a)%2 = 1 := by
  have ax : a ∣ x := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd x (Nat.dvd_mul_left a 2), r, Nat.mod_self]
  have e := Nat.mul_div_cancel' ax
  refine ⟨e, Nat.eq_of_mul_eq_mul_left ha ?_⟩
  rw [← Nat.mul_mod_mul_left, e, Nat.mul_comm a 2, r, Nat.mul_one]

theorem reduce_mod {x y m k : Nat} (eq : x%m = y%m) (dv : k ∣ m) :
    x%k = y%k := by
  rw [← Nat.mod_mod_of_dvd x dv, ← Nat.mod_mod_of_dvd y dv, eq]

theorem bridge {k i x m d : Nat} (ok : trace k i x m = true) (eq : d%m = x%m)
    (dm : 48 ∣ m) : actual k i d := by
  induction k generalizing i x m d with
  | zero =>
    simp only [trace, beq_iff_eq] at ok
    exact exit_of_residue ((reduce_mod eq dm).trans ok)
  | succ k ih =>
    simp only [trace, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨fac, rest⟩, rx⟩, gx⟩, tn⟩ := ok
    let a := A i
    let b := A (i+1)
    have ha : 0 < a := (sizes i).1
    have ab : b < 2*a := (sizes i).2
    have div : 2*a*b ∣ m := Nat.dvd_of_mod_eq_zero fac
    have da := Nat.dvd_trans (Nat.dvd_mul_right (2*a) b) div
    have am := Nat.dvd_trans (Nat.dvd_mul_left a 2) da
    have add : (d+b)%m = (x+b)%m := by rw [Nat.add_mod, eq, ← Nat.add_mod]
    have rd := (reduce_mod add da).trans rx
    obtain ⟨ed, od⟩ := odd_quotient ha rd
    have ex := (odd_quotient ha rx).1
    let q := (d+b)/a
    let u := (x+b)/a
    have qe : q%(m/a) = u%(m/a) := by
      apply Nat.eq_of_mul_eq_mul_left ha
      unfold q u
      rw [← Nat.mul_mod_mul_left, ← Nat.mul_mod_mul_left, Nat.mul_div_cancel' am, ed, ex]
      exact add
    have prod : d*q%(m/a) = x*u%(m/a) := by
      have mm : m/a ∣ m := by
        exact ⟨a, (Nat.mul_div_cancel' am).symm.trans (Nat.mul_comm _ _)⟩
      rw [Nat.mul_mod, qe, reduce_mod eq mm, ← Nat.mul_mod]
    refine ⟨q, ⟨od, ?_, ?_⟩, ed, ?_, ?_⟩
    · exact ed.symm ▸ Nat.le_add_right d b
    · intro r rOdd fits
      by_cases good : q ≤ r
      · exact good
      change d ≤ a*r at fits
      have gap : r+2 ≤ q := by unfold q; omega
      have le := Nat.mul_le_mul_left a gap
      unfold q at le
      rw [Nat.mul_add, ed, Nat.mul_comm a 2] at le
      omega
    · have bm : b ∣ m/a := by
        apply (Nat.dvd_div_iff_mul_dvd am).mpr
        rw [Nat.mul_assoc] at div
        exact Nat.dvd_trans (Nat.dvd_mul_left (a*b) 2) div
      change Nat.gcd (x*u) b = 1 at gx
      change Nat.gcd (d*q) b = 1
      rw [Nat.gcd_comm, Nat.gcd_rec, reduce_mod prod bm, ← Nat.gcd_rec, Nat.gcd_comm, gx]
    · exact ih tn (prod.trans (Nat.mod_mod _ _).symm) (Nat.dvd_of_mod_eq_zero rest)

theorem survivor_terminates : actual 48 0 sole :=
  bridge survivor_residue rfl (Nat.dvd_mul_right _ _)

end SixBlocks
