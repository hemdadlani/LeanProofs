import Std

/- Finite certificates for Fourier13.md. The inverse values are witnesses:
   the kernel evaluates the forward polynomials and the derivative products.
   No analytic Fourier estimate is assumed or formalized in this file. -/
namespace Fourier13

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def M := 2197
def e (j : Nat) := if j == 0 then 16 else 8
def unitInv (a : Nat) := if a == 8 then 824 else if a == 16 then 412 else 799
theorem inverses : ∀ a ∈ [8,11,16], a*unitInv a%M = 1 := by decide +kernel

def step (a b : Nat) (v : Nat × Nat) :=
  (v.1*(v.1+b)*unitInv a%M, v.2*(2*v.1+b)*unitInv a%M)

-- H_j(z) and H'_j(z). Index j is 0 at the first 13 and 1 at the second.
def H (j z : Nat) : Nat × Nat :=
  let a := e j
  let b := e (1-j)
  let x := (z*(13*z+M-a)%M, (26*z+M-a)%M)
  let y := step b 13 (step 11 b (step a 11 x))
  ((y.1+b)%M, y.2)

def root (j b : Nat) := (#[10,11,6,10] : Array Nat)[2*j+b]!

theorem simple : ∀ j : Fin 2, ∀ z : Fin 13,
    ((H j z).1%13 = 0 ↔ z.val = root j 0 ∨ z.val = root j 1) ∧
    ((H j z).1%13 = 0 → (H j z).2%13 ≠ 0) := by decide +kernel

-- For each pair of branches and t = 0,1,2, give both inverse values.
-- b is the outer branch, c is the inner branch.
def inner (k c t : Nat) :=
  (#[283,829,23,1545,661,1129,253,227,201,582,946,1310] :
    Array Nat)[6*k+3*c+t]!
def outer (j b c t : Nat) :=
  (#[1700,686,1869,297,1311,128,166,1180,2194,479,1662,648,
     1683,669,1852,335,1349,166,1826,643,1657,530,1713,699] :
    Array Nat)[12*j+6*c+3*b+t]!

theorem preimages : ∀ j b c : Fin 2, ∀ t : Fin 3,
    let k := 1-j.val
    let y := inner k c t
    let x := outer j b c t
    y%13 = root k c ∧ x%13 = root j b ∧
    (H k y).1 = 13*t.val ∧ (H j x).1 = 13*y%M := by decide +kernel

-- Reciprocal of the derivative divided by 13^2.
def denom (j b c t : Nat) :=
  (H j (outer j b c t)).2 * (H (1-j) (inner (1-j) c t)).2 % M

def offset (j b d : Nat) :=
  (#[1845,963,79,1338,1078,430,1808,1247] : Array Nat)[4*j+2*b+d]!
def slope (j b d : Nat) :=
  (#[12,1,1,12,9,4,4,9] : Array Nat)[4*j+2*b+d]!

theorem separation : ∀ j b d : Fin 2, ∀ t : Fin 3,
    let r := offset j b d + 169*slope j b d*t.val
    slope j b d % 13 ≠ 0 ∧ denom j b 0 t % 13 ≠ 0 ∧
    denom j d 1 t % 13 ≠ 0 ∧ r * denom j b 0 t % M = denom j d 1 t := by
  decide +kernel

-- At frequency 0 mod 13 in the 64th binomial expansion we retain
-- the five indices congruent to 32 mod 13.
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def coeff (k : Nat) := fact 64 / (fact k * fact (64-k))
def numerator := 13 * (([6,19,32,45,58] : List Nat).map coeff).sum

theorem moment :
    (List.range 65).filter (fun k => k%13 == 32%13) = [6,19,32,45,58] ∧
    numerator = 24050830665469201230 ∧
    500*13*numerator^6 < 499*(2^65)^6 := by decide +kernel

theorem constants : 13*6000^9*6^576 < 7^576 ∧
    13 < 2^1152 ∧ 2*(7*13)^2 < (2*6*11)^2 := by decide +kernel

theorem exponent : 2^877 < 13^237 ∧
    (1152*237-877)*100000 < 26961*1151*877 := by decide +kernel

-- The finite corollary uses the five candidates from Polynomial.md.
-- Retain one full period's worth of spare precision through index 59.
def letter (i : Nat) := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!
def firstMiss (z : Nat) : Nat := Id.run do
  let mut m := (13*16*11*8*13*8*11*16)^9
  let mut x := 205+286*z
  for i in [:59] do
    let h := x+letter (i+1)
    let a := letter i
    if h%a != 0 then return i+1
    m := m/a
    x := x*(h/a)%m
    if x%2==0 || x%11==0 || x%13==0 then return i+1
  return 60

def candidates := [64783979283151853364488527573539,71405136627408122614097070222010,
  148540241275643918594474820575458,224874656402047427787959093647418,
  466899923103713897120943193758059]
theorem misses : candidates.map firstMiss = [57,54,54,58,58] := by decide +kernel

end Fourier13
