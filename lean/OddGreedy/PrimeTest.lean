import Std

/- Kernel proofs for the rational continuation test in PrimeTest.md.
   These do not assume the existence of a nonterminating greedy orbit. -/
namespace PrimeTest

-- Once 16*11*13 divides M, every W coefficient divides it.
def settled (N M : Nat) : Prop := Nat.Coprime N M ∧ 2288 ∣ M

theorem nextStep {N M a b : Nat} (S : settled N M)
    (ha : a ∣ 2288) (hb : b ∣ 2288) :
    let U := N+b*M
    let V := a*M
    U.Coprime V ∧ U.Coprime N ∧ U.Coprime 2288 ∧ settled (N*U) (M*V) := by
  obtain ⟨nm,d⟩ := S
  have u : Nat.Coprime (N+b*M) M := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_add_mul_right_right]
    exact nm.symm
  have un : Nat.Coprime (N+b*M) N := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.add_comm, Nat.gcd_add_self_left]
    exact ((Nat.Coprime.coprime_dvd_right (Nat.dvd_trans hb d) nm).mul_right nm).symm
  have all := Nat.Coprime.coprime_dvd_right d u
  have uv := (Nat.Coprime.coprime_dvd_right ha all).mul_right u
  have nv := (Nat.Coprime.coprime_dvd_right (Nat.dvd_trans ha d) nm).mul_right nm
  exact ⟨uv,un,all,(nm.mul_right nv).mul_left (u.mul_right uv),
    Nat.dvd_trans d (Nat.dvd_mul_right _ _)⟩

-- Pairwise coprimality and perpetual exclusion of the three small primes.
theorem permanent {N M a : Nat → Nat} (init : settled (N 0) (M 0))
    (ha : ∀ i, a i ∣ 2288)
    (hn : ∀ i, N (i+1) = N i * (N i + a (i+1)*M i))
    (hm : ∀ i, M (i+1) = M i * (a i * M i)) :
    let U := fun i => N i + a (i+1)*M i
    ∀ j, settled (N j) (M j) ∧ Nat.Coprime (U j) 2288 ∧
      Nat.Coprime (U j) (a j * M j) ∧ ∀ i, i < j → Nat.Coprime (U j) (U i) := by
  intro U
  have S : ∀ j, settled (N j) (M j) := by
    intro j
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [hn,hm]
      exact (nextStep ih (ha j) (ha (j+1))).2.2.2
  have divides : ∀ j i, i < j → U i ∣ N j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro i hij
      rw [hn]
      by_cases h : i = j
      · subst i
        exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_trans (ih i (by omega)) (Nat.dvd_mul_right _ _)
  intro j
  have h := nextStep (S j) (ha j) (ha (j+1))
  exact ⟨S j,h.2.2.1,h.1,fun i hij =>
    Nat.Coprime.coprime_dvd_right (divides j i hij) h.2.1⟩

-- The discrete step in the reciprocal-series criterion. R and R' are
-- integer scaled tails. B includes the accumulated cancellation factor.
theorem pin {U s N t c B R R' : Int}
    (us : U*s = N+t)
    (recurrence : U*R = B*N*c + R')
    (low : -U < B*t*c-R') (high : B*t*c-R' < U) :
    R = B*s*c ∧ R' = B*t*c := by
  have eq : U*(B*s*c-R) = B*t*c-R' := by
    calc
      _ = B*(U*s)*c - U*R := by grind
      _ = _ := by rw [us,recurrence]; grind
  have up : 0 < U := by omega
  have small : B*s*c-R = 0 := by
    by_cases h : 1 ≤ B*s*c-R
    · have z := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt up)
      rw [eq] at z
      omega
    by_cases k : B*s*c-R ≤ -1
    · have z := Int.mul_le_mul_of_nonneg_left k (Int.le_of_lt up)
      rw [eq] at z
      omega
    omega
  rw [small, Int.mul_zero] at eq
  omega

-- The parameter t is b*M. An eligible prime dividing a U can occur
-- only on the first step whose output numerator N is zero modulo p.
theorem firstVisit {p j : Nat} {N U h s t : Nat → Nat}
    (den : ∀ i, Nat.Coprime p (h i))
    (unit : ∀ i, ¬p ∣ t i)
    (step : ∀ i, h i * N (i+1) = N i * U i)
    (label : ∀ i, s i * U i = N i + t i)
    (hit : p ∣ U j) :
    p ∣ N (j+1) ∧ ∀ i, i ≤ j → ¬p ∣ N i := by
  have next : ∀ i, p ∣ N i → p ∣ N (i+1) := by
    intro i hi
    apply (den i).dvd_of_dvd_mul_left
    rw [step]
    exact Nat.dvd_trans hi (Nat.dvd_mul_right _ _)
  constructor
  · apply (den j).dvd_of_dvd_mul_left
    rw [step]
    exact Nat.dvd_trans hit (Nat.dvd_mul_left _ _)
  · intro i le divides
    have dj : p ∣ N j := by
      clear hit
      induction le with
      | refl => exact divides
      | step _ ih => exact next _ ih
    apply unit j
    apply (Nat.dvd_add_iff_right dj).mpr
    rw [← label]
    exact Nat.dvd_trans hit (Nat.dvd_mul_left _ _)

-- Finite S-free prefix and entry into the settled regime.
-- Work modulo enough digits for the nine integral steps. After that
-- retain the last integer D modulo 2^4 * 11 * 13.
def w : Array Nat := #[8,11,16,13,16,11,8,13]
def checkpoint : Nat → Nat → Nat → Nat → Bool
  | 0, _, d, m =>
      m%2288 == 0 && d%16 == 11 && d%11 == 7 && d%13 == 8
  | n+1, i, d, m =>
      let a := w[i%8]!
      let b := w[(i+1)%8]!
      let q := (d+b)/a
      (m%(a*2288) == 0 && (d+b)%(2*a) == a &&
       Nat.gcd q 286 == 1 && Nat.gcd d 286 == 1) &&
       checkpoint n (i+1) (d*q%(m/a)) (m/a)

theorem example_checked :
    checkpoint 9 0 509697255773 (2288^10) = true := by decide +kernel

end PrimeTest
