import Std

/-!
Arithmetic in EightExterior.md and LowTraces.md. All weights are multiplied
by six, with a = 6k. The classification of traces, the incidence counts and
the exhaustive search bounds are hypotheses supplied by the manuscripts.
-/

namespace EightExterior

-- A trace family contains the full triple, m singleton traces and q pairs.
-- A pair is forced by each pair of singletons.
structure Counts (m q : Int) : Prop where
  singles : 0 ≤ m ∧ m ≤ 3
  pairs : 0 ≤ q ∧ q ≤ 3
  two : m = 2 → 1 ≤ q
  three : m = 3 → q = 3

-- Empty trace absent. The four conclusions control outside fibres and
-- inside fibres at sizes ≥ 3, 2, 1 and 0 respectively.
theorem absent (m q n d : Int) (h : Counts m q)
    (hn : n = 1+m+q) (hd : d = 3-m+q) :
    3*n ≤ 7*d ∧ (m ≤ 1 → n ≤ d) ∧ (m = 0 → 3*n ≤ 2*d) ∧
    (m = 0 → q = 0 → 8*n ≤ 3*d) := by
  obtain ⟨_, _, _, _⟩ := h
  omega

-- At the smallest scale a = 28 these bounds already pay the entire
-- inside contribution without an empty trace. Larger a can only help.
theorem absent_weight (m q n d a : Int) (h : Counts m q)
    (hn : n = 1+m+q) (hd : d = 3-m+q) (ha : 28 ≤ a) :
    12*n ≤ a*d ∧ (m ≤ 1 → 24*n ≤ a*d) ∧
    (m = 0 → 36*n ≤ a*d) ∧ (m = 0 → q = 0 → 48*n ≤ a*d) := by
  obtain ⟨h3,h2,h1,h0⟩ := absent m q n d h hn hd
  have hmin := Int.mul_le_mul_of_nonneg_right ha (show 0 ≤ d by
    obtain ⟨_, _, _, _⟩ := h
    omega)
  have hn' : 0 ≤ n := by
    obtain ⟨_, _, _, _⟩ := h
    omega
  omega

-- Empty trace present. The five rows correspond to sizes 3 through 7.
theorem present (m q n d a : Int) (h : Counts m q)
    (hn : n = 2+m+q) (hd : d = q-m) (ha : 28 ≤ a) :
    12*n-a*d ≤ max 96 (60+a) ∧
    -(a*d) ≤ a ∧
    -12*n-a*d ≤ a-36 ∧
    -24*n-a*d ≤ a-72 ∧
    -36*n-a*d ≤ max (-72) (a-108) := by
  obtain ⟨_, _, _, _⟩ := h
  by_cases sign : 0 ≤ d
  · have hprod := Int.mul_nonneg (show 0 ≤ a by omega) sign
    omega
  · have hneg : d = -1 := by omega
    rw [hneg, Int.mul_neg, Int.mul_one]
    omega

theorem top_excess : ∀ s : Fin 9,
    2 + s.val ≤ 6 + s.val * (s.val-1) * (s.val-2) / 6 := by decide +kernel

-- On a nonempty outside part, x and d sum the sizes of R and
-- the margins 2|T|-3 over the same n members.
theorem outside (n x d a : Int) (ha : 0 ≤ a)
    (hx : 112*n-a*n ≤ 28*x) (hd : 3*n ≤ 7*d) :
    48*n-12*x-a*d ≤ 0 := by
  have h := Int.mul_le_mul_of_nonneg_left hd ha
  rw [← Int.mul_assoc, Int.mul_comm a 3, Int.mul_assoc,
      ← Int.mul_assoc a 7, Int.mul_comm a 7, Int.mul_assoc] at h
  omega

-- The incidence bound used by the high-mean search.
theorem six_subsets (u w : Int) (hw : 0 ≤ w)
    (h : 3*u ≤ 5*(7-w)+7*w) : u ≤ 11+w := by omega

theorem prune (t u v w p : Int)
    (incidence : 4*u ≤ 7*(8-p)+11*p+2*w)
    (needed : 48*t+14*u-4*v-22*w-36*p ≥ 210) :
    196-22*p-15*w-4*v ≥ 210-48*t := by omega

-- Combine the three mean thresholds with the necessary inequalities
-- from Lemma 1, scaled by six. X is the sum of trace sizes
-- in a minimum-mean family. The no-outside case may use n = 1, X = 3.
theorem contradiction (n X t u v w p : Int)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (floorMean : 2*n ≤ X)
    (high : 3*n ≤ X → 420 ≤ 96*t+28*u-8*v-44*w-72*p)
    (middle : 73*n ≤ 28*X → 453 ≤ 99*t+39*u+3*v-33*w-69*p)
    (low : 2*n ≤ X → 504 ≤ 116*t+56*u+20*v-16*w-52*p)
    (searchHigh : 48*t+14*u-4*v-22*w-36*p < 210)
    (searchMiddle : X < 3*n → t ≤ 2 ∧ u ≤ 6 ∧ v ≤ 4)
    (searchLow : 28*X < 73*n → u ≤ 2 ∧ v ≤ 1) : False := by
  omega

end EightExterior
