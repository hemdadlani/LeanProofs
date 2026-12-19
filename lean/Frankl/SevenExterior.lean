import Std

/- Arithmetic for SevenExterior.md. The fiber decomposition and the
   Frankl-complete configuration theorems are inputs to the argument. -/
namespace SevenExterior

-- m singleton traces and q pair traces, plus the full triple and
-- possibly the empty trace. Union closure gives q ≥ choose(m,2).
theorem trace_bounds (m q : Int) (hm : 0 ≤ m ∧ m ≤ 3) (hq : 0 ≤ q ∧ q ≤ 3)
    (two : m = 2 → 1 ≤ q) (three : m = 3 → 3 ≤ q) :
    3 * (1+m+q) ≤ 7 * (3-m+q) ∧
    (2+m+q) - 7 * (q-m) ≤ 12 ∧
    -(2+m+q) - 7 * (q-m) ≤ 4 ∧
    -3*(2+m+q) - 7 * (q-m) ≤ -2 ∧
    -5*(2+m+q) - 7 * (q-m) ≤ -8 := by omega

-- A seven-point top supplies five units of excess over size two.
theorem top_excess : ∀ s : Fin 8,
    2 + s.val ≤ 5 + s.val * (s.val-1) * (s.val-2) / 6 := by decide +kernel

theorem outside (n x d : Int) (hx : 2*n ≤ x) (hd : 3*n ≤ 7*d) :
    7*n - 2*x - 7*d ≤ 0 := by omega

-- The last hypothesis follows by taking complements. Three disjoint
-- pairs leave just one free point when no singleton is available.
theorem budget (t u v w total : Int) (hw : 0 ≤ w) (ht : t ≤ 3)
    (four : 3*u ≤ 21+3*v) (five : 2*v ≤ 7+5*w)
    (pairs : w = 0 → v = 3 → u ≤ 3)
    (upper : total ≤ 14+12*t+4*u-2*v-8*w-56) :
    total < 7+7*3 := by omega

end SevenExterior
