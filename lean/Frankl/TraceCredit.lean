import Std

namespace TraceCredit

-- A counts low X members, N counts w without p.
theorem manyLow (A N r l a b δ : Nat)
    (size : 5 + 4*l ≤ 2*(a+b)) (excess : a+b+δ+2 ≤ r)
    (many : 2*r ≤ A+2*l) (lo : 3*A+2*r ≤ N+δ+2*b+1)
    (hi : N+4+4*l ≤ 4*r+b) : False := by omega

theorem fewLow (A N r l a b δ q : Nat)
    (size : 5 + 4*l ≤ 2*(a+b)) (excess : a+b+δ+2 ≤ r)
    (high : a ≤ l) (supply : r ≤ A+a)
    (slots : q+1+l+b ≤ r+a) (lo : 3*A+8*r ≤ 2*(N+δ+1)+8*b)
    (hi : N ≤ 4*q+a) : False := by omega

-- m is the trace intersection size, i and f are high and low hits.
theorem repeated (A B N r lx ly a b δ g uy q c d i f m : Nat)
    (gmin : 3 ≤ g) (size : max lx ly = r)
    (split : c+d+2 = b) (high : a ≤ lx) (ylow : b+1 ≤ ly)
    (excess : a+b+δ+2 ≤ r) (dup : m ≤ a)
    (credit : 2*a+A ≤ 4*i+3*f+m)
    (x : g+uy ≤ A+2+a) (y : g+lx+q+d ≤ B+1+b)
    (lo : 3*B+3*f+ly ≤ N+δ+b)
    (hi : N+6+2*c+4*i+ly ≤ 2*g+3*q+4*a+uy) :
    lx = r ∧ ly < r ∧ 2*g+2*r+2*ly ≤ m+2*a+1+b ∧
    r < m+a ∧ 17 ≤ m ∧ 21 ≤ r := by omega

-- Once R=L, L is a repeated trace hit by p.
theorem overlap (A B N r ly a b δ g uy q c d i f j m : Nat)
    (gmin : 3 ≤ g) (split : c+d+2 = b) (ylow : b+1 ≤ ly)
    (excess : a+b+δ+2 ≤ r) (dup : m ≤ A) (hits : i+m ≤ a+j)
    (top : 1 ≤ j) (subset : j ≤ f)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m)
    (x : g+uy ≤ A+2+a) (y : g+r+q+d ≤ B+1+b)
    (lo : 3*B+3*f+ly ≤ N+δ+b)
    (hi : N+6+2*c+4*i+ly ≤ 2*g+3*q+4*a+uy) :
    17+f+2*j ≤ m ∧ 38 ≤ a ∧ 42 ≤ r := by omega

-- Audit: the numerical hypotheses alone permit equality at 42.
-- These examples instantiate the implications, not a set family.
example : 42 = 42 ∧ 3 < 42 ∧ 2*3+2*42+2*3 ≤ 20+2*38+1+2 ∧
    42 < 20+38 ∧ 17 ≤ 20 ∧ 21 ≤ 42 := by
  apply repeated 20 42 130 42 42 3 38 2 0 3 57 0 0 0 19 1 20 <;> decide

example : 17+1+2*1 ≤ 20 ∧ 38 ≤ 38 ∧ 42 ≤ 42 := by
  apply overlap 20 42 130 42 3 38 2 0 3 57 0 0 0 19 1 1 20 <;> decide

end TraceCredit
