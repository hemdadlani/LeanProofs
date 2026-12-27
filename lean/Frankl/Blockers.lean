import Std

namespace FranklBlockers

-- Y has a member in D outside the projected X layer.
theorem unblockedSource (g t ux uy y : Nat)
    (bound : g+ux+uy ≤ t+2) (size : y+uy = t)
    (covered : y+3 ≤ g+ux) : False := by omega

-- Add one X copy missing all peaks and delete a Q triple.
theorem replace (k peak otherW ordinary : Nat)
    (high : peak+3 ≤ k+2) (low : otherW+3 ≤ k+1+1)
    (slack : ordinary+3 ≤ k+1) :
    peak+1 ≤ k ∧ otherW+1 ≤ k ∧ ordinary+1 ≤ k := by omega

-- Delete Q and a minimal blocker containing w, then balance Y if necessary.
theorem pair (k peakHit otherW ordinary : Nat)
    (hit : peakHit+5 ≤ k+2) (gap : otherW+3 ≤ k)
    (slack : ordinary+3 ≤ k) :
    peakHit+3 ≤ k ∧ otherW+3 ≤ k ∧ ordinary+3 ≤ k := by omega

-- At least four members of C outside D.
theorem many (g pos neg count : Nat)
    (lower : 6 ≤ pos) (gap : pos ≤ neg+1)
    (cap : neg ≤ 4*count) (distinct : 3+2+count ≤ g) :
    7 ≤ g := by omega

-- The trace inequality with the new copies. e records whether B is outside Y.
theorem revisedTrace (A B N r ly a b δ g uy q c d i f j m e : Nat)
    (split : c+d+2 = b)
    (excess : a+b+δ+2 ≤ r)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m)
    (x : g+uy ≤ A+2+a) (y : g+r+q+d+2 ≤ B+1+b)
    (lo : 3*B+3*f+ly+5 ≤ N+δ+b)
    (hi : N+6+2*c+4*i+ly+8+3*e ≤ 2*g+3*q+4*a+uy) :
    2*g+2*r+2*ly+d+f+2*j+3*e+18 ≤ m+2*a+b := by omega

theorem overlap (A r ly a b g i f j m e : Nat)
    (gmin : 7 ≤ g) (blockers : 3 ≤ b+e) (ylow : b+1 ≤ ly)
    (excess : a+b+2 ≤ r) (high : 2 ≤ b)
    (dup : m ≤ A) (hits : i+m ≤ a+j)
    (top : 1 ≤ j) (subset : j ≤ f)
    (credit : 2*a+A+f+2*j ≤ 4*i+3*f+m)
    (trace : 2*g+2*r+2*ly+f+2*j+3*e+18 ≤ m+2*a+b) :
    47+f+2*j ≤ m ∧ 98 ≤ a ∧ 102 ≤ r := by omega

end FranklBlockers
