import Std

namespace WeightedProof

-- A common point of X outside M cannot occur throughout Y ∩ D.
theorem missed (A B N r l a b δ g u q : Nat)
    (supply : 2*g + 2*r + 2*l ≤ A + 2*a + 1 + b)
    (low : b+1 ≤ l) (gap : a+b+δ+2 ≤ r)
    (slots : g+u ≤ A+a+2)
    (opposite : g+r+q ≤ B+1+b)
    (lo : 3*A+3*B+7 ≤ N+δ+3*g)
    (hi : N+6 ≤ 2*g+3*q+u+b) : False := by omega

-- Each new hit improves the B bound by one and the N bound by one.
theorem cap (A B N r l a b δ g u q c₀ d i i' f c x y z ρ D : Nat)
    (split : c₀+d+2 = b) (gap : a+b+δ+2 ≤ r)
    (slots : g+u+ρ = A+a+2)
    (opposite : g+r+q+d+x+i'+ρ ≤ B+1+b)
    (lo : 3*B+3*f+l+5 ≤ N+δ+b)
    (hi : N+6+2*c₀+4*i+l+2*c+y+i'+z ≤ 2*g+3*q+4*a+u)
    (extra : 26 ≤ 2*c+3*x+y)
    (deficit : D+b+2*a = 2*g+2*r+2*l+d+30) :
    4*(i+i')+3*f+D+4*ρ+z ≤ 2*a+A := by omega

-- Here m denotes m' and h denotes i⁺.
theorem lifts (A r l a b g u c₀ d h i' f j m e z ρ D θ μ : Nat)
    (split : c₀+d+2 = b) (gap : a ≤ r)
    (slots : g+u+ρ = A+a+2)
    (deficit : D+b+2*a = 2*g+2*r+2*l+d+30)
    (sizes : i' ≤ e ∧ 1 ≤ j ∧ j ≤ f ∧ m ≤ A)
    (tagged : 2*(a+e)+A+2*j ≤ 4*h+2*f+m)
    (point : 4*h+3*f+D+4*ρ+z ≤ 2*a+A)
    (members : u+3+c₀ ≤ l+z+i'+g+2*θ+μ)
    (traces : θ+h+m ≤ a+e+j+z) :
    2*θ+2*D+4 ≤ a ∧ 2*(r-a)+l+40+2*D ≤ μ := by
  have credit : D+4*ρ+z+2*e+f+2*j ≤ m := by omega
  have bound : 3*(A-m)+4*(r-a)+2*l+72+6*ρ+4*(m-j-z) ≤ 2*μ := by omega
  omega

theorem overlap (r l a b g d D θ μ : Nat)
    (base : 10 ≤ g) (high : d+2 ≤ b) (low : b+1 ≤ l)
    (gap : a+b+2 ≤ r)
    (deficit : D+b+2*a = 2*g+2*r+2*l+d+30)
    (counts : 2*θ+2*D+4 ≤ a ∧ 2*(r-a)+l+40+2*D ≤ μ)
    (patterns : μ ≤ (2^d-1)*θ) :
    1 ≤ d ∧ 193 ≤ r := by
  have hd : 62+4*d ≤ D := by omega
  have hm : 175+11*d ≤ μ := by omega
  have hr : 132+9*d+2*θ ≤ r := by omega
  by_cases h : 7 ≤ d
  · omega
  have cases : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at patterns <;> omega

end WeightedProof
