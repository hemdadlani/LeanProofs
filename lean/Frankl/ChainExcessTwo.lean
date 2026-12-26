import Std

namespace ChainExcessTwo

-- Counts for the side containing a fixed point outside J.
theorem supply (t g ux uy y n : Nat) (size : g + ux + uy ≤ t + 2)
    (side : y + uy = t) (partition : y + 2 ≤ n + g)
    (partner : 2 ≤ ux) : 2 ≤ n := by omega

theorem lowOnBoth (r z i δ a b : Nat)
    (excess : z + i + δ + 2 = r) (lists : a + b = z + i) :
    a < r ∧ b < r := by omega

-- a and b count occurrences of x in the two projection loss lists.
theorem slack (k k' r a b freq m : Nat)
    (threshold : k' + r + 3 = k) (loss : freq + 3 + 2 + a + b ≤ k)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (cross : a = r ∨ b = r)
    (drop : m ≤ 4) : freq + m ≤ k' := by omega

end ChainExcessTwo
