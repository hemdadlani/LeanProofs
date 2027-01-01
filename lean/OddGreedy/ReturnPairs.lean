import Std

namespace ReturnPairs

-- The predicate live permits both a finite prefix and an infinite word.
-- A match may end because the later position reaches the boundary.
structure Match {α : Type} (w : Nat → α) (live : Nat → Prop)
    (i j t : Nat) : Prop where
  earlier : i < j
  agree : ∀ k, k < t → live (i+k) ∧ live (j+k) ∧ w (j+k) = w (i+k)
  stop : live (j+t) → w (j+t) ≠ w (i+t)

variable {α : Type} {w : Nat → α} {live : Nat → Prop}
variable {i j t i' j' t' : Nat}

-- Read a matching pair at a specified absolute position on its right.
theorem shift (m : Match w live i j t) (x : Nat)
    (lo : j ≤ x) (hi : x < j+t) :
    live x ∧ w x = w (x-(j-i)) := by
  have ord := m.earlier
  have h := (m.agree (x-j) (by omega)).2
  rw [show j+(x-j) = x by omega, show i+(x-j) = x-(j-i) by omega] at h
  exact h

-- If the second match is longer and j' is at least j, its later
-- copy cannot start inside the first t positions.
theorem firstMismatch (m : Match w live i j t)
    (n : Match w live i' j' t') (order : j ≤ j') (longer : t < t') :
    t < j' := by
  by_cases short : j' ≤ t
  · have a := m.earlier
    have b := n.earlier
    obtain ⟨existsEnd, h₁⟩ := shift n (j+t) (by omega) (by omega)
    have h₂ := (shift n (i+t) (by omega) (by omega)).2
    have h₃ := (shift m (j+t-(j'-i')) (by omega) (by omega)).2
    rw [show j+t-(j'-i')-(j-i) = i+t-(j'-i') by omega] at h₃
    exact False.elim (m.stop existsEnd (h₁.trans (h₃.trans h₂.symm)))
  · omega

-- For a common right endpoint the earlier copies agree with each
-- other through at least the shorter match.
theorem commonEndpoint {r : Nat} (m : Match w live i j t)
    (n : Match w live i' j t') (pair : Match w live i i' r) :
    min t t' ≤ r := by
  by_cases small : r < min t t'
  · have h := m.agree r (by omega)
    have g := n.agree r (by omega)
    exact False.elim (pair.stop g.1 (g.2.2.symm.trans h.2.2))
  · omega

-- Shift the first pair to put its later copy at the second endpoint.
theorem alignEarlier (m : Match w live i j t)
    (n : Match w live i' j' t') (d : Nat) (pos : j+d = j')
    (k : Nat) (hk : k < min (t-d) t') :
    live (i+d+k) ∧ live (i'+k) ∧ w (i+d+k) = w (i'+k) := by
  have a := m.agree (d+k) (by omega)
  have b := n.agree k (by omega)
  rw [Nat.add_assoc i d k]
  have same : j+(d+k) = j'+k := by omega
  rw [same] at a
  exact ⟨a.1, b.1, a.2.2.symm.trans b.2.2⟩

-- Finite valuations of B-A, B-beta, A-beta respectively.
theorem periodicDistance (ba bb ab : Nat) (closer : bb < ab)
    (triangle₁ : min bb ab ≤ ba) (triangle₂ : min ba ab ≤ bb) :
    ba = bb := by omega

-- Agreement with a common target at precision P forces a gap.
theorem targetGap (y z P : Nat) (lt : y < z)
    (agree : P ∣ z-y) (large : y^3 ≤ P) : y^3 ≤ z-y := by
  have h := Nat.le_of_dvd (show 0 < z-y by omega) agree
  omega

-- Reindex at the beginning of the common interval.
theorem periodTail {α : Type} (f g : Nat → α) (d : Nat) (pos : 0 < d)
    (pf : ∀ k, f (k+d) = f k) (pg : ∀ k, g (k+d) = g k)
    (start : ∀ k, k < d → f k = g k) (n : Nat) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < d
    · exact start n h
    · have smaller := ih (n-d) (by omega)
      have a := pf (n-d)
      have b := pg (n-d)
      rw [show n-d+d = n by omega] at a b
      exact a.trans (smaller.trans b.symm)

end ReturnPairs
