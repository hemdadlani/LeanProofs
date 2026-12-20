import Std

/-!
Arithmetic used in preprints/Frankl/Descent.md.
The combinatorial interpretation of the hypotheses, in particular the
union-closed deletions, is in the written proof.
-/

namespace FranklDescent

-- The collision count records the combined deficit of the two markers.
theorem collisions (k a b d gamma e p ell j da db : Nat)
    (ha : a + da = k) (hb : b + db = k)
    (h : a + b + d + gamma = 2*k + 1 + e + p)
    (hp : p + ell = d + gamma + j) :
    ell = e + j + 1 + da + db := by
  omega

-- Singleton ab layer, with no restriction on the collision count.
theorem belowCritical (k d gamma ell j u v p t count : Nat)
    (hd : 1 ≤ d) (hg : ell ≤ gamma) (hp : p + ell = d + gamma + j)
    (ht : t + p + 1 = k) (hc : gamma + u + v ≤ t + 1)
    (hx : count ≤ 2*(gamma-ell) + u + v + j) :
    count + d + ell ≤ k ∧ count < k := by
  omega

-- If this side needs trimming, its downset is large enough.
theorem trim (a u v gamma e t ra rb da db r : Nat)
    (hg : 3 ≤ gamma) (he : e ≤ 2) (hb : db ≤ 1)
    (ht : a + u + da = t) (hc : gamma + u + v ≤ t + e)
    (hv : rb ≤ v) (hr : r = rb + db) (hs : ra + da ≤ r) :
    r - ra - da ≤ a - ra ∧ a + u = (t-r) + ra + (r-ra-da) := by
  omega

-- With one extra remainder outside D and C, U and V cannot cover
-- all nonempty D remainders, which guarantees the second deletion.
theorem extraDeletion (a b d p gamma u v t : Nat)
    (hp : p + 2 = d + gamma) (hg : 3 ≤ gamma)
    (ha : a + u = t) (hb : b + v = t)
    (hc : gamma + u + v ≤ t + 1) (hs : a + b ≤ p + 1) :
    u + v + 2 ≤ d := by
  omega

-- Layer sizes and the new target frequency.
theorem sizes (k k' d gamma e j p t r : Nat)
    (he : 1 ≤ e) (hd : 3 ≤ d) (hg : 3 ≤ gamma)
    (hp : p + 3 = d + gamma + j) (hr : r ≤ t)
    (ht : p + e + t = k) (hk : k' + j + r + 1 = p + t) :
    (p-j) + 2*(t-r) + (p-j-1) = 2*k'+1 ∧
    (p-j-1) + (t-r) = k' ∧
    k' + e + j + r + 1 = k ∧ k' + r + 4 = d + gamma + t ∧ k' < k := by
  omega

-- A point in all ab remainders is protected by the cross-pair property.
theorem crossTransfer (k k' old new e j r da db left right : Nat)
    (hk : k' + e + j + r + 1 = k) (ho : old ≤ k)
    (hj : j + da + db ≤ 1)
    (hx : left + da = r ∨ right + db = r)
    (hl : 1 ≤ left) (hr : 1 ≤ right)
    (hloss : new + 1 + e + left + right ≤ old) :
    new ≤ k' := by
  omega

-- Points outside H when every ab remainder lies in H.
theorem insideCase (k' d gamma e j u v t r ra rb count : Nat)
    (hk : k' + r + 4 = d + gamma + t) (hg : 3 ≤ gamma)
    (he : e + j ≤ 2) (hc : gamma + u + v ≤ t + e)
    (hr : r ≤ ra + rb)
    (hx : count + ra + rb ≤ 2*(gamma-3) + j + u + v) :
    count ≤ k' := by
  omega

-- Points outside H when the second ab remainder strictly contains H.
theorem outsideCase (k' d gamma a u v t r ra count : Nat)
    (hk : k' + r + 4 = d + gamma + t) (hg : 3 ≤ gamma)
    (hd : a + 3 ≤ d + ra) (ha : a + u = t)
    (hv : r ≤ v) (hc : gamma + u + v ≤ t + 2)
    (hx : count + ra ≤ 3*(gamma-3) + u + v) :
    count ≤ k' := by
  omega

-- A surviving majority on W forces a small sum of the three high counts.
theorem blockTest (k k' old new r delta sK sA sB : Nat)
    (hk : k' + r + 3 = k) (ho : old + delta = k) (hn : k' < new)
    (hloss : new + 1 + sK + sA + sB = old)
    (hK : 1 ≤ sK) (hA : 1 ≤ sA) (hB : 1 ≤ sB) :
    delta + sK + sA + sB ≤ r + 1 ∧ 2 ≤ r := by
  omega

end FranklDescent
