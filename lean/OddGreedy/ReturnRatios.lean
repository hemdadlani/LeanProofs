import Std

namespace ReturnRatios

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- Odd-index residues at phases 1,3,5,7, starting the word at 13.
structure Row where
  u : Nat
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq, Repr

def letter (i : Nat) : Nat := (#[13,16,11,8,13,8,11,16] : Array Nat)[i%8]!

-- As in ProductRuns.lean, carry a representative mod p^3, dividing
-- the precision by p at each of the two divisions by p.
def calculate (p x : Nat) : Option Row := Id.run do
  let mut m := p^3
  let mut y := x
  let mut odds := #[]
  for i in [:8] do
    if i%2 == 1 then odds := odds.push (y%p)
    let d := letter i
    let z := y*(y+letter (i+1))
    if d == p then
      if z%p != 0 then return none
      m := m/p
      y := z/p%m
    else
      let inv := if p == 11 then (if d == 8 then 832 else if d == 16 then 416 else 512)
                 else (if d == 8 then 824 else if d == 16 then 412 else 799)
      if inv*d%m != 1 then return none
      y := z*inv%m
    if y%p == 0 then return none
  if y != x%p then return none
  return some ⟨odds[0]!,odds[1]!,odds[2]!,odds[3]!⟩

def rows (p : Nat) := (List.range (p*p)).filterMap fun j => calculate p (205%p+p*j)

def eleven : List Row :=
  [⟨9,6,9,5⟩,⟨9,3,9,4⟩,⟨9,8,2,4⟩,⟨9,1,2,4⟩,
   ⟨9,6,9,4⟩,⟨9,3,9,5⟩,⟨9,1,2,5⟩,⟨9,8,2,5⟩]

def thirteen : List Row :=
  [⟨9,1,4,11⟩,⟨6,1,4,11⟩,⟨6,1,11,11⟩,⟨9,1,11,11⟩]

theorem tables : rows 11 = eleven ∧ rows 13 = thirteen := by decide +kernel

def free (p : Nat) (x y : Row) : Prop :=
  (x.u+y.u+11)%p ≠ 0 ∧ (x.a+y.a+13)%p ≠ 0 ∧
  (x.b+y.b+11)%p ≠ 0 ∧ (x.c+y.c+13)%p ≠ 0

instance (p : Nat) (x y : Row) : Decidable (free p x y) := by unfold free; infer_instance

theorem match_rows :
    (∀ x ∈ eleven, ∀ y ∈ eleven, free 11 x y ↔ x = y) ∧
    (∀ x ∈ thirteen, ∀ y ∈ thirteen, free 13 x y ↔ x = y) := by
  decide +kernel

def reflect (x : Row) : Row := ⟨x.u,9-x.a,x.b,9-x.c⟩

theorem phases :
    (∀ x ∈ thirteen, ∀ y ∈ thirteen, (x.a+y.a+13)%13 ≠ 0 ∧ (x.c+y.c+13)%13 ≠ 0) ∧
    (∀ x ∈ eleven, reflect (reflect x) = x ∧
      ∀ y ∈ eleven, (x.a+y.a+13)%11 = 0 → (x.c+y.c+13)%11 = 0 → y = reflect x) := by
  decide +kernel

theorem frequent (r : Nat → Row) (valid : ∀ j, r j ∈ eleven) (s J : Nat)
    (aperiodic : ¬ ∀ j ≥ J, r (j+s+s) = r j) :
    ∃ j ≥ J, ((r j).a+(r (j+s)).a+13)%11 ≠ 0 ∨
              ((r j).c+(r (j+s)).c+13)%11 ≠ 0 := by
  apply Classical.byContradiction
  intro h
  have flip (j : Nat) (hj : j ≥ J) : r (j+s) = reflect (r j) := by
    apply (phases.2 _ (valid j)).2 _ (valid (j+s))
    · exact Classical.byContradiction fun hn => h ⟨j,hj,.inl hn⟩
    · exact Classical.byContradiction fun hn => h ⟨j,hj,.inr hn⟩
  apply aperiodic
  intro j hj
  rw [flip (j+s) (by omega), flip j hj]
  exact (phases.2 _ (valid j)).1

def cost (i : Nat) := (List.range 8).foldl (fun d j =>
  d*letter (i+j)^(2^(7-j))) 1

theorem scaled_minimum :
    (∀ i : Fin 8, 2^218 * cost i ≤ 8 * (letter i)^255 * (11^68*13^17)) ∧
    2^218 * cost 5 = 8 * (letter 5)^255 * (11^68*13^17) := by
  decide +kernel

end ReturnRatios
