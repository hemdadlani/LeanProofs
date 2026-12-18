import Std

-- i and j are inverses of 129 and 26 modulo p.
def basinCheck (p i j : Nat) (target : List Nat) : Bool :=
  let e := fun d => (d * (d+78) * i) % p
  let f := fun d => (e d * (e d+43) * j) % p
  let image := (List.range p).map (fun x => f (f x))
  decide (129*i%p = 1 ∧ 26*j%p = 1) &&
  ((List.range p).filter fun x => e (f (f x)) == 0) == target &&
  (image.all fun y => decide (e y = 0 ↔ e (f y) = 0))

theorem auxiliary_basins :
  basinCheck 5 4 1 [0,1,2,3,4] &&
  basinCheck 7 5 3 [0,6] &&
  basinCheck 17 12 2 [0,7] &&
  basinCheck 23 5 8 [0,14,18,19] := by decide +kernel



