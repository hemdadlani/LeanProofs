import Std

namespace Quarter
def mods := [32,54,50,98,22,26,34,38,46,58]
abbrev Boxes := Array (List (Nat × List Nat))

-- Odd representatives starting at three keep the denominator positive.
def image (a b g m S : Nat) : Nat := Id.run do
  let mut T := 0
  let p := Nat.gcd m b
  for i in [:m*g/2] do
    let q := 3+2*i
    let d := a*q-g*b
    if S.testBit (d%m) && d*q%g == 0 then
      let e := d*q/g
      if Nat.gcd e p == 1 then T := T ||| ((1 : Nat) <<< (e%m))
  return T

def next (a b g : Nat) (S : List Nat) : Option (List Nat) :=
  (mods.zip S).mapM fun (m,s) =>
    let t := image a b g m s
    if t = 0 then none else some t

-- Reject mismatches immediately. Most comparisons need only one residue set.
def contained : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => x &&& y == x && contained xs ys
  | _, _ => false

def inside (A : Boxes) (a s : Nat) (S : List Nat) : Bool :=
  A[a]!.any fun (h,T) => h >= s && contained S T

def labels (a : Nat) : List (Nat × Nat) :=
  (List.range (2*a)).flatMap fun r =>
    if (a+r)%2 = 1 ∧ Nat.gcd a r = 1 then
      ((List.range (r/2+1)).filterMap fun g =>
        if g%2 = 1 ∧ r%g = 0 then some (r/g,g) else none)
    else []

structure Bound where
  scale : Nat
  bonus : Nat
  limit : Nat
  size : Nat

def basic : Bound := ⟨1, 0, 17, 102⟩
def stability : Bound := ⟨6, 1, 135, 195⟩

-- All admissible pairs in this alphabet with g = 1 are edges of W.
def inWord (a : Nat) := [8,11,13,16].contains a

def score (P : Bound) (a b g s : Nat) :=
  let extra := if g == 1 && inWord a && inWord b then 0 else P.bonus
  if b < 16 then s + P.scale + extra else s + extra - 3*P.scale

def add (P : Bound) : Nat → Boxes → Nat → Nat → List Nat → Option Boxes
  | 0, _, _, _, _ => none
  | fuel+1, A, a, s, S => do
    if a >= A.size || s > P.limit then return ← none
    if inside A a s S then return A
    let mut B := A.set! a ((s,S)::A[a]!)
    for (b,g) in labels a do
      let t := score P a b g s
      if t > 0 then
        if let some T := next a b g S then
          B ← add P fuel B b t T
    return B

def full := mods.map fun m => 2^m-1

def build (P : Bound) : Option Boxes := do
  let mut A : Boxes := Array.replicate P.size []
  for i in [:14] do
    A ← add P 150 A (i+2) (P.scale + P.bonus) full
  return A

def closed (P : Bound) (A : Boxes) : Bool := Id.run do
  if A.size != P.size then return false
  for i in [:14] do
    if !inside A (i+2) (P.scale + P.bonus) full then return false
  for a in [2:P.size] do
    for (s,S) in A[a]! do
      if s == 0 || s > P.limit || S.length != mods.length then return false
      for (b,g) in labels a do
        let t := score P a b g s
        if t > 0 then
          if let some T := next a b g S then
            if b >= A.size || !inside A b t T then return false
  return true

theorem checked : (build basic).map (closed basic) = some true := by native_decide
theorem stability_checked : (build stability).map (closed stability) = some true := by
  native_decide
end Quarter
