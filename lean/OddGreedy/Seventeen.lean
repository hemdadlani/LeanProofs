import Std

namespace Ceiling

def mods : List Nat := [32,54,14,22,26,250]

structure Edge where
  a : Nat
  b : Nat
  g : Nat

def edges (a : Nat) : List Edge :=
  (List.range (2*a)).flatMap fun r =>
    ((List.range (r+1)).filterMap fun g =>
      if g%2 = 1 ∧ r%g = 0 ∧ Nat.gcd r a = 1 ∧ (r+a)%2 = 1 ∧
        2 ≤ r/g ∧ r/g ≤ 15 then some ⟨a,r/g,g⟩ else none)

-- Use d ≡ a - gb (mod 2a) and enumerate through a full period.
def advance (e : Edge) (m : Nat) (s : Array Bool) : Option (Array Bool) := Id.run do
  let mut t := Array.replicate m false
  let mut found := false
  let r := e.g * e.b
  let start := (3*e.a-r)%(2*e.a)
  for i in [:m*e.g/2] do
    let d := start + 2*e.a*i
    if s[d%m]! then
      let v := d*((d+r)/e.a)
      if v%e.g = 0 && Nat.gcd (v/e.g) (Nat.gcd m e.b) = 1 then
        t := t.set! ((v/e.g)%m) true
        found := true
  return if found then some t else none

def existsPath : Nat → Nat → List (Array Bool) → Bool
  | 0, _, _ => true
  | n+1, a, states => (edges a).any fun e =>
    match (mods.zip states).mapM (fun (m,s) => advance e m s) with
    | none => false
    | some ts => existsPath n e.b ts

def survives (k : Nat) := (List.range 14).any fun i =>
  existsPath k (i+2) (mods.map fun m => Array.replicate m true)

theorem search : survives 16 = true ∧ survives 17 = false := by native_decide
end Ceiling
