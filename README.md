# LeanProofs

Lean 4 proofs exploring Frankl’s union-closed sets conjecture, plus a small example in modular arithmetic. The project uses Lean and Mathlib v4.36.0.

## Frankl’s union-closed sets conjecture

A family of sets is **union-closed** if the union of any two members also belongs to the family. Frankl’s conjecture says that every finite union-closed family containing a nonempty set has an **abundant element**, one that belongs to at least half the members.

This project proves special cases and reductions. The general conjecture remains unproved here.

### A special case with a three-element member

Suppose a finite union-closed family contains a three-element set B. Collect all the members disjoint from B. If their union has at most five elements, the family has an abundant element.

For example, if B is {1, 2, 3}, the disjoint members could all be subsets of {4, 5, 6, 7, 8}. Members that meet B may contain additional elements.

[FranklFiveComplete.lean](Frankl/FranklFiveComplete.lean) proves this result as `fiveExteriorClaim`. It also proves `large_disjoint_member_of_failure`. In any counterexample, every three-element member must have a disjoint member containing at least six elements.

### Other results

- [Frankl.lean](Frankl/Frankl.lean) defines the conjecture and counts how often each element occurs.
- [FranklOddGlobal.lean](Frankl/FranklOddGlobal.lean) proves that the full conjecture is equivalent to a restricted statement about families with an odd number of members. See `OddTwoOutside` for the exact hypotheses.
- [FranklOdd.lean](Frankl/FranklOdd.lean) gives a counterexample to the auxiliary claim `OddTwoCollisionClaim` and verifies that the same family satisfies Frankl’s conjecture.

## Modular arithmetic

[Counterexamples.lean](Counterexamples.lean) proves that 4 and 5 are both nonzero modulo 20, yet their product is zero.

## Verify the proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build Counterexamples FranklOddGlobal FranklFiveComplete
```

The two Frankl targets import the remaining eight modules between them. Running `lake build` alone checks only `Counterexamples`.

The Lean version is pinned in [lean-toolchain](lean-toolchain). Lake reads the module paths from [lakefile.toml](lakefile.toml) and the dependency revisions from [lake-manifest.json](lake-manifest.json).
