# Lean proofs

[Catalogue](../CONTENTS.md) | [Frankl](Frankl/README.md) | [Odd greedy manuscripts](../preprints/OddGreedy/README.md)

## Odd greedy Egyptian fractions

Run individual files from the repository root with the pinned Lean toolchain. These proofs use Std and are separate from the Lake targets.

~~~sh
lean lean/OddGreedy/ReturnGcd.lean
lean lean/OddGreedy/ProductWitness.lean
~~~

Keep productStart.txt beside ProductWitness.lean for its embedded input.

## Modular arithmetic

[Counterexamples.lean](Counterexamples.lean) proves that 4 and 5 are both nonzero modulo 20, yet their product is zero.

## Verify the Frankl and modular arithmetic proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build Counterexamples FranklOddGlobal FranklFiveComplete
```

The two Frankl targets import eight supporting modules between them. The [standalone Frankl checks](Frankl/README.md#written-extensions) run separately. Running `lake build` alone checks only `Counterexamples`.

The Lean version is pinned in [lean-toolchain](../lean-toolchain). Lake reads the module paths from [lakefile.toml](../lakefile.toml) and the dependency revisions from [lake-manifest.json](../lake-manifest.json).
