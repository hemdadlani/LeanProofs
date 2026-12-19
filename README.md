# LeanProofs

A collection of mathematical research notes, Lean 4 proofs and reproducible computations. The two main questions are still open in this collection.

## Research

| Question | Results in this collection |
| --- | --- |
| [Does the odd greedy algorithm always terminate?](preprints/OddGreedy/README.md) | Sharp frequency bounds and a [finite search](preprints/OddGreedy/ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure) for a repeating sequence of eight numerators. |
| [Does every finite union-closed family containing a nonempty set have an abundant element?](lean/Frankl/README.md) | A [formal proof for five exterior points](lean/Frankl/FranklFiveComplete.lean), a [written extension to seven](preprints/Frankl/SevenExterior.md) and a [reduction for odd families](preprints/Frankl/OddTraces.md). |

## Navigating the collection

- [Contents](CONTENTS.md) groups results by question and links each manuscript to its supporting files.
- [Preprints](preprints/) contains the research manuscripts in Markdown.
- [Lean proofs](lean/README.md) explains how to check the formal results.
- [Experiments](experiments/README.md) describes the programs and how to reproduce the computations.
- [History](history.md) records research milestones and changes to the collection.

## Verification

Each manuscript states which arguments are written proofs, which calculations depend on external programs, and which statements Lean checks. In particular, the two exhaustive searches for the [step-68 bound](preprints/OddGreedy/ReturnGcd.md) use C. Lean verifies the eight individual candidates they found.

For a first check, run these commands from the repository root with the [pinned Lean toolchain](lean-toolchain) and Node.js 20.

~~~sh
lean lean/OddGreedy/ReturnGcd.lean
node experiments/OddGreedy/wordCounts.cjs
~~~

The [build guide](lean/README.md) covers the Mathlib targets.
