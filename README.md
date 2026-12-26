# LeanProofs

A collection of mathematical research notes, Lean 4 proofs and reproducible computations. The two main questions are still open in this collection.

## Research

| Question | Results in this collection |
| --- | --- |
| **[Odd Greedy Egyptian Fraction Problem](preprints/OddGreedy/README.md)** · [Erdős Problem #282](https://www.erdosproblems.com/282)<br>Does the odd greedy algorithm with distinct denominators terminate for every rational number between 0 and 1 with odd reduced denominator? | Sharp frequency bounds, a [finite search](preprints/OddGreedy/ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure) for a repeating sequence of eight numerators and a [proof of arbitrarily long finite delays](preprints/OddGreedy/FixedStarts.md). |
| **[Frankl’s Union-Closed Sets Conjecture](lean/Frankl/README.md)** · [Peter Frankl, 1979](https://dwest.web.illinois.edu/openp/unionclos.html)<br>In every finite union-closed family containing a nonempty set, does some element belong to at least half the members? | A [formal proof for five exterior points](lean/Frankl/FranklFiveComplete.lean), a [computer-assisted extension to eight](preprints/Frankl/EightExterior.md) and a [three-collision reduction](preprints/Frankl/Descent.md). |

## Navigating the collection

- [Research audit](AUDIT.md) traces the main arguments, records independent checks and identifies what remains unverified.

- [Contents](CONTENTS.md) groups results by question and links each manuscript to its supporting files.
- [Preprints](preprints/) contains the research manuscripts in Markdown.
- [Lean proofs](lean/README.md) explains how to check the formal results.
- [Experiments](experiments/README.md) describes the programs and how to reproduce the computations.
- [History](history.md) tracks daily progress by conjecture and links to the proofs and checks.

## Verification

[Research checks](.github/workflows/verify.yml) run on pull requests and pushes to `main`. The workflow builds the three Lake targets, runs standalone Lean files, checks for common proof placeholders and explicit axiom declarations, and runs [selected computations and document checks](scripts/verify.cjs). Run `node scripts/verify.cjs` from the repository root to repeat the latter checks. They cover local file links and fenced blocks. Large C searches are separate.

Significant research changes start as draft pull requests. Record the claim, assumptions, independent review and remaining gaps in the [review template](.github/pull_request_template.md). Review theorem dependencies separately, including any use of `native_decide`. Passing automation alone cannot establish a written proof or its novelty.

Each manuscript states which arguments are written proofs, which calculations depend on external programs, and which statements Lean checks. In particular, the two exhaustive searches for the [step-68 bound](preprints/OddGreedy/ReturnGcd.md) use C. Lean verifies the eight individual candidates they found.

For a first check, run these commands from the repository root with the [pinned Lean toolchain](lean-toolchain) and Node.js 20.

~~~sh
lean lean/OddGreedy/ReturnGcd.lean
node experiments/OddGreedy/wordCounts.cjs
~~~

The [build guide](lean/README.md) covers the Mathlib targets.
