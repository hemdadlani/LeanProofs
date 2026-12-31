# Computational experiments

## Frankl’s conjecture

From the repository root run [sixExterior.cjs](Frankl/sixExterior.cjs) to check the three-point trace inequalities or [sevenExterior.cjs](Frankl/sevenExterior.cjs) for an independent bound on four-element members.

~~~sh
node experiments/Frankl/sixExterior.cjs
node experiments/Frankl/sevenExterior.cjs
node experiments/Frankl/traceWeights.cjs
node experiments/Frankl/weightFibres.cjs
~~~

[traceWeights.cjs](Frankl/traceWeights.cjs) tests a [proposed frequency inequality](../preprints/Frankl/TraceRestriction.md#a-sufficient-inequality-for-all-overlaps) on all eligible pairs of four-point trace families. These families are too small to meet the size constraints of the original counterexample problem.

[weightFibres.cjs](Frankl/weightFibres.cjs) checks the [matching and upper-set bound](../preprints/Frankl/WeightFibres.md) for those same pairs. It computes the matching size by minimum cover and measures disagreements over all upper sets of low-only traces.

## Odd greedy experiments

The [research audit](../AUDIT.md) lists the checks added to CI.
[recordAudit.cjs](OddGreedy/recordAudit.cjs) tests the score lookups
on a long denominator trajectory. [scripts/audit.cjs](../scripts/audit.cjs)
checks the eight candidate starts, a fixed-prefix example and three
Frankl projections. Run both through `node scripts/verify.cjs` from the
repository root. The two exhaustive C searches run separately.

[dropWindows.cjs](OddGreedy/dropWindows.cjs) computes the first drops in the [finite sharpness examples](../preprints/OddGreedy/DropWindows.md).

[thresholdTwo.cjs](OddGreedy/thresholdTwo.cjs) checks the local tables and replays both endpoint examples for the [three error patterns](../preprints/OddGreedy/ThresholdTwo.md). Run it with `node experiments/OddGreedy/thresholdTwo.cjs`.

[elevenAgreement.cjs](OddGreedy/elevenAgreement.cjs) enumerates the phase-7 entries modulo 121 and checks the exceptional windows for [agreement at 11](../preprints/OddGreedy/ElevenAgreement.md). Run it with `node experiments/OddGreedy/elevenAgreement.cjs`.

[binaryAgreement.cjs](OddGreedy/binaryAgreement.cjs) checks the nine-bit table and replays four pairs of integer runs attaining the [simultaneous bound](../preprints/OddGreedy/BinaryAgreement.md). Run it with `node experiments/OddGreedy/binaryAgreement.cjs`.

[exactMatching.cjs](OddGreedy/exactMatching.cjs) tests the [return congruence](../preprints/OddGreedy/ExactMatching.md) by modular iteration over 209 starting values and 20 gaps. Run it with `node experiments/OddGreedy/exactMatching.cjs`.

[fixedGap.cjs](OddGreedy/fixedGap.cjs) constructs 21 integer runs with [prescribed periods](../preprints/OddGreedy/FixedGap.md) and checks them by forward iteration. Run it with `node experiments/OddGreedy/fixedGap.cjs`.

[Catalogue](../CONTENTS.md) | [Research report](../preprints/OddGreedy/report.md)

## What are the `.cjs` files?

A `.cjs` file is JavaScript in Node.js's CommonJS format. These scripts are the computational part of the research. Some find examples, some exhaust a finite list of possibilities, and others check a result using a different calculation. They use Node's built-in features, including `BigInt` for exact integer arithmetic. No npm install is needed.

The denominators can grow too large to write out after only a few steps. Many scripts instead keep the remainders after division by carefully chosen integers. For example, start from $12/d$ with $d=24k+7$ and $k\ge1$. The next odd choice is $q=2k+1$, so the numerator before reduction is $12q-d=5$ for every such $d$. The reports explain when these shortcuts preserve the information needed for a proof.

### Alternating between two numerators · report §§3–10

| Script | What it does |
| --- | --- |
| [check.cjs](OddGreedy/check.cjs) | Finds pairs that can alternate, tests the first six steps directly, and constructs and checks 100 transitions between 43 and 26. |
| [frontier.cjs](OddGreedy/frontier.cjs) | Searches for small starting denominators for long alternations and verifies a 38-transition example that next reaches 8. |
| [audit.cjs](OddGreedy/audit.cjs) | Rechecks the candidate lists from `frontier.cjs` and computes the minimum a second way. Run these two files together as shown below. |
| [exits.cjs](OddGreedy/exits.cjs) | Tests which numerators appear when the alternation ends and how reducing the fraction changes them. |

### Small numerators and the pattern W · report §§11–15 and the counting note

| Script | What it does |
| --- | --- |
| [ceiling.cjs](OddGreedy/ceiling.cjs) | Rules out arbitrarily long runs below 16 and identifies the forced pattern inside long runs capped at 16. |
| [blocks.cjs](OddGreedy/blocks.cjs) | Constructs inputs that repeat $W$ up to 12 times and tests whether selected prime factors can stay unchanged. |
| [maxima.cjs](OddGreedy/maxima.cjs) | Computes the longest possible nonunit run for each numerator limit from 2 to 15 and checks examples that attain the bounds. |
| [quotientAudit.cjs](OddGreedy/quotientAudit.cjs) | Cross-checks the run limits using consecutive greedy choices and tests at individual primes. |
| [windows.cjs](OddGreedy/windows.cjs) | Tracks longer sequences of consecutive steps to show why an infinite run staying below 32 would eventually follow $W$. |
| [wordCounts.cjs](OddGreedy/wordCounts.cjs) | Counts allowed starting residues for one and two copies of $W$. It checks all 128 classes for one copy by direct subtraction. |
| [pullbackCheck.cjs](OddGreedy/pullbackCheck.cjs) | Tests the counting lemma on six polynomials by exhausting 6,561 possible inputs for each. |

### Prime factors, periodic patterns and frequency bounds · report §§14 and 16–31

| Script | What it does |
| --- | --- |
| [primeChecks.cjs](OddGreedy/primeChecks.cjs) | Traces small fractions to test identities about cancellation and prime factors shared by denominators. |
| [primeDelay.cjs](OddGreedy/primeDelay.cjs) | Finds the last possible appearance of each eligible prime up to 10,000 in the chosen denominators of each repeating pattern. It also checks a 12-step example by direct subtraction. |
| [rationalContinuation.cjs](OddGreedy/rationalContinuation.cjs) | Builds genuine prefixes up to 401 steps long, then shows how the prescribed choices can become fractions while their numerators still obey the prime bounds. |
| [sixBlocks.cjs](OddGreedy/sixBlocks.cjs) | Searches odd $`12\lt d\le10^{29}`$ for six uncancelled periods from $8/d$. It finds one start and checks the residue that forces it to exit. |
| [pairProducts.cjs](OddGreedy/pairProducts.cjs) | Checks two products of choices modulo powers of 11 and 13 using the denominator recurrence. It also tests the 12-step and 13-step examples by exact subtraction. |
| [productRuns.cjs](OddGreedy/productRuns.cjs) | Tests overlapping 13-step windows and builds a single fraction whose expansion visits all 1,024 ordered pairs of continuing types. [ProductWitness.lean](../lean/OddGreedy/ProductWitness.lean) independently replays the example. |
| [checkpoint.cjs](OddGreedy/checkpoint.cjs) | Enumerates one and two periods of the polynomial test, including the case in which an even denominator becomes odd again on the final step. |
| [polynomialSearch.cjs](OddGreedy/polynomialSearch.cjs) | Finds every start through $5\cdot10^{32}$ with seven integer iterates. [polynomialAudit.c](OddGreedy/polynomialAudit.c) independently checks the interval with a different sieve. See the [build commands](../preprints/OddGreedy/Polynomial.md#52-reproduction-and-trust). |
| [reflectedFactors.cjs](OddGreedy/reflectedFactors.cjs) | Tests the second family of prime factors over finite fields through 2,000 and checks the square divisibility identities on 14 exact greedy steps. |
| [primeGap.cjs](OddGreedy/primeGap.cjs) | Compares both prime products on exact rational trajectories, checks the sharp constant and replays the 8,206-step example. Run from the repository root so it can read [productStart.txt](../lean/OddGreedy/productStart.txt). |
| [fourier13.cjs](OddGreedy/fourier13.cjs) | Checks the inverse branches at 13 against the original recurrence through 12 digits, tests the derivative formula on longer words and recomputes the moment used in the Fourier estimate. |
| [returnGcd.cjs](OddGreedy/returnGcd.cjs) | Checks gcd identities on rational and modular trajectories, replays the long example and constructs cases that need the four-period comparison at 11. Run from the repository root to read the witness and both lists of finalists. |
| [recurrence43.cjs](OddGreedy/recurrence43.cjs) | Builds a graph of possible steps through numerator 43, checks every pruning stage and leaves ten candidate cycles. |
| [localTables.cjs](OddGreedy/localTables.cjs) | Rules out two of those ten candidates using powers of 2 and 29. It also checks the modular calculations used to count long runs. |
| [cycleWitnesses.cjs](OddGreedy/cycleWitnesses.cjs) | Constructs one and twelve periods of all eight patterns. It also builds an 800-step run of $W$ in which 9,949 divides the chosen denominator at step 751. |
| [quarter.cjs](OddGreedy/quarter.cjs) | Builds and checks the finite sets of states used to bound how often numerators reach 16. It also traces equality cases and tests blocks with further steps. |
| [stabilityWitness.cjs](OddGreedy/stabilityWitness.cjs) | Checks the unique 33-term equality pattern, counts its possible starts and finds its least starting denominator, 3,217,423,591. |

## Running the odd greedy checks

From the repository root with Node.js 20, try this short example in PowerShell. It prints the residue counts and the smallest starting denominator for one copy of $W$, **121,229**.

```powershell
Get-Content -Raw experiments/OddGreedy/wordCounts.cjs | node -
```

For the other standalone scripts, substitute the filename. The exception is `audit.cjs`, which uses definitions from `frontier.cjs`. Pass them to one Node process in this order.

```powershell
Get-Content experiments/OddGreedy/frontier.cjs,experiments/OddGreedy/audit.cjs | node -
```

On macOS or Linux, use `node experiments/OddGreedy/wordCounts.cjs` or `cat experiments/OddGreedy/frontier.cjs experiments/OddGreedy/audit.cjs | node -`. A failed assertion stops the script. Some exhaustive checks take several minutes. A successful run checks the finite calculation described in the corresponding report. The general termination question is still open here.

The odd greedy Lean files use the Lean standard library and are separate from the [Lake targets](../lean/README.md). With the pinned Lean version on your path, check a file directly. For example, these verify the equality witnesses and the abstract induction behind the frequency bound.

```sh
lean lean/OddGreedy/Sharpness.lean
lean lean/OddGreedy/CoverArgument.lean
```

For the six-period search, [SixBlocks.lean](../lean/OddGreedy/SixBlocks.lean) repeats the enumeration using Lean's native compiler. Its theorem `survivor_terminates` separately proves in the Lean kernel that the surviving input takes 48 exact greedy steps and then finishes in two more subtractions. [PrimeTest.lean](../lean/OddGreedy/PrimeTest.lean) proves several lemmas used in the prime and series arguments.

The reports give the other commands, including the PowerShell setup for a local Elan installation. They specify which arguments are written proofs, which calculations use native evaluation and which results the Lean kernel checks directly. A full formal solution would need a Lean theorem about the greedy algorithm itself, including proofs that any computational reductions cover every required case.
