# LeanProofs

This repository explores [odd greedy Egyptian fractions](#odd-greedy-egyptian-fractions) and [Frankl’s union-closed sets conjecture](#frankls-union-closed-sets-conjecture), with a [modular arithmetic example](#modular-arithmetic). It uses Lean 4.36.0, Mathlib v4.36.0 and Node.js for computational experiments.

## Odd greedy Egyptian fractions

[Erdős problem 282](https://www.erdosproblems.com/282) asks whether the following process always stops. Start with a reduced fraction between 0 and 1 whose denominator is odd. Subtract the largest unit fraction $1/q$ that fits, with $q$ odd and unused. Reduce the remainder and repeat. For example, $5/9$ gives $5/9 - 1/3 = 2/9$, then $2/9 - 1/5 = 1/45$, then zero.

The project studies the **numerators of the reduced remainders**. A central example is the repeating sequence

$$
W=(8,11,16,13,16,11,8,13).
$$

We can choose a different starting denominator for each requested number of repetitions. Whether **one fixed denominator** can make this continue forever remains open here. The reports distinguish finite experiments, computer-assisted arguments and results checked in Lean.

- [Research report](OddGreedy/report.md) covers the conjecture, earlier work, proofs and experiments. See §11 for $W$ and §21 for the sharp frequency bounds.
- [Counting long runs](OddGreedy/Sparsity.md) explains how rare the starting denominators are for long repetitions of $W$.
- [Classification through numerator 43](OddGreedy/Recurrence.md) gives the eight basic patterns that can repeat arbitrarily many times within that range.
- [Prime factors in a repeating pattern](OddGreedy/PrimeDelay.md) bounds how late a prime can first divide a chosen denominator and explains the cutoff at step 751 for $W$ and primes up to 10,000.
- [Can prime factors rule out an infinite run?](OddGreedy/PrimeTest.md) shows why these bounds alone miss failures of integrality. A separate search excludes an infinite run starting at phase zero from $8/d$ for odd $12<d\le10^{29}$.
- [The 13-step test](OddGreedy/report.md#25-two-products-of-choices-and-a-sharp-13-step-test) uses four choices to rule out an infinite family of starts after exactly 12 transitions. [PairProducts.lean](OddGreedy/PairProducts.lean) proves the required congruences from the exact denominator updates.
- [Overlapping windows](OddGreedy/ProductRuns.md) shows why every finite ordering of 32 continuing residue pairs is possible. It also gives a polynomial test for an infinite repetition and an [8,206-step example](OddGreedy/productStart.txt).
- [Square divisibility and the polynomial search](OddGreedy/Polynomial.md) proves a restriction on every integral jump and excludes integer orbits for $0\le z\le5\cdot10^{32}$, starting at $13/(205+286z)$. [PolynomialSteps.lean](OddGreedy/PolynomialSteps.lean) checks the divisibility lemmas and the five seventh-iterate examples.
- [Comparing the two prime products](OddGreedy/PrimeGap.md) shows why disjoint prime factors alone cannot exclude an infinite repetition. A normalized ratio stays above 1 on a genuine infinite run. After failure it drops below $2^{-80}$ in every sufficiently late eight-step window. [PrimeGap.lean](OddGreedy/PrimeGap.lean) proves the integer inequality behind the first bound and checks the finite cases for the second.
- [Counting starts that avoid a low ratio](OddGreedy/Fourier13.md) gives a bound of $6X^{0.26961}$ possible exceptions among any $X$ consecutive starts. A Fourier estimate for the admissible residues at 13 improves the previous counting exponent. [Fourier13.lean](OddGreedy/Fourier13.lean) verifies the finite calculations.
- [Combining 2, 11 and 13](OddGreedy/JointPrimes.md) excludes infinite repetition for $0\le z\le10^{38}$ at the first 13. The [forward sieve](OddGreedy/jointSieve.c) and [backward audit](OddGreedy/jointAudit.c) found the same 59 finalists. [Lean](OddGreedy/JointPrimes.lean) checks the local conditions and the eventual failure of each. The note also gives a uniform counting bound without a cutoff.
- [A decreasing gcd for a fixed start](OddGreedy/ReturnGcd.md) combines all three prime tests. The gcd of 2288 with the reduced numerator of $(D_{8s}+224)^2+143$ divides its previous value. A start survives exactly when this gcd stays at 2288. Each passing residue class keeps exactly one in 40,898 extensions. [Lean](OddGreedy/ReturnGcd.lean) checks the integer gcd argument, the local congruences and the combinatorial bounds for a second test.
- [The sharp finite bound](OddGreedy/ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure) improves the first failure bound from 85 to **68** for $0\le z\le10^{38}$. Exactly two starts pass through 67. Both fail at 68. The two C searches agree on all eight starts with maximal eighth gcd, and Lean replays them individually.

### What are the `.cjs` files?

A `.cjs` file is JavaScript in Node.js's CommonJS format. These scripts are the computational part of the research. Some find examples, some exhaust a finite list of possibilities, and others check a result using a different calculation. They use Node's built-in features, including `BigInt` for exact integer arithmetic. No npm install is needed.

The denominators can grow too large to write out after only a few steps. Many scripts instead keep the remainders after division by carefully chosen integers. For example, start from $12/d$ with $d=24k+7$ and $k\ge1$. The next odd choice is $q=2k+1$, so the numerator before reduction is $12q-d=5$ for every such $d$. The reports explain when these shortcuts preserve the information needed for a proof.

#### Alternating between two numerators · report §§3–10

| Script | What it does |
| --- | --- |
| [check.cjs](OddGreedy/check.cjs) | Finds pairs that can alternate, tests the first six steps directly, and constructs and checks 100 transitions between 43 and 26. |
| [frontier.cjs](OddGreedy/frontier.cjs) | Searches for small starting denominators for long alternations and verifies a 38-transition example that next reaches 8. |
| [audit.cjs](OddGreedy/audit.cjs) | Rechecks the candidate lists from `frontier.cjs` and computes the minimum a second way. Run these two files together as shown below. |
| [exits.cjs](OddGreedy/exits.cjs) | Tests which numerators appear when the alternation ends and how reducing the fraction changes them. |

#### Small numerators and the pattern W · report §§11–15 and the counting note

| Script | What it does |
| --- | --- |
| [ceiling.cjs](OddGreedy/ceiling.cjs) | Rules out arbitrarily long runs below 16 and identifies the forced pattern inside long runs capped at 16. |
| [blocks.cjs](OddGreedy/blocks.cjs) | Constructs inputs that repeat $W$ up to 12 times and tests whether selected prime factors can stay unchanged. |
| [maxima.cjs](OddGreedy/maxima.cjs) | Computes the longest possible nonunit run for each numerator limit from 2 to 15 and checks examples that attain the bounds. |
| [quotientAudit.cjs](OddGreedy/quotientAudit.cjs) | Cross-checks the run limits using consecutive greedy choices and tests at individual primes. |
| [windows.cjs](OddGreedy/windows.cjs) | Tracks longer sequences of consecutive steps to show why an infinite run staying below 32 would eventually follow $W$. |
| [wordCounts.cjs](OddGreedy/wordCounts.cjs) | Counts allowed starting residues for one and two copies of $W$. It checks all 128 classes for one copy by direct subtraction. |
| [pullbackCheck.cjs](OddGreedy/pullbackCheck.cjs) | Tests the counting lemma on six polynomials by exhausting 6,561 possible inputs for each. |

#### Prime factors, periodic patterns and frequency bounds · report §§14 and 16–31

| Script | What it does |
| --- | --- |
| [primeChecks.cjs](OddGreedy/primeChecks.cjs) | Traces small fractions to test identities about cancellation and prime factors shared by denominators. |
| [primeDelay.cjs](OddGreedy/primeDelay.cjs) | Finds the last possible appearance of each eligible prime up to 10,000 in the chosen denominators of each repeating pattern. It also checks a 12-step example by direct subtraction. |
| [rationalContinuation.cjs](OddGreedy/rationalContinuation.cjs) | Builds genuine prefixes up to 401 steps long, then shows how the prescribed choices can become fractions while their numerators still obey the prime bounds. |
| [sixBlocks.cjs](OddGreedy/sixBlocks.cjs) | Searches odd $12<d\le10^{29}$ for six uncancelled periods from $8/d$. It finds one start and checks the residue that forces it to exit. |
| [pairProducts.cjs](OddGreedy/pairProducts.cjs) | Checks two products of choices modulo powers of 11 and 13 using the denominator recurrence. It also tests the 12-step and 13-step examples by exact subtraction. |
| [productRuns.cjs](OddGreedy/productRuns.cjs) | Tests overlapping 13-step windows and builds a single fraction whose expansion visits all 1,024 ordered pairs of continuing types. [ProductWitness.lean](OddGreedy/ProductWitness.lean) independently replays the example. |
| [checkpoint.cjs](OddGreedy/checkpoint.cjs) | Enumerates one and two periods of the polynomial test, including the case in which an even denominator becomes odd again on the final step. |
| [polynomialSearch.cjs](OddGreedy/polynomialSearch.cjs) | Finds every start through $5\cdot10^{32}$ with seven integer iterates. [polynomialAudit.c](OddGreedy/polynomialAudit.c) independently checks the interval with a different sieve. See the [build commands](OddGreedy/Polynomial.md#52-reproduction-and-trust). |
| [reflectedFactors.cjs](OddGreedy/reflectedFactors.cjs) | Tests the second family of prime factors over finite fields through 2,000 and checks the square divisibility identities on 14 exact greedy steps. |
| [primeGap.cjs](OddGreedy/primeGap.cjs) | Compares both prime products on exact rational trajectories, checks the sharp constant and replays the 8,206-step example. Run from the repository root so it can read [productStart.txt](OddGreedy/productStart.txt). |
| [fourier13.cjs](OddGreedy/fourier13.cjs) | Checks the inverse branches at 13 against the original recurrence through 12 digits, tests the derivative formula on longer words and recomputes the moment used in the Fourier estimate. |
| [returnGcd.cjs](OddGreedy/returnGcd.cjs) | Checks gcd identities on rational and modular trajectories, replays the long example and constructs cases that need the four-period comparison at 11. Run from the repository root to read the witness and both lists of finalists. |
| [recurrence43.cjs](OddGreedy/recurrence43.cjs) | Builds a graph of possible steps through numerator 43, checks every pruning stage and leaves ten candidate cycles. |
| [localTables.cjs](OddGreedy/localTables.cjs) | Rules out two of those ten candidates using powers of 2 and 29. It also checks the modular calculations used to count long runs. |
| [cycleWitnesses.cjs](OddGreedy/cycleWitnesses.cjs) | Constructs one and twelve periods of all eight patterns. It also builds an 800-step run of $W$ in which 9,949 divides the chosen denominator at step 751. |
| [quarter.cjs](OddGreedy/quarter.cjs) | Builds and checks the finite sets of states used to bound how often numerators reach 16. It also traces equality cases and tests blocks with further steps. |
| [stabilityWitness.cjs](OddGreedy/stabilityWitness.cjs) | Checks the unique 33-term equality pattern, counts its possible starts and finds its least starting denominator, 3,217,423,591. |

### Running the odd greedy checks

From the repository root with Node.js 20, try this short example in PowerShell. It prints the residue counts and the smallest starting denominator for one copy of $W$, **121,229**.

```powershell
Get-Content -Raw OddGreedy/wordCounts.cjs | node -
```

For the other standalone scripts, substitute the filename. The exception is `audit.cjs`, which uses definitions from `frontier.cjs`. Pass them to one Node process in this order.

```powershell
Get-Content OddGreedy/frontier.cjs,OddGreedy/audit.cjs | node -
```

On macOS or Linux, use `node OddGreedy/wordCounts.cjs` or `cat OddGreedy/frontier.cjs OddGreedy/audit.cjs | node -`. A failed assertion stops the script. Some exhaustive checks take several minutes. A successful run checks the finite calculation described in the corresponding report. The general termination question is still open here.

The odd greedy Lean files use the Lean standard library and are separate from the Lake targets below. With the pinned Lean version on your path, check a file directly. For example, these verify the equality witnesses and the abstract induction behind the frequency bound.

```sh
lean OddGreedy/Sharpness.lean
lean OddGreedy/CoverArgument.lean
```

For the six-period search, [SixBlocks.lean](OddGreedy/SixBlocks.lean) repeats the enumeration using Lean's native compiler. Its theorem `survivor_terminates` separately proves in the Lean kernel that the surviving input takes 48 exact greedy steps and then finishes in two more subtractions. [PrimeTest.lean](OddGreedy/PrimeTest.lean) proves several lemmas used in the prime and series arguments.

The reports give the other commands, including the PowerShell setup for a local Elan installation. They specify which arguments are written proofs, which calculations use native evaluation and which results the Lean kernel checks directly. A full formal solution would need a Lean theorem about the greedy algorithm itself, including proofs that any computational reductions cover every required case.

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

## Verify the Frankl and modular arithmetic proofs

With Git and [Elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build Counterexamples FranklOddGlobal FranklFiveComplete
```

The two Frankl targets import the remaining eight modules between them. Running `lake build` alone checks only `Counterexamples`.

The Lean version is pinned in [lean-toolchain](lean-toolchain). Lake reads the module paths from [lakefile.toml](lakefile.toml) and the dependency revisions from [lake-manifest.json](lake-manifest.json).
