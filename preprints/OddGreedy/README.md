# Odd greedy Egyptian fractions

[Erdős problem 282](https://www.erdosproblems.com/282) asks whether the following process always stops. Start with a reduced fraction between 0 and 1 whose denominator is odd. Subtract the largest unit fraction $1/q$ that fits, with $q$ odd and unused. Reduce the remainder and repeat. For example, $5/9$ gives $5/9 - 1/3 = 2/9$, then $2/9 - 1/5 = 1/45$, then zero.

The project studies the **numerators of the reduced remainders**. A central example is the repeating sequence

```math
W=(8,11,16,13,16,11,8,13).
```

We can choose a different starting denominator for each requested number of repetitions. Whether **one fixed denominator** can make this continue forever remains open here. The reports distinguish finite experiments, computer-assisted arguments and results checked in Lean.

- [Real power targets](PowerTargets.md) gives an equivalent test for infinite repetition from a fixed start using distances to two residue classes. It explains the remaining obstacle for transcendental bases.
- [Three error patterns](ThresholdTwo.md) classifies finite runs at the first nonzero error threshold. Only the all-zero pattern describes exact repetition.
- [Sharp agreement at 11](ElevenAgreement.md) shows how five base-11 digits observed at phase 7 determine increasingly many initial digits, even with defects of size two. Four digits do not suffice.
- [Nine binary digits](BinaryAgreement.md) gives a sharp threshold for phase-0 observations and combines it with the bounds at 11 and 13 for a single starting integer.
- [Spacing of exact matches](ExactMatching.md) combines the agreement bounds with a congruence depending on the starting value and the gap between occurrences.
- [Least start at a fixed gap](FixedGap.md) proves a sharp exponential growth rate for the smallest starting integer that permits two matching words at fixed positions.
- [Long returns at varying gaps](MovingGap.md) bounds how often a fixed position can match a later position for a substantial fraction of the later integer's digit length.
- [Long returns across all pairs](ReturnPairs.md) allows both positions to move. Every positive power sum of normalized match lengths grows at most as an iterated logarithm.
- [Separated segments](ReturnSpacing.md) shows that sufficiently late long matches near one another must all have the same gap.
- [Returns at a single prime](LocalSpacing.md) counts exceptional values at a fixed gap across all starting integers beyond an initial range of positions. It also separates long returns for each prime.
- [Simultaneous returns](JointReturns.md) determines how the largest required valuation at each prime contributes to the least starting integer for fixed pairs of positions.

- [Return ratios at every lag](ReturnRatios.md) shows that for an infinite run the normalized ratio must come arbitrarily close to one from above for each fixed lag. After failure, every sufficiently late eight-step window has a small ratio at every lag.
- [Fixed starts](FixedStarts.md) shows that every passing prefix has deeper descendants whose own representatives stay unchanged for arbitrarily long finite runs. The original representative may fail immediately. For example, $G_0(2)=2288$ but $G_1(2)=1$. [Fourier decay at 11](Fourier11.md) strengthens the delay bound and lets us prescribe a residue class for the starting integer.
- [Arbitrary progressions](Progressions.md) bounds the possible infinite starts in any arithmetic progression and shows that three distinct equally spaced starts cannot all survive.
- [Long reflected returns](LongReturns.md) assigns separate prime factors to the step of entry and the cycle length modulo each prime. It also bounds how closely two large powers of two can occur at distinct prime lags.
- [Sharp windows](DropWindows.md) reduces the 11-adic bound from ten periods to seven and gives examples showing that each width is necessary for the specified comparisons.
- [Research report](report.md) covers the conjecture, earlier work, proofs and experiments. See §11 for $W$ and §21 for the sharp frequency bounds.
- [Counting long runs](Sparsity.md) explains how rare the starting denominators are for long repetitions of $W$.
- [Classification through numerator 43](Recurrence.md) gives the eight basic patterns that can repeat arbitrarily many times within that range.
- [Prime factors in a repeating pattern](PrimeDelay.md) bounds how late a prime can first divide a chosen denominator and explains the cutoff at step 751 for $W$ and primes up to 10,000.
- [Can prime factors rule out an infinite run?](PrimeTest.md) shows why these bounds alone miss failures of integrality. A separate search excludes an infinite run starting at phase zero from $8/d$ for odd $`12\lt d\le10^{29}`$.
- [The 13-step test](report.md#25-two-products-of-choices-and-a-sharp-13-step-test) uses four choices to rule out an infinite family of starts after exactly 12 transitions. [PairProducts.lean](../../lean/OddGreedy/PairProducts.lean) proves the required congruences from the exact denominator updates.
- [Overlapping windows](ProductRuns.md) shows why every finite ordering of 32 continuing residue pairs is possible. It also gives a polynomial test for an infinite repetition and an [8,206-step example](../../lean/OddGreedy/productStart.txt).
- [Square divisibility and the polynomial search](Polynomial.md) proves a restriction on every integral jump and excludes integer orbits for $0\le z\le5\cdot10^{32}$, starting at $13/(205+286z)$. [PolynomialSteps.lean](../../lean/OddGreedy/PolynomialSteps.lean) checks the divisibility lemmas and the five seventh-iterate examples.
- [Comparing the two prime products](PrimeGap.md) shows why disjoint prime factors alone cannot exclude an infinite repetition. A normalized ratio stays above 1 on a genuine infinite run. After failure it drops below $2^{-80}$ in every sufficiently late eight-step window. [PrimeGap.lean](../../lean/OddGreedy/PrimeGap.lean) proves the integer inequality behind the first bound and checks the finite cases for the second.
- [Counting starts that avoid a low ratio](Fourier13.md) gives a bound of $6X^{0.26961}$ possible exceptions among any $X$ consecutive starts. A Fourier estimate for the admissible residues at 13 improves the previous counting exponent. [Fourier13.lean](../../lean/OddGreedy/Fourier13.lean) verifies the finite calculations.
- [Combining 2, 11 and 13](JointPrimes.md) excludes infinite repetition for $0\le z\le10^{38}$ at the first 13. The [forward sieve](../../experiments/OddGreedy/jointSieve.c) and [backward audit](../../experiments/OddGreedy/jointAudit.c) found the same 59 finalists. [Lean](../../lean/OddGreedy/JointPrimes.lean) checks the local conditions and the eventual failure of each. The note also gives a uniform counting bound without a cutoff.
- [A decreasing gcd for a fixed start](ReturnGcd.md) combines all three prime tests. The gcd of 2288 with the reduced numerator of $(D_{8s}+224)^2+143$ divides its previous value. A start survives exactly when this gcd stays at 2288. Each passing residue class keeps exactly one in 40,898 extensions. [Lean](../../lean/OddGreedy/ReturnGcd.lean) checks the integer gcd argument, the local congruences and the combinatorial bounds for a second test.
- [The sharp finite bound](ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure) improves the first failure bound from 85 to **68** for $0\le z\le10^{38}$. Exactly two starts pass through 67. Both fail at 68. The two C searches agree on all eight starts with maximal eighth gcd, and Lean replays them individually.


[Run the experiments](../../experiments/README.md) | [Catalogue](../../CONTENTS.md)
