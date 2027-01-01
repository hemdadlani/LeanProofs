# Contents

[Home](README.md) · [History](history.md) · [Lean build guide](lean/README.md) · [Experiment guide](experiments/README.md)

## 001. Odd greedy Egyptian fractions

**Number theory.** [Erdős problem 282](https://www.erdosproblems.com/282) asks whether repeatedly subtracting the largest admissible odd unit fraction always terminates. The [project overview](preprints/OddGreedy/README.md) introduces the repeating numerator word $W=(8,11,16,13,16,11,8,13)$.

Start with the [main report](preprints/OddGreedy/report.md) for the frequency theorem and the development of the problem. For the strongest finite bound, go directly to [the decreasing gcd](preprints/OddGreedy/ReturnGcd.md). The other papers below are grouped by the question they address.

### Which patterns can persist?

| Manuscript | Main result | Supporting materials |
| --- | --- | --- |
| [Sharp frequency bounds and periodic patterns](preprints/OddGreedy/report.md) | Bounds the number of terms with small numerators and describes equality cases. | [Lean induction](lean/OddGreedy/CoverArgument.lean) · [Witnesses](lean/OddGreedy/Sharpness.lean) |
| [Counting long runs](preprints/OddGreedy/Sparsity.md) | Counts possible starts for long runs of small numerators. | [Lean](lean/OddGreedy/Segments.lean) · [Counts](experiments/OddGreedy/wordCounts.cjs) |
| [Periodic tails through numerator 43](preprints/OddGreedy/Recurrence.md) | Classifies eight possible repeating patterns in this range. | [Lean](lean/OddGreedy/LocalCycles.lean) · [Search](experiments/OddGreedy/recurrence43.cjs) |

### What can prime factors detect?

| Manuscript | Main result | Supporting materials |
| --- | --- | --- |
| [Prime delays](preprints/OddGreedy/PrimeDelay.md) | Bounds the first occurrence of a prime divisor. | [Lean](lean/OddGreedy/PrimeDelay.lean) · [Checks](experiments/OddGreedy/primeDelay.cjs) |
| [Long reflected returns](preprints/OddGreedy/LongReturns.md) | Separates prime products by entry step and period, gives sharp thresholds for two binary valuations and predicts the [next record](preprints/OddGreedy/LongReturns.md#the-exact-next-record-index). | [Lean induction](lean/OddGreedy/LongReturns.lean) · [Finite checks](experiments/OddGreedy/longReturns.cjs) |
| [Early record window](preprints/OddGreedy/RecordWindow.md) | Bounds the advance and shows [why the upper score matters](preprints/OddGreedy/RecordWindow.md#both-scores-can-occur-together). | [Finite checks](experiments/OddGreedy/longReturns.cjs) |
| [Limits of prime tests](preprints/OddGreedy/PrimeTest.md) | Shows how prime restrictions can persist after an invalid choice. | [Lean](lean/OddGreedy/PrimeTest.lean) · [Examples](experiments/OddGreedy/rationalContinuation.cjs) |
| [Overlapping windows](preprints/OddGreedy/ProductRuns.md) | Realizes arbitrary finite strings of continuing observations and derives a polynomial test. | [Lean](lean/OddGreedy/ProductRuns.lean) · [Construction](experiments/OddGreedy/productRuns.cjs) |
| [Square divisibility](preprints/OddGreedy/Polynomial.md) | Factors polynomial jumps and studies two families of primes. | [Lean](lean/OddGreedy/PolynomialSteps.lean) · [Audit](experiments/OddGreedy/polynomialAudit.c) |
| [A gap between prime products](preprints/OddGreedy/PrimeGap.md) | Separates genuine runs from failed continuations by a ratio. | [Lean](lean/OddGreedy/PrimeGap.lean) · [Checks](experiments/OddGreedy/primeGap.cjs) |
| [Return ratios at every lag](preprints/OddGreedy/ReturnRatios.md) | Proves a conditional limit inferior of one at each fixed lag and a sharp uniform gap after failure. | [Lean row and constant checks](lean/OddGreedy/ReturnRatios.lean) |

### Can one integer sustain the pattern forever?

| Manuscript | Main result | Supporting materials |
| --- | --- | --- |
| [Fourier decay at 13](preprints/OddGreedy/Fourier13.md) | Bounds how many starts can avoid a small ratio. | [Lean](lean/OddGreedy/Fourier13.lean) · [Checks](experiments/OddGreedy/fourier13.cjs) |
| [Joint restrictions](preprints/OddGreedy/JointPrimes.md) | Combines 2, 11 and 13 to exclude starts through $10^{38}$ in the checkpoint coordinate. | [Lean](lean/OddGreedy/JointPrimes.lean) · [Forward search](experiments/OddGreedy/jointSieve.c) · [Audit](experiments/OddGreedy/jointAudit.c) |
| [A decreasing gcd](preprints/OddGreedy/ReturnGcd.md) | Determines the sharp first failure bound of 68 in that interval. The unrestricted case remains open. | [Lean](lean/OddGreedy/ReturnGcd.lean) · [Checks](experiments/OddGreedy/returnGcd.cjs) · [Reproduction](preprints/OddGreedy/ReturnGcd.md#52-reproduction-and-verification-boundary) |
| [Sharp windows for return numerators](preprints/OddGreedy/DropWindows.md) | Reduces the window at 11 from ten periods to seven and gives finite witnesses for all three primes. | [Lean](lean/OddGreedy/DropWindows.lean) · [Witness checks](experiments/OddGreedy/dropWindows.cjs) |
| [Fixed representatives](preprints/OddGreedy/FixedStarts.md) | Every passing prefix has descendants that hold their value for arbitrarily many periods before failing. | [Lean arithmetic](lean/OddGreedy/FixedStarts.lean) |
| [Fourier decay at 11](preprints/OddGreedy/Fourier11.md) | Gives longer finite delays in any prescribed residue class modulo a number coprime to 286. | [Lean arithmetic](lean/OddGreedy/Fourier11.lean) · [Branches](experiments/OddGreedy/fourier11.cjs) · [Independent audit](experiments/OddGreedy/fourier11Audit.cjs) |
| [Arbitrary progressions](preprints/OddGreedy/Progressions.md) | Bounds possible infinite starts by $17X^{0.26959}$ among $X$ terms and excludes nonconstant short averages. | [Lean arithmetic](lean/OddGreedy/Progressions.lean) |
| [Real power targets](preprints/OddGreedy/PowerTargets.md) | Separates passing and failing checkpoints by distance to two residue classes and gives an equivalent approximation criterion. | [Lean constants and arithmetic](lean/OddGreedy/PowerTargets.lean) |
| [Three error patterns](preprints/OddGreedy/ThresholdTwo.md) | Classifies finite words at defect bound two and rules out eventually periodic phase-5 residues modulo 169 in an infinite run. | [Lean obstruction](lean/OddGreedy/ThresholdTwo.lean) · [Residues and examples](experiments/OddGreedy/thresholdTwo.cjs) |
| [Sharp agreement at 11](preprints/OddGreedy/ElevenAgreement.md) | Proves a sharp initial agreement bound from five base-11 digits at phase 7 and explains why four do not suffice. | [Lean induction](lean/OddGreedy/ElevenAgreement.lean) · [Residue check](experiments/OddGreedy/elevenAgreement.cjs) |
| [Nine binary digits](preprints/OddGreedy/BinaryAgreement.md) | Determines the phase-0 observation width and proves simultaneous sharpness at 2, 11 and 13 for finite runs. | [Lean table and induction](lean/OddGreedy/BinaryAgreement.lean) · [Integer examples](experiments/OddGreedy/binaryAgreement.cjs) |
| [Repeated observations](preprints/OddGreedy/Matching.md) | Bounds occurrences of the same observations below a given phase-5 entry size. | Written proof |
| [Spacing of exact matches](preprints/OddGreedy/ExactMatching.md) | Gives a spacing bound and a congruence for repeated observations in one zero-defect run. | [Modular check](experiments/OddGreedy/exactMatching.cjs) |
| [Least start at a fixed gap](preprints/OddGreedy/FixedGap.md) | Determines the exponential growth rate of the least start for matching words, including matches of prescribed least period. | [Construction and replay](experiments/OddGreedy/fixedGap.cjs) |
| [Long returns at varying gaps](preprints/OddGreedy/MovingGap.md) | Bounds the number of later matches from one position whose lengths exceed a fixed fraction of the logarithm of the later value. | Written proof using quantitative Roth |
| [Long returns across all pairs](preprints/OddGreedy/ReturnPairs.md) | Allows both positions to vary and bounds every positive power sum of normalized match lengths and local divisibility by an iterated logarithm. | [Lean word lemmas](lean/OddGreedy/ReturnPairs.lean) |
| [Separated segments of matches](preprints/OddGreedy/ReturnSpacing.md) | Eventually, nearby long matches must be shifts of one match. The next segment begins beyond an exponential gap in the later index. | [Lean alignment lemma](lean/OddGreedy/ReturnPairs.lean) |
| [Returns at a single prime](preprints/OddGreedy/LocalSpacing.md) | Counts exceptional later values at fixed gap beyond an initial range across all runs. Proves separation for each prime. | [Lean valuation and gap implications](lean/OddGreedy/ReturnPairs.lean) |
| [Simultaneous returns](preprints/OddGreedy/JointReturns.md) | Determines the asymptotic size of the least start under a fixed list of divisibility requirements and characterizes compatible local periods. | [Lean period lemma](lean/OddGreedy/ReturnPairs.lean) |

## 002. Frankl’s union-closed sets conjecture

**Combinatorics.** The [project overview](lean/Frankl/README.md) describes the assumptions and examples.

| Manuscript | Main result | Supporting materials |
| --- | --- | --- |
| [Six exterior points](preprints/Frankl/SixExterior.md) | Extends the five-point theorem by counting traces in two ways. | [Trace checks](experiments/Frankl/sixExterior.cjs) |
| [Seven exterior points](preprints/Frankl/SevenExterior.md) | Forces every triple of a counterexample to have a disjoint member of size at least eight. | [Lean arithmetic](lean/Frankl/SevenExterior.lean) · [Independent check](experiments/Frankl/sevenExterior.cjs) |
| [Eight exterior points](preprints/Frankl/EightExterior.md) and [small average traces](preprints/Frankl/LowTraces.md) | Raises the required disjoint member size to nine by two finite searches. | [Lean arithmetic](lean/Frankl/EightExterior.lean) · [High means](experiments/Frankl/eightExterior.cjs) · [Low means](experiments/Frankl/lowTraces.cjs) |
| [Comparable disjoint members](preprints/Frankl/Comparable.md) | Proves abundance for arbitrarily many exterior points when a nonempty disjoint member of size at most seven is comparable with all the others. | [Trace arithmetic](experiments/Frankl/comparable.cjs) |
| [Erasing one point of a rare triple](preprints/Frankl/OddTraces.md) | Reduces a hypothetical odd counterexample with two lost images by at least six members. | [Lean counting lemmas](lean/Frankl/OddTraceCounts.lean) |
| [Three collisions](preprints/Frankl/Descent.md) | Restricts three collisions in a minimum counterexample to two nested remainders with critical markers. | [Lean arithmetic](lean/Frankl/Descent.lean) |
| [Deleting several remainders](preprints/Frankl/BlockDeletion.md) | With three collisions, at least one of the two single-marker overlaps must have size four or larger. | [Lean counting and union lemmas](lean/Frankl/BlockDeletion.lean) |
| [Excess one](preprints/Frankl/ChainClosure.md) and [excess two](preprints/Frankl/ExcessTwo.md) | Excludes two of the three parameter triples at overlap four. | [Lean closure argument](lean/Frankl/ChainClosure.lean) · [Lean arithmetic](lean/Frankl/ExcessTwo.lean) |
| [Excess three](preprints/Frankl/ExcessThree.md) | Excludes the last case at overlap four, forcing an overlap of at least five under the three-collision hypothesis. | [Lean arithmetic](lean/Frankl/ExcessThree.lean) |
| [A second high member](preprints/Frankl/FifthOverlap.md) | At overlap five, at least two of the three shared remainders contain the full block $W$. Also covers a class of larger overlaps. | [Lean arithmetic](lean/Frankl/FifthOverlap.lean) |
| [Overlap at least six](preprints/Frankl/OverlapSix.md) | Excludes overlap five by treating [three high members](preprints/Frankl/ThreeHigh.md) and two high members with [excess one](preprints/Frankl/ExcessOneFive.md) or [excess two](preprints/Frankl/TwoHigh.md). | [Lean arithmetic](lean/Frankl/OverlapSix.lean) |
| [Excess one at arbitrary overlap](preprints/Frankl/UniformExcess.md) | Restricts the high members for any overlap and excludes excess one [at overlap six](preprints/Frankl/SixSplit.md). | [Lean arithmetic](lean/Frankl/UniformExcess.lean) |
| [Excess two at arbitrary overlap](preprints/Frankl/ChainExcessTwo.md) | Excludes nested collisions when exactly two are high and the excess is two. | [Lean arithmetic](lean/Frankl/ChainExcessTwo.lean) |
| [Incomparable collisions](preprints/Frankl/Incomparable.md) | A [common layer](preprints/Frankl/CommonLayer.md) forces overlap at least nine when exactly two collisions are high and the excess is two. | [Lean arithmetic](lean/Frankl/CommonLayer.lean) |
| [Repeated traces](preprints/Frankl/TraceCredit.md) | Excludes an [empty opposite difference](preprints/Frankl/EmptyDifference.md) and raises the bound from nine to 42 for two high collisions at excess two. | [Lean arithmetic](lean/Frankl/TraceCredit.lean) |
| [A forced split](preprints/Frankl/Blockers.md) | A [deletion test](preprints/Frankl/PartialDeletion.md) forces at least six partial remainders and raises the required overlap to 132 when exactly two collisions are high and the excess is two. | [Closure and counts](lean/Frankl/Blockers.lean) · [Block restriction and arithmetic](lean/Frankl/PartialDeletion.lean) |
| [Restricting high traces](preprints/Frankl/TraceRestriction.md) | A uniform frequency bound excludes two boundary values and raises the conditional overlap bound to 134. | [Lean](lean/Frankl/TraceRestriction.lean) · [Four-point experiment](experiments/Frankl/traceWeights.cjs) |
| [Matching repeated traces](preprints/Frankl/WeightFibres.md) | Proves the weighted inequality under a matching condition for all overlap sizes. | [Lean](lean/Frankl/WeightFibres.lean) · [Experiment](experiments/Frankl/weightFibres.cjs) |
| [Multiple lifts](preprints/Frankl/WeightedProof.md) | Enlarges the trace family and bounds how many remainders must share a trace. | [Lean arithmetic](lean/Frankl/WeightedProof.lean) |
| [Covering the lifts](preprints/Frankl/Dominance.md) | A second frequency comparison raises the conditional overlap bound to 3240 for two high collisions and excess two. | [Lean arithmetic](lean/Frankl/Dominance.lean) |
| [Excess at most two forces three high collisions](preprints/Frankl/LiftContradiction.md) | Excludes one or two high collisions at every overlap for excess one or two. | [Lean structural lemmas and arithmetic](lean/Frankl/LiftContradiction.lean) |
| [Excess one is impossible](preprints/Frankl/NoExcessOne.md) | Proves excess at least two for every permitted trim in the three-collision setting. | [Lean closure lemmas and arithmetic](lean/Frankl/NoExcessOne.lean) |
| [Three high collisions with a shared low remainder](preprints/Frankl/ThreeHighLifts.md) | Excludes excess two for incomparable proper collisions when both overlaps contain the smaller double-marker remainder. | [Lean structural lemmas and arithmetic](lean/Frankl/LiftContradiction.lean) |
| [Excess two forces a chain](preprints/Frankl/LowMarker.md) · [Unlabelled case](preprints/Frankl/LowUnlabelled.md) | Removes the shared remainder assumption for incomparable collisions at every overlap size. | [Lean closure and counting lemmas](lean/Frankl/MissingLow.lean) |
| [Nested chain](preprints/Frankl/NestedChain.md) · [Entirely high shorter overlap](preprints/Frankl/NestedShort.md) | Locates a low member containing the complement of the smallest collision and restricts the shorter overlap in one orientation. | [Lean implications](lean/Frankl/NestedChain.lean) |
| [Slack two](preprints/Frankl/NestedTwo.md) · [Forced extra hit](preprints/Frankl/NestedThree.md) · [Pairs of lifts](preprints/Frankl/NestedPairs.md) · [Final deletion](preprints/Frankl/NestedEnd.md) | Excludes excess two at every overlap size when both overlaps contain the low remainder of the double-marker layer. | [Lean implications and arithmetic](lean/Frankl/NestedChain.lean) |
| [Excluding a single common point](preprints/Frankl/OneCommon.md) | At excess two with low members in both overlaps, at least two points of the intersection are common to the side with a low unlabelled member. | [Lean arithmetic](lean/Frankl/NestedChain.lean) |
| [A common partner and three hits](preprints/Frankl/CommonPartner.md) | Forces at least three common points and a critical point with exactly three hits on the longer side in the same setting. | [Lean arithmetic](lean/Frankl/NestedChain.lean) |
| [Trimming the high members](preprints/Frankl/TrimHigh.md) | With exactly three collisions, excess two forces the shorter overlap to be entirely high. | [Lean closure and counting lemmas](lean/Frankl/NestedChain.lean) |
| [Coverage on the longer side](preprints/Frankl/ShortCoverage.md) | Every member of the longer side must then contain the complement of the middle collision in the top remainder. | [Lean arithmetic](lean/Frankl/NestedChain.lean) |
| [A trim inside the middle collision](preprints/Frankl/TrimMisses.md) | At most one trim member can escape the middle collision, and it can be replaced without changing the excess. | [Lean downset lemma](lean/Frankl/NestedChain.lean) |
| [Erasing the high block](preprints/Frankl/EraseHigh.md) | Forces at least four losses in the top layer and at least seven across that layer and the longer projected side. | [Lean implications](lean/Frankl/NestedChain.lean) |
| [Three deletions after erasure](preprints/Frankl/SevenLosses.md) | Raises the minimum losses to five in the top layer and eight across both layers. | [Lean arithmetic](lean/Frankl/NestedChain.lean) |
| [Variable deletion](preprints/Frankl/VariableDeletion.md) | Gives a criterion at arbitrary loss counts when a point has only one base loss. Also excludes five losses in the top layer with three on the longer side. | [Lean closure and arithmetic](lean/Frankl/NestedChain.lean) |
| [Five base losses](preprints/Frankl/FiveLosses.md) | In both remaining cases every point exceeding the new threshold hits the same two pairs in the base and the longer single layer. | [Lean supply bound](lean/Frankl/NestedChain.lean) |
| [Excluding five base losses](preprints/Frankl/TwoPairs.md) | Forces a specific arrangement of five pairs and rules it out by choosing the balancing deletions again. At least six base losses are necessary. | [Lean counting and incidence lemmas](lean/Frankl/NestedChain.lean) |

### Formal results

| Formalization | Result |
| --- | --- |
| [Definitions](lean/Frankl/Frankl.lean) | Defines abundance and counts occurrences. |
| [Five exterior elements](lean/Frankl/FranklFiveComplete.lean) | Proves abundance when the union of members disjoint from a chosen three-element member has size at most five. |
| [Odd families](lean/Frankl/FranklOddGlobal.lean) | Reduces the full conjecture to a restricted statement about odd-sized families. |
| [An auxiliary counterexample](lean/Frankl/FranklOdd.lean) | Refutes a stronger collision claim and checks abundance in the example. |

## 003. Modular arithmetic

**Algebra.** [Zero divisors modulo 20](lean/Counterexamples.lean) gives a small standalone Lean example. Both 4 and 5 are nonzero modulo 20, while their product is zero.
