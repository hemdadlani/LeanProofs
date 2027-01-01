# History

[Home](README.md) · [Contents](CONTENTS.md)

Entries follow the date work reached `main` in Pacific time. Each day's section grows as more results merge.

## 31 December 2026

### Frankl’s union-closed sets conjecture

- [The shape of five losses](preprints/Frankl/TwoPairs.md) excludes $(5,4)$ and $(5,5)$, forcing at least six base losses in the three-collision, excess-two setting. [Lean](lean/Frankl/NestedChain.lean) checks the incidence implication, supply and slack bounds. The structure of the pairs, rebalancing and final deletion are written proofs.

- With [five base losses](preprints/Frankl/FiveLosses.md), any point exceeding the threshold after erasure and balancing must hit exactly two distinct pairs, the same in the base and the longer single layer. [Lean](lean/Frankl/NestedChain.lean) checks the supply inequality. The deletion and frequency arguments are written. Both $(5,4)$ and $(5,5)$ remain open.

- [Variable deletion](preprints/Frankl/VariableDeletion.md) gives a criterion for any number of losses when a point has only one base loss. In the three-collision, excess-two setting it rules out $(n,i)=(5,3)$ by applying the same idea to the longer side. [Lean](lean/Frankl/NestedChain.lean) checks nonregeneration and the final arithmetic. The fibre and frequency arguments are written.

- In the three-collision, excess-two case, [three deletions after erasure](preprints/Frankl/SevenLosses.md) force at least five losses in $P$ and at least eight across $P$ and $\widehat X$. [Lean](lean/Frankl/NestedChain.lean) checks the exceptional shortage, slack and final arithmetic. The choices of remainders and closure arguments are written.

- With three collisions and excess two, [trim replacement](preprints/Frankl/TrimMisses.md) allows a trim entirely inside $J$. [Erasing the high block](preprints/Frankl/EraseHigh.md) forces at least four losses in $P$ and at least seven across $P$ and the longer projected side. [Lean](lean/Frankl/NestedChain.lean) checks the downset swap, two implications about erasure and numerical bounds. The existence and counting arguments are written.

- [Coverage on the longer side](preprints/Frankl/ShortCoverage.md) forces every member of $X$ to contain $H\setminus J$ at excess two with three collisions. The [shorter overlap restrictions](preprints/Frankl/NestedShort.md) therefore apply to every remaining case. [Lean](lean/Frankl/NestedChain.lean) checks the supply, restoration and frequency inequalities. The structural proof is written.

- [Trimming the high members](preprints/Frankl/TrimHigh.md) excludes excess two whenever both overlaps have low members in the three-collision setting. The shorter overlap must now be entirely high. [Lean](lean/Frankl/NestedChain.lean) checks closure, a hit implication and numerical bounds. The construction, use of minimality and counts are written proofs.

- [A common partner and three hits](preprints/Frankl/CommonPartner.md) forces the longer side into its partner at excess two when both overlaps have low members. This gives at least three common points, $|R\cap L|\ge7$ and a critical point with only three hits on the longer side. [Lean](lean/Frankl/NestedChain.lean) checks numerical implications. The structural proof is written.

- [Excluding a single common point](preprints/Frankl/OneCommon.md) forces at least two common points on the $Y$ side at every overlap size when both overlaps have low members at excess two. Together with four omitted points this gives $|R\cap L|\ge6$. [Lean](lean/Frankl/NestedChain.lean) checks three numerical steps. The deletions and frequency counts are written arguments.

- A [frequency comparison](preprints/Frankl/NestedChain.md#when-the-high-overlap-member-is-unique) shows that if the $Y$ overlap has only one high member, at least two points of $R\cap L$ are common to $Y$. This written refinement excludes that branch whenever only one point is common, including the five-point case.

- The [trace argument](preprints/Frankl/NestedChain.md#a-restriction-at-every-size) raises the lower bound on $|R\cap L|$ to five at excess two when both overlaps have low members. The revised written proof works at every size. At least four points in this intersection are each omitted by some member of $Y$, and at least one belongs to every member of $Y$.

### Odd greedy Egyptian fractions · Erdős #282

- [Simultaneous returns](preprints/OddGreedy/JointReturns.md) determines the exponential scale of the least start for fixed lists of pairs at the three primes and describes compatible local periods. [Lean](lean/OddGreedy/ReturnPairs.lean) checks propagation of agreement over a common period. The approximation and construction arguments are written.

- [Returns at a single prime](preprints/OddGreedy/LocalSpacing.md) counts exceptional values across all runs at a fixed gap beyond an initial range, and proves separation at each prime. [Lean](lean/OddGreedy/ReturnPairs.lean) checks the valuation comparison and the integer gap given divisibility. The periodic target construction and approximation bounds are written.

- [Separated segments](preprints/OddGreedy/ReturnSpacing.md) shows that, for a fixed positive threshold, sufficiently late large matches are unique at each later position and nearby ones are consecutive shifts. [Lean](lean/OddGreedy/ReturnPairs.lean) checks the alignment of the earlier copies. The proof of separation uses the written fixed-gap estimate and gives no explicit cutoff.

- [Counting all pairs](preprints/OddGreedy/ReturnPairs.md) bounds the sums of every positive power of the normalized match lengths and of the normalized logarithms of the parts of differences supported on $2,11,13$ by $O_q(1+\log^* N)$. [Lean](lean/OddGreedy/ReturnPairs.lean) checks the first mismatch and common endpoint arguments for words, including finite boundaries. The counting and recurrence arguments are written.

- [Long returns at varying gaps](preprints/OddGreedy/MovingGap.md) bounds the number of later matches from a fixed position relative to the later integer's digit length. The normalized lengths have uniformly bounded sums of powers for every exponent above $1/4$. This written argument uses Gross's quantitative Roth theorem and has no Lean formalization.

- [Least start at a fixed gap](preprints/OddGreedy/FixedGap.md) proves that for two fixed positions, the smallest starting integer permitting a match of length $t$ grows as $20939776^{t+o(t)}$, even with prescribed least period equal to the gap. The written proof uses the Subspace Theorem. A [construction and replay](experiments/OddGreedy/fixedGap.cjs) checks 21 witnesses through length 64. There is no Lean formalization of this estimate.

- [Spacing of exact matches](preprints/OddGreedy/ExactMatching.md) strengthens the agreement at 11 for zero defects and shows that the difference between matching phase-7 values in one run is divisible by the square of the earlier value times the agreement modulus. The written proof also gives a congruence involving the gap in blocks. A [modular check](experiments/OddGreedy/exactMatching.cjs) tests that congruence in 4,180 cases.

- [All four classes can occur](preprints/OddGreedy/Matching.md#all-four-classes-can-occur) proves sharpness across four finite runs with zero defects and arbitrarily long finite continuations. This written result leaves recurrence within one run open.

- [Repeated observations](preprints/OddGreedy/Matching.md) bounds the phase-5 entries for a fixed word of three simultaneous observations per block by four residue classes. The written proof gives a height bound for five occurrences on an increasing tail.

## 30 December 2026

### Frankl’s union-closed sets conjecture

- A [count of traces in the nested case](preprints/Frankl/NestedChain.md#a-size-bound-when-both-overlaps-have-low-members) first gave three points in the intersection of the smallest collision with $L$ when both overlaps have low members at excess two. Cross coverage raises the bound to four. With only three points, the loss list would require six low members where at most four fit. This is a written corollary.

- With exactly three collisions, [excess is at least three when both overlaps contain the low remainder](preprints/Frankl/NestedEnd.md). Assuming excess two, the [slack bound](preprints/Frankl/NestedTwo.md) forces an [extra high hit](preprints/Frankl/NestedThree.md) and [at least 19 pairs of lifts](preprints/Frankl/NestedPairs.md). The pair count supplies a low member needed for the last deletion. [Lean](lean/Frankl/NestedChain.lean) checks selected implications and arithmetic under the counting hypotheses. The family constructions are written arguments.

- In the [remaining nested cases](preprints/Frankl/NestedChain.md), excess two forces a low unlabelled member containing $H\setminus R$. A [separate argument](preprints/Frankl/NestedShort.md) restricts an entirely high shorter overlap in one orientation. Both cases remain open in general.

### Odd greedy Egyptian fractions · Erdős #282

- [Nine binary digits](preprints/OddGreedy/BinaryAgreement.md) proves a sharp phase-0 agreement threshold and combines it with the bounds at 11 and 13. The [finite check](experiments/OddGreedy/binaryAgreement.cjs) replays four pairs of integer runs attaining all three exponents. [Lean](lean/OddGreedy/BinaryAgreement.lean) checks the pair table and the induction given the loss rules. The lifting and simultaneous sharpness arguments are written. The starting integers may depend on the length.

## 29 December 2026

### Frankl’s union-closed sets conjecture

- [Excess two forces a chain](preprints/Frankl/LowMarker.md) and [the unlabelled case](preprints/Frankl/LowUnlabelled.md) remove the assumption that both overlaps contain $L$. With exactly three collisions, excess two now requires three nested high remainders. The written proof restores up to two trimmed copies. [Lean](lean/Frankl/MissingLow.lean) verifies selected closure implications, the restoration bounds and the numerical contradictions under the counting hypotheses.

- [Three high collisions with a shared low remainder](preprints/Frankl/ThreeHighLifts.md) excludes excess two at every overlap size when the two proper collisions are incomparable and both overlaps contain $L$. The written argument restricts the lifts to both partner layers. [Lean](lean/Frankl/LiftContradiction.lean) checks the supply, slack and final arithmetic from the counting hypotheses.

- [Excluding excess one](preprints/Frankl/NoExcessOne.md) shows that every permitted trim in the three-collision setting has excess at least two, at every overlap size. The written proof restores one trimmed member and compares frequencies in two cases. [Lean](lean/Frankl/NoExcessOne.lean) verifies closure implications, changes in frequencies and both numerical contradictions from their counting assumptions. Excess two with three high collisions remains open in general.

### Odd greedy Egyptian fractions · Erdős #282

- [Sharp agreement at 11](preprints/OddGreedy/ElevenAgreement.md) proves a sharp bound for initial agreement from phase-7 observations at defect bound two. The [finite check](experiments/OddGreedy/elevenAgreement.cjs) enumerates entry residues and tests the exceptional four-window pattern. [Lean](lean/OddGreedy/ElevenAgreement.lean) checks the induction from the loss rules. Their derivation and the examples showing four digits are insufficient are written proofs.

- [Agreement at phase 5](preprints/OddGreedy/ThresholdTwo.md#what-a-fixed-start-determines) rules out eventually periodic residues modulo 169 for an infinite run at defect bound two. An [exhaustive check](experiments/OddGreedy/thresholdTwo.cjs) gives four disjoint entry classes per block. The agreement proof is written. Periodic defect sequences remain unresolved.

- [Three error patterns](preprints/OddGreedy/ThresholdTwo.md) classifies finite words in the perturbed recurrence with defects at most two in absolute value. The proof of finite realization uses lifting and the Chinese remainder theorem. [Lean](lean/OddGreedy/ThresholdTwo.lean) rules out the interior repeated pair from the return equations. [Exact checks](experiments/OddGreedy/thresholdTwo.cjs) verify the residue tables and examples at both endpoints. The starting integer can depend on the finite word.

## 28 December 2026

### Repository

- Compared source counts with GitHub previews. Switched the remaining display equations to unindented math blocks and separated inline math from link labels and adjacent words. These cases could leave visible LaTeX even when the formulas parsed locally.

### Frankl’s union-closed sets conjecture

- [Excess at most two forces three high collisions](preprints/Frankl/LiftContradiction.md) rules out the one-high and two-high cases at every overlap when the excess is one or two. The two-high proof compares frequencies on both projected traces and their original sets. This removes the earlier cutoff of 3240. [Lean](lean/Frankl/LiftContradiction.lean) checks structural lemmas and the numerical contradiction. The family constructions, counts and applications of minimality are written arguments. The general weighted inequality remains open.

- [Matching repeated traces](preprints/Frankl/WeightFibres.md) proves the proposed weighted frequency inequality when the matching size is at most the disagreement bound. A [four-point check](experiments/Frankl/weightFibres.cjs) tests the estimate on 1,841,108 pairs. [Lean](lean/Frankl/WeightFibres.lean) checks tagged closure and arithmetic.

- With three collisions, two high and excess two, [counting lifts](preprints/Frankl/WeightedProof.md) and [covering them by points](preprints/Frankl/Dominance.md) give $d_0\ge30$, $\gamma\ge512$ and $r\ge3240$ in a smallest counterexample. The family constructions and frequency comparisons are written arguments. Lean checks the [lift estimates](lean/Frankl/WeightedProof.lean) and [numerical bounds](lean/Frankl/Dominance.lean).

### Odd greedy Egyptian fractions · Erdős #282

- [Real power targets](preprints/OddGreedy/PowerTargets.md) give an equivalent test for an infinite repetition of $W$ from a fixed start. The written argument separates passing and failing checkpoints and explains why excluding algebraic bases leaves the question open. [Lean](lean/OddGreedy/PowerTargets.lean) checks constants, cancellations, denominator growth and parity.

## 27 December 2026

### Repository

- Repaired the equation numbers, comparison signs and operator names that caused rendering errors in the [odd greedy report](preprints/OddGreedy/report.md#4-construction-and-exact-counts) and other notes. [Routine verification](scripts/verify.cjs) checks for these patterns.

### Frankl’s union-closed sets conjecture

- [Restricting high traces](preprints/Frankl/TraceRestriction.md) rules out two boundary values and strengthens the conditional overlap bound to $4\gamma+94\ge134$. [Lean](lean/Frankl/TraceRestriction.lean) checks closure and arithmetic. The frequency counts and use of minimality are written. A [four-point search](experiments/Frankl/traceWeights.cjs) tests a stronger proposed inequality.

- For three collisions with exactly two high and excess two, [the forced split](preprints/Frankl/Blockers.md) and a [general deletion test](preprints/Frankl/PartialDeletion.md) raise the necessary overlap from 42 to $4\gamma+92\ge132$, where $\gamma$ counts the members meeting the triple only at the erased marker. [Lean](lean/Frankl/Blockers.lean) proves two closure lemmas and [checks](lean/Frankl/PartialDeletion.lean) block restriction and arithmetic. The full counting and minimality arguments are written.

### Odd greedy Egyptian fractions · Erdős #282

- [Return ratios](preprints/OddGreedy/ReturnRatios.md) extend the one-period test to every lag. A genuine infinite run would force a limit inferior of one at each fixed lag. The uniform bound after failure and the sharp 33-period window are written arguments. [Lean](lean/OddGreedy/ReturnRatios.lean) checks the residue tables, the reflection argument assuming nonperiodicity and the scaled minimum.

## 26 December 2026

### Repository

- [Audited both research programs](AUDIT.md), added [cross-checks](scripts/audit.cjs) and included the return, gcd and record replays in [routine verification](scripts/verify.cjs). The audit distinguishes AI review, finite computations and formal implications.

### Frankl’s union-closed sets conjecture

- [Lean examples](lean/Frankl/TraceCredit.lean) check that the numerical assumptions permit equality at 42. They do not construct a family. All three projections of the 27-member two-loss example passed the [finite check](scripts/audit.cjs).

- Excluded the [empty opposite difference](preprints/Frankl/EmptyDifference.md) at every overlap size. For exactly two high collisions and excess two, [repeated traces](preprints/Frankl/TraceCredit.md) raise the required overlap from nine to 42. The structural proofs are written. [Lean](lean/Frankl/TraceCredit.lean) checks four numerical implications.

### Odd greedy Egyptian fractions · Erdős #282

- Clarified the [fixed-start quantifiers](preprints/OddGreedy/README.md) and [first nonunit index](preprints/OddGreedy/ReturnGcd.md). An [independent modular replay](experiments/OddGreedy/recordAudit.cjs) checked 524,800 record comparisons on one long finite trajectory.

- Fixed failure propagation in the [forward](experiments/OddGreedy/jointSieve.c) and [backward](experiments/OddGreedy/jointAudit.c) C searches. The [reproduction instructions](preprints/OddGreedy/JointPrimes.md#5-reproduction-scope-and-open-question) now reject mismatched counts as well as mismatched finalists.

- Constructed [finite runs with simultaneous lookup scores](preprints/OddGreedy/RecordWindow.md#both-scores-can-occur-together) where ignoring the upper score gives an arbitrarily large delay. The proof is written and the [replay](experiments/OddGreedy/longReturns.cjs) checks 24 binary lifts.

## 25 December 2026

### Frankl’s union-closed sets conjecture

- For two high collisions and excess two, the [common layer](preprints/Frankl/CommonLayer.md) and [frequency comparison](preprints/Frankl/Incomparable.md) force at least seven high overlap copies and overlap at least nine. [Lean](lean/Frankl/CommonLayer.lean) checks arithmetic only. The structural arguments are written.

- [Excluded the chain](preprints/Frankl/ChainExcessTwo.md) for two high collisions and excess two at every overlap size. The deletion proof is written. [Lean](lean/Frankl/ChainExcessTwo.lean) checks supply, low counts and slack.

### Odd greedy Egyptian fractions · Erdős #282

- Reduced the next-record prediction to [two score lookups](preprints/OddGreedy/RecordWindow.md#two-exact-score-lookups). The [finite replay](experiments/OddGreedy/longReturns.cjs) checks 274,960 comparisons and finds eight early transitions requiring the upper score. The proof is written.

- Bounded [how early the next record can occur](preprints/OddGreedy/RecordWindow.md). The [finite replay](experiments/OddGreedy/longReturns.cjs) found equality in 21,938 early transitions. The proof is written.

## 22 December 2026

### Frankl’s union-closed sets conjecture

- In the three-collision setting, [excess one at any overlap](preprints/Frankl/UniformExcess.md) requires all three collisions to be high and at least four high overlap copies. A [written case split](preprints/Frankl/SixSplit.md) rules out excess one at overlap six. [Lean](lean/Frankl/UniformExcess.lean) checks the numerical implications. Larger excesses remain open at six.

### Odd greedy Egyptian fractions · Erdős #282

- Derived the [next strict record index](preprints/OddGreedy/LongReturns.md#the-exact-next-record-index) from earlier binary valuations, assuming the odd-integer segment continues. The written argument has [4,037,461 finite checks](experiments/OddGreedy/longReturns.cjs) through lag five. The new rule has no Lean proof yet.

## 21 December 2026

### Odd greedy Egyptian fractions · Erdős #282

- [Two large binary valuations](preprints/OddGreedy/LongReturns.md#when-two-large-valuations-determine-each-other) determine each other through the gcd of the lags. [Lean](lean/OddGreedy/LongReturns.lean) checks the induction from valuation hypotheses. A written construction proves sharpness, with [finite replays](experiments/OddGreedy/longReturns.cjs) through lag twelve.

### Frankl’s union-closed sets conjecture

- Excluded [all three remaining cases at overlap five](preprints/Frankl/OverlapSix.md). In a minimum counterexample three collisions force an overlap of at least six. The structural and deletion arguments are written proofs. [Lean](lean/Frankl/OverlapSix.lean) checks the numerical case split and selected inequalities.

## 20 December 2026

### Odd greedy Egyptian fractions · Erdős #282

- Tightened the [binary gap](preprints/OddGreedy/LongReturns.md#a-finite-gap-for-powers-of-two) using the gcd of the lags and proved an exact rule for multiples. The [local replay](experiments/OddGreedy/longReturns.cjs) checks six exact valuation drops.
- [Long reflected returns](preprints/OddGreedy/LongReturns.md) assigns prime divisors by entry step and exact period. Written proofs cover prime lags at a fixed step, each fixed lag of at least two periods on long finite segments, and a binary gap. [Finite checks](experiments/OddGreedy/longReturns.cjs) test the modular argument and binary comparisons.
- A [written leading digit law](preprints/OddGreedy/Progressions.md#differences-across-unrelated-prefixes) makes $x+2y+4z$ injective on triples of possible infinite survivors. The [recurrence check](experiments/OddGreedy/fourier13.cjs) tests all 4,095 local splits through depth 12.
- [Arbitrary progressions](preprints/OddGreedy/Progressions.md) bounds possible infinite starts by $17X^{0.26959}$ for every positive step and rules out three equally spaced survivors. Lean checks arithmetic and the last modular step. The Fourier argument is written.
- Extended the [count of residue classes admitting arbitrarily late finite failures](preprints/OddGreedy/Fourier11.md#counting-classes-at-unequal-local-depths) to every positive modulus. The [binary check](experiments/OddGreedy/binaryDepths.cjs) verified counts and equal multiplicities through two periods.

### Frankl’s union-closed sets conjecture

- Excluded $z=2$ for both remaining [overlap-five cases](preprints/Frankl/FifthOverlap.md#both-remaining-cases-need-a-further-high-overlap-copy) by comparing inclusion orders. [Lean](lean/Frankl/FifthOverlap.lean) checks the final frequency inequalities.
- The [second high member argument](preprints/Frankl/FifthOverlap.md) forces $s\ge2$ at overlap five, and for $r\ge6$ when $z=2$ and $l\ge r-3$. The set argument is written. [Lean](lean/Frankl/FifthOverlap.lean) checks the supply, balancing and final inequalities.
- Excluded [excess three](preprints/Frankl/ExcessThree.md#forcing-two-copies-on-side-b), the last case at overlap four. In a minimum counterexample three collisions now force an overlap of at least five. The deletion and layer arguments are written proofs. [Lean](lean/Frankl/ExcessThree.lean) checks the balancing and frequency arithmetic.
- Raised the [excess-three bound](preprints/Frankl/ExcessThree.md#six-additional-occurrences) from five to seven members of $C$ by a written frequency count. At equality $C\setminus D$ has maximum $R\cup W$.
- Excluded [excess one](preprints/Frankl/ChainClosure.md) and [excess two](preprints/Frankl/ExcessTwo.md) at overlap four, with Lean checks of selected steps. The remaining [excess-three case](preprints/Frankl/ExcessThree.md) requires a strict chain and at least five members of the $C$ layer by a written counting argument.
- In the [overlap-four case with excess one](preprints/Frankl/BlockDeletion.md#which-side-carries-the-minimal-high-remainders), a written argument forces all minimal high remainders outside $K$ in $D$ onto the same side and gives $\gamma\ge6$.

### Repository

Added a [pull request template](.github/pull_request_template.md) and [automated verification](.github/workflows/verify.yml) for Lean builds, selected computations and document checks.

Switched display equations and Markdown-sensitive inline expressions to [GitHub’s math syntax](https://docs.github.com/en/get-started/writing-on-github/working-with-advanced-formatting/writing-mathematical-expressions). All 5,487 expressions passed local MathJax and KaTeX checks.

## 19 December 2026

### Odd greedy Egyptian fractions · Erdős #282

- [Sharp windows](preprints/OddGreedy/DropWindows.md) reduced the comparison window at 11 from ten periods to seven.
- [Fixed starts](preprints/OddGreedy/FixedStarts.md) showed that every passing prefix allows arbitrarily long finite repetitions of $W$ before failure. Whether a single integer can sustain $W$ forever remains open.
- [Fourier decay at 11](preprints/OddGreedy/Fourier11.md) improved the attainable ratio of extra periods to starting height from $1/2999$ to $1/321$, even in a prescribed residue class modulo any number coprime to 286. The [independent audit](experiments/OddGreedy/fourier11Audit.cjs) confirmed 4,096 passing words at 11 through four periods.

- A [finite test for any modulus](preprints/OddGreedy/Fourier11.md#a-finite-test-for-any-modulus) now distinguishes progressions with a uniform failure bound from those admitting arbitrarily late finite failures. The written proof uses the Fourier estimate above.

- [Counting classes at unequal local depths](preprints/OddGreedy/Fourier11.md#counting-classes-at-unequal-local-depths) gives an exact count for arbitrary powers of 11 and 13 when the exponent of 2 is $2+10b$ for a nonnegative integer $b$.

### Frankl’s union-closed sets conjecture

- Extended the five-point result to [six](preprints/Frankl/SixExterior.md), [seven](preprints/Frankl/SevenExterior.md) and [eight exterior points](preprints/Frankl/EightExterior.md). The eight-point proof uses two finite searches, including the [low-average case](preprints/Frankl/LowTraces.md). [Lean](lean/Frankl/EightExterior.lean) checks the arithmetic assuming the search bounds.
- [Comparable members](preprints/Frankl/Comparable.md) removed the exterior size limit when a nonempty disjoint member of size at most seven is comparable by inclusion with every other disjoint member.
- [Odd traces](preprints/Frankl/OddTraces.md) excluded two collisions in a minimum counterexample. For three collisions, [the first descent](preprints/Frankl/Descent.md) forced two nested remainders. [Deleting several remainders](preprints/Frankl/BlockDeletion.md) then raised the required maximum overlap from three to four.

- At [overlap four](preprints/Frankl/BlockDeletion.md#restrictions-at-the-next-overlap), only three parameter triples remain possible. [Lean](lean/Frankl/BlockDeletion.lean) checks the arithmetic under the counting and union hypotheses.

- A [forced chain](preprints/Frankl/BlockDeletion.md#a-forced-chain-when-the-excess-is-one) further restricts the $(2,3,1)$ case. The written argument uses the deletion lemma to show the three collision remainders must be strictly nested.

### Repository

Organized the [catalogue](CONTENTS.md) by research question, added the formal conjecture names to the [home page](README.md) and separated [manuscripts](preprints/), [Lean proofs](lean/) and [experiments](experiments/). The Lake configuration stayed at the root.

## 18 December 2026

### Odd greedy Egyptian fractions · Erdős #282

- [A decreasing gcd](preprints/OddGreedy/ReturnGcd.md) established 68 as the sharp maximum first failure index for checkpoint starts through $10^{38}$. The [earlier joint sieve](preprints/OddGreedy/JointPrimes.md) gave an upper bound of 85 over the same interval.
- [Fourier decay](preprints/OddGreedy/Fourier13.md) bounded the number of possible exceptional starts. The [prime product comparison](preprints/OddGreedy/PrimeGap.md) distinguished genuine trajectories from failed rational continuations.
- [Overlapping windows](preprints/OddGreedy/ProductRuns.md) led to a polynomial test and [square divisibility results](preprints/OddGreedy/Polynomial.md).

## 17 December 2026

### Odd greedy Egyptian fractions · Erdős #282

- Added the [research report](preprints/OddGreedy/report.md), [bounds on long runs](preprints/OddGreedy/Sparsity.md) and a [classification of periodic patterns through numerator 43](preprints/OddGreedy/Recurrence.md).
- Investigated [when prime factors first appear](preprints/OddGreedy/PrimeDelay.md) and [why some prime tests can keep passing after failure](preprints/OddGreedy/PrimeTest.md).

## 15 December 2026

### Frankl’s union-closed sets conjecture

The [initial collection](https://github.com/hemdadlani/LeanProofs/tree/af5fe65) included the [Frankl formalizations](lean/Frankl/README.md).

### Modular arithmetic

Added the [Lean example of zero divisors modulo 20](lean/Counterexamples.lean).
