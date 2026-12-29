# Research audit · 26 December 2026

Reviewed [5456356](https://github.com/hemdadlani/LeanProofs/tree/54563568f041596b54411fa62230e8b68a192f8c).
This is an internal AI review with separate adversarial passes. It is
not external peer review or a certification of originality.

**Verdict.** We found no fatal implication error on the reviewed routes
to the conditional Frankl bound or the odd greedy record rule. We found
two reporting ambiguities and a shared C error-handling defect in the
odd greedy work. The corrected searches gave the same results.
The most important missing results are structural. Neither route forces an
arbitrary counterexample into the special configuration being studied.

## Frankl

### What the formal statements actually say

* [FiveExteriorClaim](lean/Frankl/FranklFiveComplete.lean) is about
  actual families. If the members disjoint from a triple are contained
  in a common set of at most five points, an abundant point exists in
  the triple or that set. The [extension to eight](preprints/Frankl/EightExterior.md)
  uses a written reduction and finite checks. Alongside the repository
  scripts, a separate AI pass enumerated labelled triples and grouped
  them into 23 types. It also reconstructed 245 eligible bases in the
  [low-mean search](preprints/Frankl/LowTraces.md) using a different
  order and closure implementation. It found no violation. Both
  approaches rely on the same reduction and configuration theorems.
  We did not independently reconstruct the entire earlier seven-point proof.
* [conjecture_iff_oddTwoOutside](lean/Frankl/FranklOddGlobal.lean)
  gives a genuine equivalence. Its restricted assertion concerns **all**
  odd families satisfying the rare-triple and two-loss hypotheses.
  [Erasing a point](preprints/Frankl/OddTraces.md) rules those hypotheses
  out in a **globally smallest counterexample**. The smaller projected
  family can lose the triple. The reverse construction in the equivalence
  enlarges a family. Composing the two gives no established descent in size.
* Local Lean axiom inspection of these two theorems and
  `large_disjoint_member_of_failure` in the cached Mathlib build reported
  only `propext`, `Classical.choice` and `Quot.sound`. This check is
  separate from recompilation. The source scan found `native_decide` in
  eight odd greedy files. Those evaluations also trust native execution.

### Dependency check for the bound 42

1. [Descent](preprints/Frankl/Descent.md) minimizes cardinality
   **over all counterexamples** and only then assumes the existence
   of a triple. Counting marker occurrences gives
   $`\ell=e+j+1+\delta_a+\delta_b`$. At three losses the projection and
   deletion arguments force the two double-marker remainders.
2. [Block deletion](preprints/Frankl/BlockDeletion.md) requires the
   initial segment condition. Arbitrary deletion could break closure.
   We checked the high-member supply, the balancing deletions, the
   exterior slack and the loss count for omitted points. The two-high
   branch of [excess one](preprints/Frankl/UniformExcess.md) is needed
   when changing trims. The overlap-five catalog is not needed for
   that step.
3. Under $s=h=2$, [the chain argument](preprints/Frankl/ChainExcessTwo.md)
   leaves incomparable collisions. [CommonLayer](preprints/Frankl/CommonLayer.md)
   uses a single deletion to exclude a minimum with both marker copies
   and a pair deletion to synchronize the side. A witness may change
   between deletions. The argument uses only the side shared by minima.
4. [Frequency comparison](preprints/Frankl/Incomparable.md) and
   [the empty-difference exclusion](preprints/Frankl/EmptyDifference.md)
   count the shared low member only once where labels coincide. A high
   member with too few predecessors could be moved into a trim,
   contradicting positivity or the exclusion of excess one.
5. [Repeated traces](preprints/Frankl/TraceCredit.md) uses minimality on
   a strictly smaller tagged family. We checked closure, removal of the
   common intersection, the separate case when every low trace repeats,
   and the extra copy when $R=L$. No induction assumes that the smaller
   family retains the initial configuration.

**Boundary test.** [TraceCredit.lean](lean/Frankl/TraceCredit.lean) now
instantiates both arithmetic implications at $r=42$. The tuple uses
$A=20,B=42,N=130,a=38,b=2,i=19,f=j=1,m=20$.
It saturates the displayed frequency bounds. Once $R=L$, the low hit
$L$ also has an $X$ partner copy, uncharged by that lower bound.
This is safe for the inequality but prevents interpreting the tuple
as a realized equality example. Lean has no set-family witness here.
The principal formalization gap is deriving the inequalities from
the actual layers, starting with projection and deletion.

The result therefore concerns exactly three collisions, exactly two
high ones and excess two for a permitted trim. It does not remove all
overlaps below 42 from the original problem.

### Subsequent exclusion at arbitrary overlap

The [argument using all lifts](preprints/Frankl/LiftContradiction.md)
eliminates the two-high, excess-two case, including overlaps above the
earlier bound of 3240. It uses the earlier trace comparison and the
two-deletion witness. It needs neither the numerical cutoff nor the
conjectured weighted inequality. A separate deletion argument covers
one high collision. Together with the existing excess-one proof, these
force all three collisions to be high if the excess is at most two.

[Lean](lean/Frankl/LiftContradiction.lean) proves selected structural
implications and a contradiction given the two frequency witnesses
and counting inputs. The proof that an actual minimum counterexample
supplies those inputs remains written. Independent AI reviewers checked
the witnesses, the lower bound on the number of lifts, the partner
counts and the exceptional copies in the final comparison. External
peer review and a full formalization remain outstanding.

### Excess one with three high collisions

The [restoration argument](preprints/Frankl/NoExcessOne.md) uses the
earlier excess-one witness. A low remainder in the unlabelled layer
forces all points of slack one in the low block to have the same
orientation. This is needed when a trimmed copy is restored. The
two frequency comparisons use different smaller families. Taking
an abundant point of the entire original side could instead select
a point of the high block.

Independent AI review checked the restoration, the two choices of
point and the count of repeated traces, including the case of a
single high member on the longer side. [Lean](lean/Frankl/NoExcessOne.lean)
checks closure implications and arithmetic. Construction of the
witnesses and the counting bounds from actual families remain written.
The case of excess two with three high collisions remains unresolved.

## Odd greedy Egyptian fractions

* [The report, §§2–3](preprints/OddGreedy/report.md#2-selected-conjecture-and-previous-work)
  specifies distinct denominators. The ordinary rule agrees below
  $2/3$. Earlier forced consecutive choices cannot continue indefinitely
  by divergence of the odd harmonic series. The examples for the word
  $W$ start within the agreement range.
* [The checkpoint](preprints/OddGreedy/ReturnGcd.md) uses the rotation
  starting at 13. Its parameter $z$ is not the original denominator.
  One fixed nonnegative integer passing every depth would give an
  infinite word. Excluding that word would still leave other possible
  infinite trajectories. No necessity of eventual periodicity is proved.
* [Fixed starts, Theorem 1](preprints/OddGreedy/FixedStarts.md)
  allows a **deeper descendant** to depend on the requested delay.
  We corrected the overview. Exact rational calculation gives
  $G_0(2)=2288$ and $G_1(2)=1$. The original representative can fail
  at the very next depth. A small density or a probability-zero set
  of paths cannot exclude one particular integer.
* The [step-68 result](preprints/OddGreedy/ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure)
  bounds the first loss of a unit condition for $0\le z\le10^{38}$.
  Rows 2 and 7 lose the 13-unit condition at index 66 even though
  the transition producing numerator 11 is genuine. We added this
  distinction to the manuscript. No bound on total expansion length
  follows from this index.
* [LongReturns.lean](lean/OddGreedy/LongReturns.lean) takes
  `Comparison` and `Multiples` as hypotheses. We checked the
  [record rule](preprints/OddGreedy/RecordWindow.md) against the
  written propagation and parity arguments. The two exact score
  lookups require a strict record and an odd-integer horizon.
  Arbitrarily long constructions use varying starts.

### Reproduction

Run `node scripts/verify.cjs` from the root. In addition to the prior
checks, this runs the following.

| Check | Evidence and limitation |
| --- | --- |
| [Cross-checks](scripts/audit.cjs) | All three erasures of the 27-member Lean example give 21 closed members, marker counts 10 and minimum exterior transfer margin 2. This is a two-loss example, not a test family for the three-loss theorem. |
| [Direct choice recurrence](scripts/audit.cjs) | Reading the eight starts from the paper and comparing with Lean, the first losses are 68, 66, 66, 66, 66, 66, 66, 68. The recurrence uses $q_0=17+22z$ and $`a_{i+1}q_{i+1}=(a_iq_i-a_{i+1})q_i+a_{i+2}`$. |
| [Return gcd](experiments/OddGreedy/returnGcd.cjs) and [reflected words](experiments/OddGreedy/longReturns.cjs) | Includes 4,037,461 predictions through lag five, with 46,333 checked only for absence through the horizon, and 24 binary lifts testing simultaneous scores. |
| [Independent record replay](experiments/OddGreedy/recordAudit.cjs) | One 8,206-transition start, 1,026 checkpoints, 524,800 comparisons after the first lag, 494,048 subsequent records and 2,080 early records. No upper lookup occurred. Shifted starts are correlated. The replay retains 128 bits and rejects unresolved valuations. |

### C search controls

The [C reproduction instructions](preprints/OddGreedy/ReturnGcd.md#52-reproduction-and-verification-boundary)
are separate from CI. The eight-candidate theorem in
[ReturnGcd.lean](lean/OddGreedy/ReturnGcd.lean) checks the list supplied
to it. The completeness of the list depends on the reductions and C
enumerations, which share the same mathematical filters. We separately
checked the local root conditions, modulus sizes, and inclusive interval
endpoints by inspection. This is not a formal proof of the enumerations.

**Defect and fix.** At the reviewed revision, an internal check that
failed returned 1 from a list builder. The builders also returned 1 on
success, so the caller could continue with incomplete tables. This
affected `tree2` and `tree13` in the [forward sieve](experiments/OddGreedy/jointSieve.c)
and `back2` and `back13` in the [backward search](experiments/OddGreedy/jointAudit.c).
All four now return zero on success and the callers check each result.
Boolean residue tests still return true for a passing input.

**Negative controls.** For each builder, in a temporary source copy,
replace the condition of its first internal `CHECK` or `VERIFY` with
zero. Insert `return 7;` immediately after the corresponding checked
call in `main` to flag any erroneous continuation. Recompile separately
in each mode below. All eight tests exited with status 1 and no output.

**Full reruns.** We rebuilt the corrected programs with
`leanc -O3 -std=c11 -Wall` plus the indicated definition. Both
traversals matched the sorted Lean inputs and every published stage
count in each mode.

| Definition | Lean input list | Stage counts in order |
| --- | --- | --- |
| [PRINT_FINALISTS](preprints/OddGreedy/JointPrimes.md#5-reproduction-scope-and-open-question) | 59 in [JointPrimes](lean/OddGreedy/JointPrimes.lean) | 4194304, 2097152, 64, 4096, 431992247, 1887315, 59, 0 |
| [RETURN_EIGHT](preprints/OddGreedy/ReturnGcd.md#52-reproduction-and-verification-boundary) | 8 in [ReturnGcd](lean/OddGreedy/ReturnGcd.lean) | 16777216, 65536, 4096, 262144, 2738481004, 11971260, 1436, 8 |

## Literature and novelty

The search covered arXiv, indexed discussions and the linked papers.
The Erdős Problems page was inaccessible to the search tool, so its
live status was not independently verified. Search terms included rare
triples, disjoint members, minimum counterexamples, prescribed odd
greedy numerators, periodic words and fixed denominators.

* [Pulaj on 3-sets](https://arxiv.org/pdf/1903.02317#page=7)
  records the small triple-configuration thresholds used in the
  exterior argument. [Costa and Sadhu](https://arxiv.org/abs/2610.02295)
  study a universal frequency proportion. That is a different
  conclusion from an overlap restriction conditional on three losses.
  [Work on bounded height](https://arxiv.org/abs/2608.25147) also uses
  minimality under different assumptions.
* [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3)
  requires a fixed integer polynomial of degree at least two without
  multiple zeros and a fixed finite prime set. The application to
  [long returns](preprints/OddGreedy/LongReturns.md#the-size-at-a-fixed-step)
  fixes the pullback length before taking the limit. The theorem
  does not give constants uniform in that length.
* [Pihko on the greedy odd algorithm](https://www.fq.math.ca/Scanned/39-3/pihko.pdf)
  already studies prescribed initial numerator sequences. The
  [discussion of conventions](https://erdosproblems.ai/wiki/library/unit_fractions/pihko_2001_remarks_greedy_odd_egyptian_fraction_algorithm/open_problem_1_1)
  distinguishes reuse from distinct choices. Constructing long
  prefixes by itself should not be claimed as a new idea.

No priority conclusion follows from this search. We did not verify
all outside proofs, every frequency and Fourier argument, all
search implementations, or the original ten-problem shortlist.
The next high-value checks are a formal projection and deletion
theorem for actual families and a formal link from the rational
recurrence to the abstract valuation hypotheses. A broader research
claim would also require showing how a general counterexample enters
the restricted case, or explicitly limiting the theorem's scope.
