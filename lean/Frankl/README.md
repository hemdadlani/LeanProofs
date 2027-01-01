# Frankl’s union-closed sets conjecture

A family of sets is **union-closed** if the union of any two members also belongs to the family. Frankl’s conjecture says that every finite union-closed family containing a nonempty set has an **abundant element**, one that belongs to at least half the members.

This project proves special cases and reductions. The general conjecture remains unproved here.

## A special case with a three-element member

Suppose a finite union-closed family contains a three-element set B. Collect all the members disjoint from B. If their union has at most five elements, the family has an abundant element.

For example, if B is {1, 2, 3}, the disjoint members could all be subsets of {4, 5, 6, 7, 8}. Members that meet B may contain additional elements.

[FranklFiveComplete.lean](FranklFiveComplete.lean) proves this result as `fiveExteriorClaim`. It also proves `large_disjoint_member_of_failure`. In any counterexample, every three-element member must have a disjoint member containing at least six elements.

## Written extensions

The [six-point](../../preprints/Frankl/SixExterior.md) and [seven-point](../../preprints/Frankl/SevenExterior.md) arguments strengthen the disjoint member bound to eight. The [computer-assisted eight-point argument](../../preprints/Frankl/EightExterior.md) raises it to nine. [Odd traces](../../preprints/Frankl/OddTraces.md) gives a separate compression result, extended in [Three collisions](../../preprints/Frankl/Descent.md). The standalone files below check selected steps. Run them from the repository root.

The [comparable-member theorem](../../preprints/Frankl/Comparable.md) allows arbitrarily many exterior points under an inclusion hypothesis. [Deleting several remainders](../../preprints/Frankl/BlockDeletion.md) raises the required overlap in the three-collision case from three to four.

At overlap four the [excess-one argument](../../preprints/Frankl/ChainClosure.md), [excess-two argument](../../preprints/Frankl/ExcessTwo.md) and [excess-three argument](../../preprints/Frankl/ExcessThree.md) exclude all remaining cases. Thus three collisions in a minimum counterexample force an overlap of at least five. The Lean files check a closure argument and selected numerical implications.

At overlap five, [a second high member](../../preprints/Frankl/FifthOverlap.md) must occur among the three shared remainders. The same conclusion holds for larger overlaps differing by at most three when each overlap has just one high member.

The [initial excess-one argument](../../preprints/Frankl/UniformExcess.md) restricts all overlap sizes and eliminates excess one at overlap six. [UniformExcess.lean](UniformExcess.lean) checks numerical implications in both arguments.

The [three remaining cases](../../preprints/Frankl/OverlapSix.md) rule out overlap five entirely. In a minimum counterexample, exactly three collisions for one marker of a triple now force at least six pairs on one of the other two sides.

For arbitrary overlaps, [excess at most two forces all three collisions to be high](../../preprints/Frankl/LiftContradiction.md). The proof combines the [excess-one restriction](../../preprints/Frankl/UniformExcess.md), the [chain exclusion](../../preprints/Frankl/ChainExcessTwo.md) and two frequency comparisons. [Lean](LiftContradiction.lean) verifies selected structural lemmas and the numerical contradiction from the counting inputs.

[Restoring a trimmed member](../../preprints/Frankl/NoExcessOne.md) excludes excess one even when all three collisions are high. Every permitted trim therefore has excess at least two. [Lean](NoExcessOne.lean) checks closure implications, changes in frequencies and the two final numerical contradictions. Excess two with three high collisions and higher excesses remain open in general.

For [three high collisions with a shared low remainder](../../preprints/Frankl/ThreeHighLifts.md), excess is at least three if the two proper collisions are incomparable and both overlaps contain $L$. The [Lean comparison](LiftContradiction.lean) allows one exceptional collision in the count.

The [unlabelled case](../../preprints/Frankl/LowUnlabelled.md) and [the other location of the low remainder](../../preprints/Frankl/LowMarker.md) remove the shared remainder assumption. With exactly three collisions, **excess two forces all three to be high and nested**. [Lean](MissingLow.lean) checks closure implications, restoration estimates and the numerical contradictions from the counting inputs.

In this [nested case](../../preprints/Frankl/NestedChain.md), a low member of the unlabelled layer must contain the complement of the smallest collision in $H$. If both overlaps contain $L$, a [slack bound](../../preprints/Frankl/NestedTwo.md) and a [forced extra hit](../../preprints/Frankl/NestedThree.md) imply that [at least 19 pairs of lifts](../../preprints/Frankl/NestedPairs.md) coincide after removing one block. The pair count enables a [final deletion](../../preprints/Frankl/NestedEnd.md). Thus **the excess is at least three when both overlaps contain $L$**. [NestedChain.lean](NestedChain.lean) checks selected implications and the numerical bounds given the counts. The existence of the witnesses and the projection argument remain written.

The [three-hit argument](../../preprints/Frankl/CommonPartner.md) and [trimming the high members](../../preprints/Frankl/TrimHigh.md) show that **excess two forces an entirely high shorter overlap**. The latter proof keeps all the high members missing a chosen point and just enough others to make that point rare. [Coverage on the longer side](../../preprints/Frankl/ShortCoverage.md) forces every member of $X$ to contain $H\setminus J$. Lean checks the closure rule and selected counting and restoration bounds. The [remaining orientation](../../preprints/Frankl/NestedShort.md) is open.

The [trim replacement](../../preprints/Frankl/TrimMisses.md) lets us choose an excess-two trim entirely inside $J$. [Erasing the high block](../../preprints/Frankl/EraseHigh.md) forces at least four losses in the top layer. [NestedChain.lean](NestedChain.lean) checks the downset swap, two implications about erasure and the numerical bounds for the last deletion. The choice of the sets and the frequency arguments remain written.

[Three deletions after erasure](../../preprints/Frankl/SevenLosses.md) raise the minimum to five in the top layer and eight across both layers. The same Lean file checks the shortage of available images, the slack for omitted points and the final arithmetic. The selection and closure arguments are written.

The earlier two-high, excess-two estimates progressed through [replacing a copy](../../preprints/Frankl/Blockers.md), [deleting partial remainders](../../preprints/Frankl/PartialDeletion.md), [restricting high traces](../../preprints/Frankl/TraceRestriction.md), [counting lifts](../../preprints/Frankl/WeightedProof.md) and [covering them by points](../../preprints/Frankl/Dominance.md). The new proof removes the cutoff of 3240 by retaining the original sets behind the traces. [Matching repeated traces](../../preprints/Frankl/WeightFibres.md) proves a sufficient condition for the separate weighted inequality, which remains open in general.

~~~sh
lean lean/Frankl/SevenExterior.lean
lean lean/Frankl/EightExterior.lean
lean lean/Frankl/Descent.lean
lean lean/Frankl/BlockDeletion.lean
lean lean/Frankl/ChainClosure.lean
lean lean/Frankl/ExcessTwo.lean
lean lean/Frankl/ExcessThree.lean
lean lean/Frankl/FifthOverlap.lean
lean lean/Frankl/OverlapSix.lean
lean lean/Frankl/UniformExcess.lean
lean lean/Frankl/ChainExcessTwo.lean
lean lean/Frankl/CommonLayer.lean
lean lean/Frankl/TraceCredit.lean
lean lean/Frankl/Blockers.lean
lean lean/Frankl/PartialDeletion.lean
lean lean/Frankl/TraceRestriction.lean
lean lean/Frankl/WeightFibres.lean
lean lean/Frankl/WeightedProof.lean
lean lean/Frankl/Dominance.lean
lean lean/Frankl/LiftContradiction.lean
lean lean/Frankl/NoExcessOne.lean
lean lean/Frankl/MissingLow.lean
lean lean/Frankl/NestedChain.lean
lean lean/Frankl/OddTraceCounts.lean
~~~

## Other results

- [Frankl.lean](Frankl.lean) defines the conjecture and counts how often each element occurs.
- [FranklOddGlobal.lean](FranklOddGlobal.lean) proves that the full conjecture is equivalent to a restricted statement about families with an odd number of members. See `OddTwoOutside` for the exact hypotheses.
- [FranklOdd.lean](FranklOdd.lean) gives a counterexample to the auxiliary claim `OddTwoCollisionClaim` and verifies that the same family satisfies Frankl’s conjecture.


[Build instructions](../README.md) | [Catalogue](../../CONTENTS.md)
