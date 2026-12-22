# Three collisions force an overlap of at least six

[Three collisions](Descent.md) · [Deletion lemma](BlockDeletion.md#deletion-lemma) · [Lean arithmetic](../../lean/Frankl/OverlapSix.lean)

**Theorem.** Suppose a minimum-cardinality counterexample to Frankl's
conjecture contains a triple $T$ with distinct markers $a,b,c$.
For each subset $S$ of $T$, let $F_S$ consist of the remainders
outside $T$ of members meeting $T$ in exactly $S$. Write the
layers for the empty intersection and the labels $a,b,c,ac,bc$
as $D,A,B,C,U,V$ respectively. Then
```math
|D\cap C|=3\quad\Longrightarrow\quad
\max(|A\cap U|,|B\cap V|)\ge6.
```
Equivalently, if exactly three pairs differing only by $c$ avoid
both $a$ and $b$, then at least six such pairs meet the other
two markers in exactly $a$ or at least six meet them in exactly $b$.

## Proof by cases

Use the [block deletion notation](BlockDeletion.md#result-and-hypotheses).
The [exclusions through overlap four](ExcessThree.md) give $r\ge5$.
Assume $r=5$. The [overlap-five restrictions](FifthOverlap.md)
give $s\ge2$ and $z\ge3$. Here $s$ counts the high members of
$K=D\cap C$, and $z$ counts high members in the two overlaps
with multiplicity. A remainder is high if it contains $W=H\setminus L$,
where $H$ and $L$ are the two remainders with exact label $ab$,
ordered by $L\subsetneq H$.

For any allowed trim $I$ the excess $h$ and the least original
frequency deficit $\delta$ on $W$ satisfy
```math
h\ge1,\qquad s+z+h+s(I)+\delta=7.
```
The three arguments below exhaust the possibilities.

| Hypotheses | Contradiction |
| --- | --- |
| $s=3$, necessarily $z=3,h=1$ | [Comparing two points](ThreeHigh.md) first supplies a balancing deletion and then forces incompatible frequencies. |
| $s=2,h=1$, with $z=3$ or $4$ | [A common containment](ExcessOneFive.md) holds for every minimal high remainder even when the orientation varies. One witness then gives incompatible layer sizes. |
| $s=2,h=2$, necessarily $z=3$ | [Two high shared remainders](TwoHigh.md) deals separately with nested and incomparable members of $K$. In the latter case a point missing from a low member forces too many occurrences on the opposite side. |

Thus $r=5$ is impossible. $\square$

## Verification and scope

Run `lean lean/Frankl/OverlapSix.lean` from the repository root.
The file checks the numerical case split, the supply inequality
and final size comparison for excess one with $s=2$, the final
frequency comparison for $s=3$, and the two final inequalities
in the incomparable case. For the zero-supply inequality it suffices
to use $u_X\ge2$. The stronger $u_X\ge3$ also follows in that case.

The structural reductions, deletion arguments and derivation of the
counts are written proofs. The theorem is conditional on minimality
and exactly three collisions. It does not rule out larger overlaps
or prove the full conjecture.
