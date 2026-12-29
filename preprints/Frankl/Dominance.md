# A maximum-frequency point and a cover of the lifts

[Multiple lifts](WeightedProof.md) · [Replacement tests](Blockers.md#replacing-one-copy) · [Lean arithmetic](../../lean/Frankl/Dominance.lean)

**Theorem.** Suppose a minimum-cardinality counterexample to Frankl's
conjecture has a triple with three collisions and a permitted trim with
two high collisions and excess two, as in [block deletion](BlockDeletion.md).
Then
```math
d_0\ge30,\qquad \gamma\ge512,\qquad r\ge3240.
```
Here $r$ is the larger overlap, $\gamma=|C|$ counts the remainders
whose label is the erased marker alone, and $d_0$ counts the high
members of $D\cap Y\cap U_Y$ other than $H,J$.

The proof uses two frequency comparisons. The first produces many
lifts of traces missing one point. The second charges each of these
lifts to a point that occurs at most as often as a fixed point of $M$.
A minimal cover then forces many more remainders by union closure.

## Inputs and the low trim

Use the [notation and inequalities for multiple lifts](WeightedProof.md).
In particular $H=L\cup J$, $W=H\setminus L$, $M=H\setminus J$,
$I_0=\bigcap X$, $S=L\setminus I_0$, and $\mathcal R$ consists of the
high members of $D\cap U_Y$. Write $n_s$ for their multiplicity over
the trace $s$ on $S$. Fix the point $p\in S$ obtained there. All of
$Y$ contains $p$. Among traces missing $p$, write $\theta$ for the
number with $`n_s>0`$ and $\mu$ for the sum of $`(n_s-2)_+`$.

Keep $\gamma$ in the [final estimates](WeightedProof.md#why-many-lifts-are-necessary).
Since $r-a\ge b+2$, $l_Y\ge b+1$ and $b\ge d_0+2$, we have
```math
D_\ast=2\gamma+2(r-a)+2l_Y-b+d_0+30\ge2\gamma+42+4d_0.
```
Using $a\ge2D_\ast+4+2\theta$ and
$`\mu\ge 2(r-a)+l_Y+40+2D_\ast`$ gives
```math
\mu\ge4\gamma+135+11d_0,\qquad
r\ge4\gamma+92+9d_0+2\theta,\qquad \theta\ge1. \qquad (1)
```
Indeed $`\mu>0`$ forces a nonempty fibre.

Choose a point $x\in M$ of frequency $k$ in $F$ whose only hits on
the entire $Y$ loss list are $L,H$. This uses the
[second replacement test](Blockers.md#replacing-one-copy) and the
[existence of a maximal missing remainder](Blockers.md#two-close-frequencies).
In particular all members of the trim $I$ miss $x$. Let $\mathcal I$
be its low members. By [the excess identity](BlockDeletion.md#inputs-from-the-first-descent),
$s(I)=r-2-a-b-\delta$. Consequently
```math
|\mathcal I|=r-l_Y-s(I)=a+b+\delta+2-l_Y>4\gamma
```
by the bound for $a$ and the formula for $D_\ast$. Every such remainder
is in $Y\setminus U_Y\subseteq D\setminus C$ and has at least the
three labels $D,Y,P$ in $F$.

## A frequency comparison

Let $\mathcal V$ consist of the points in $I_0\setminus M$ missed by
at least one member of $\mathcal R$. For each $v\in\mathcal V$,
**containing $x$ implies containing $v$** on each of $D,X,Y,E$.

Indeed choose $Q\in\mathcal R$ missing $v$. Adjoining a member of $D$
containing $x$ gives a member of $\mathcal R$ containing $M$, since
members of $D$ hit all of $M$ or none by union with $J$. Such a lift
contains $I_0$ by the [lift argument](WeightedProof.md#lifts-of-a-trace).
Hence the member of $D$ contains $v$. Adjoining a member of $Y$
containing $x$ instead gives a high member of $Y\cap U_Y$ containing
$x$, using the $D,U_Y$ copies of $Q$. The result must be $H$, so
again the original member contains $v$. Finally $X$ and $E$ contain
$I_0$ throughout.

Write $n(u,\bar v)$ for the number of members of $F$ containing $u$
without $v$. As $x$ has maximum possible frequency and $P=D\cup C$,
```math
n(v,\bar x)\le n(x,\bar v)\le4(\gamma-3). \qquad (2)
```
Indeed only remainders in $C\setminus D$ can contribute on the right,
and their only possible labels for this count are $`C,P,U_X,U_Y`$.

## Private witnesses

Let $\mathcal L$ consist of the members of $\mathcal R$ missing both
$p$ and $x$. It is union-closed. At least $\mu$ members meet
$\mathcal V$. Over any one trace missing $p$ there is at most one lift
containing $x$, since it contains all of $I_0$. There is at most one
other lift avoiding $\mathcal V$, since it misses $M$ and contains
every point of $I_0\setminus(M\cup\mathcal V)$ by definition. The
trace, the common high part $W$ and membership on $I_0$ determine the
whole remainder.

Choose a smallest set of $q$ points $`v_1,\ldots,v_q`$ from $\mathcal V$
meeting every member of $\mathcal L$ that meets $\mathcal V$. Each
chosen point has a private witness in $\mathcal L$ meeting the chosen
set only there, or the point could be discarded. Unions of witnesses
therefore realize all nonempty patterns on these points. Let $h_i$
count members of $\mathcal L$ hitting $v_i$, and $`B=\sum_i h_i`$. Then
```math
h_i\ge2^{q-1},\qquad
B\ge\mu+(q-2)2^{q-1}+1. \qquad (3)
```
In fact one incidence per covered member gives at least $\mu$.
The distinct nonempty patterns alone give
$q2^{q-1}-(2^q-1)$ additional incidences.

Each hit contributes at least four copies to $n(v_i,\bar x)$,
with labels $`D,P,U_X,U_Y`$ since all high members of $D$ belong to
$U_X$. In particular $h_i\le\gamma-3$. Let $u$ be the minimum number
of chosen points hit by a member of $\mathcal I$. The three labels
per low member give disjoint contributions. Summing (2) yields
```math
4q(\gamma-3)\ge4B+3u|\mathcal I|> (16+12u)\gamma.
```
Thus $`q>4+3u`$.

Choose $T\in\mathcal I$ attaining this minimum. Adjoin it to every
nonempty union of private witnesses indexed by the $q-u$ points
missed by $T$. The resulting patterns on these points are distinct.
These are high members of $D\cap Y\cap U_Y$ by the $D,Y$ labels
of $T$ and the $D,U_Y$ labels of each union. They miss $x$, ruling
out $H$. At most one is $J$. Hence
```math
d_0\ge2^{q-u}-2. \qquad (4)
```

## Counting the small covers

Always $q-u\ge5$, so $d_0\ge30$. For $q\ge7$ we have $q-u\ge7$
and $d_0\ge126$. For $q=7,8,9$, (1), (3) and $B\le q(\gamma-3)$ give
```math
(q-4)\gamma\ge135+11\cdot126+(q-2)2^{q-1}+1+3q,
```
which implies $\gamma\ge512$ in each case. For $q\ge10$ this follows
from $h_i\ge2^{q-1}$. Thus $r\ge3276$ by (1).

It remains to treat $q=5,6$. Now $u=0$. For every $i$, the unions with
$T$ give $2^{q-1}$ remainders hitting $v_i$ without $x$. Each has the
five labels $`D,Y,P,U_X,U_Y`$. They all contain $p$ so are disjoint
from $\mathcal L$. The $C$ copy of $J$ also counts, whether or not
$J$ occurred among these unions. Thus
```math
4h_i+5\cdot2^{q-1}+1\le n(x,\bar v_i). \qquad (5)
```

If no member of $C\setminus D$ contains $x$ while avoiding all chosen
points, each can contribute to at most $q-1$ of the counts on the
right of (5). Thus $B\le(q-1)(\gamma-3)$. By (1), (3) and (4) this
is impossible for $q=5$ and gives $\gamma\ge961$ for $q=6$.

Otherwise fix such a member and adjoin to it every nonempty proper
pattern of private witnesses. The unions lie in $C$ by the $D$ labels
of the witnesses. They contain $x$ and miss at least one chosen point,
so are outside $D$ by the frequency comparison. They are distinct
from the [two partial remainders](Blockers.md#two-close-frequencies)
$`T_0,T'_0`$ containing $L$. For each $i$ exactly $2^{q-1}-1$ of these
unions contain $v_i$. Excluding these and both partial remainders gives
```math
n(x,\bar v_i)\le4(\gamma-4-2^{q-1}).
```
Combine with (5), then sum and use (1), (3), (4).

| $q$ | $d_0$ at least | $h_i$ at most | $\gamma$ at least | $r$ at least |
| --- | ---: | ---: | ---: | ---: |
| 5 | 30 | $\gamma-41$ | 719 | 3240 |
| 6 | 62 | $\gamma-77$ | 704 | 3468 |

This finishes the proof. $\square$

[Lean](../../lean/Frankl/Dominance.lean) checks the numerical
implications of the lift, trim, incidence and pattern counts. The
existence of the points and families, the count of labels and the
uses of minimality are written arguments. Neither the general
[weighted inequality](TraceRestriction.md#a-sufficient-inequality-for-all-overlaps)
nor the exclusion of larger overlaps follows from this result.
A [subsequent argument](LiftContradiction.md) excludes the entire
two-high, excess-two case by applying minimality to the lifts.
