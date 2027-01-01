# At least five base losses and eight combined losses

Use the [high block erasure](EraseHigh.md) in a minimum-cardinality
counterexample to Frankl's conjecture with exactly three collisions
at a marker of a triple and a permitted trim of excess two. Put

```math
\pi S=S\setminus W,\qquad e(B)=|B|-|\pi B|,\qquad
n=e(P),\qquad i=e(\widehat X).
```

**Theorem.** We have $n+i\ge8$ and $n\ge5$.

The [previous bound](EraseHigh.md) gives $n+i\ge7$, with
$1\le i\le n$. To prove both claims it suffices to exclude

```math
(n,i)=(4,3),\ (5,2),\ (6,1),\ (4,4).
```

We erase $W$ and then delete three more remainders. These need
not all be low, and they need not all meet $M=H\setminus J$.

## Balancing after erasure

Use the [eight layers](NoExcessOne.md#setup) with
$K=\lbrace R,J,H\rbrace$ nested, $M=H\setminus J$ and $W=H\setminus L$.
Choose a [trim](TrimMisses.md) $I$ contained in the downset of $J$.
Write $r,b$ for the longer and shorter overlap sizes, $d=r-b$
for the trim length, and $G$ for the balanced projection with
threshold $k'$. Its single layers are
$\widehat X=X\cup U_X$ and $\widehat Y=(Y\cup U_Y)\setminus I$.
From [the erasure setup](EraseHigh.md#erasure-and-balancing),
$b\ge2$, $d\ge4$, and all four layers of $G$ contain $L,H$.
There are at least five low members of the longer overlap and at
least four low trim members. No nonempty subset of $W$ lies in $P$,
since adjoining it to those five low members would give $i\ge5$.

Put $j=e(\widehat Y)$ and $j_0=e(Y\cup U_Y)$, so
$1\le j\le j_0\le n$. Erasing $W$ in $G$ loses $n$ copies in
each base layer and $i,j$ in the singles. When $j\le i$ delete
$i-j$ successive minimal projected $Y$ singles. When $j>i$,
restore $j-i$ images from the trim if available. There are exactly
$d+j-j_0$ distinct images available outside $\pi\widehat Y$.
They form a downset in the untrimmed image by closure of
$\pi\widehat Y$ under adjoining $\pi P$, so restoring successive
maxima preserves closure.

The only shortage is $n=6$, $i=1$, $d=4$, $j_0=6$. In this
case keep the entire projected untrimmed $Y$ layer and delete
one minimal projected $X$ single. Indeed the full $Y$ layer has
lost $j_0-d=2$ singles relative to $G$.

Write $h$ for the threshold drop from $G$. It is $n+i$ normally,
and eight in the shortage case. In each case both markers lose
$h$ hits. Exterior points have slack in $G$ at least
$|D|+b\ge14$ by the [deletion lemma and supply bound](BlockDeletion.md),
since $|D|\ge t=|X|+|U_X|\ge2r\ge12$. Restorations add no
exterior hits. Thus the drop $h\le8$ leaves at least six units
of exterior slack. The unlabelled $L$ survives.

## A point with only one loss in the base

For $p\in L$, call a loss in $P$ hitting $p$ **extra** if it
is in addition to identifying $L,H$. Each extra loss costs at
least two hits in the base layers. If $i=n$ or $j=n$ it costs
at least three hits overall, since equality of the loss counts
places every nonsingleton fibre entirely in the corresponding
single layer. In the shortage case this also holds with $j_0=n$
when counting directly from the untrimmed layer.

We show that **every point exceeding the new threshold has excess
at most three and no extra loss hitting it**. Each point of $L$
loses at least four hits in erasure at $L,H$. As in the
[slack calculation](EraseHigh.md#where-can-the-threshold-fail),
a point common to $X$ starts in $G$ with slack at least one plus
its trim hits. These hits cover all restorations, including use of
the full trim before erasure in the shortage case. Its excess is at
most $h-5$ before counting extra losses. If $h=8$ we have either
$i=n$ or the shortage case, so a single extra loss would suffice.
When $h=7$ two base hits suffice.

For a point $p$ missed by $X$, all of $Y$ contains $p$. Let $f$
count its hits in the longer overlap, including $L,H$. Its slack
in $G$ is at least $f+1$. Before extra losses the resulting excess
is at most

```math
m-f-5,\qquad
m=\begin{cases}
n+\max(i,j)&\text{normally},\\
12&\text{in the shortage case}.
\end{cases}
```

Indeed $m$ includes the threshold drop and all possible restorations,
using the full four trim hits in the shortage case.

* For $n=4$ we have $m\le8$, so this is at most one.
* For $n=5$ we have $m\le10$, so this is at most three.
  A bound of three requires $j=5$, when an extra loss costs
  at least three hits.
* For $n=6$ we have $i=1$. If all low longer overlap members hit
  $p$, then $f\ge6$ and the bound is at most one. Otherwise
  every nonsingleton fibre of $P$ hits $p$. Indeed adjoining a low
  longer overlap member missing $p$ to a pair missing $p$ preserves
  its difference on $W$ and gives a second loss in $\widehat X$.
  The $2n$ hits lost in the base layers alone then suffice.

This proves the assertion. Minimality gives at least one such
point $p$, since the new family is smaller, union-closed and
contains the nonempty $L$.

## Three deletable remainders

For any low $V\in D$ with $p\in V\subsetneq L$, two facts
from the [single deletion](EraseHigh.md#the-last-deletion) apply.

1. If $T\in P$ and $\pi T\subseteq V$, then $T\subseteq V$.
   Otherwise $V,V\cup T$ give an extra loss hitting $p$. Also
   $T\in D$ since a contained $C$ member would put $V$ in $K$.
2. Every point $q\in L\setminus V$ hits every nonsingleton fibre
   of $P$. Otherwise adjoining $V$ to a pair missing $q$ gives a
   loss hitting $p$ but missing $q$, hence an extra loss.

Such a $q$ therefore loses **all** $2n+i+j$ hits in the erasure
of $G$. Outside the shortage case its net slack is at least

```math
1+2n+i+j-m\ge1+n+\min(i,j)\ge6.
```

In the shortage case use
$2n+i+j_0$ instead, counting from the full untrimmed layer and
charging all four trim hits in $m=12$. This gives slack at least
$1+12+1+6-12=8$.

We now select three distinct nonempty remainders in $\pi P$
properly below $L$.

**If $X$ misses $p$**, take the first three low members of $D$
containing $p$ in inclusion order. There are at least four proper
ones, since the low trim members hit $p$ and miss $M$. By fact 1,
after removing all three, every surviving proper subremainder of
any of them misses $p$. Fact 2 protects every point of $L$ omitted
by even one of the three.

**If $p$ is common to $X$**, it must lie in $H\setminus R$.
Indeed on $R\cap L$ the three collisions and $J$ in the shorter
overlap give slack at least four plus the trim hits, enough even
for $h=8$ after the four erasure hits. Every member of $D$ meeting
$M$ contains $H\setminus R$, hence contains $p$.

There are at least three members of $D$ meeting $M$ other than
$L,H$. If $L\in D$, no low member of $X$ can be in $C$, since
its union with $L$ would put $L$ in $K$. Use the five low longer
overlap members and discard $L$. If $L\notin D$, then $L\in C$
and $L\in U_Y$ by adjoining a low member of $Y$. Thus $|U_Y|\ge3$
using $J,H$ as well. The layer bounds give

```math
|X\cap D|\ge |X|-(|C|-3)\ge |U_Y|+1\ge4.
```

All hit $M$, and only $H$ needs discarding.

Take the first three such members of $D$ in inclusion order and
use their images. They have distinct images properly below $L$,
since each contains $p$ and the only loss hitting $p$ identifies
$L,H$. For a high chosen member $S$, any $T\in P$ with
$\pi T\subseteq\pi S$ satisfies $T\subseteq S$ since $W\subseteq S$,
and belongs to $D$ since $S\notin K$. For a low chosen member
the same holds by fact 1. Hence every surviving proper subremainder
of a chosen image misses $M$.

Every chosen high member contains a low member of $D$ meeting $M$,
by the [minimal-member argument](EraseHigh.md#a-low-member-for-a-second-deletion)
applied below that high member. Such a low member comes earlier
in the same order, so is also chosen. Thus every point omitted
by any chosen image is omitted by a chosen low member and has
slack at least six by fact 2.

## Balancing the final deletion

Delete all copies of the three images. None can be regenerated
since surviving proper subremainders miss $p$ in the first case
and miss $M$ in the second. If $u,v$ singles are removed, balance by
deleting successive minima on the side losing fewer. This drops
both marker counts and the threshold by $3+\max(u,v)\le6$.
Every point common to the three images loses $6+u+v$ hits or
more, at least three beyond the threshold drop. All other points
have slack at least six. The unlabelled $L$ survives, giving a
smaller counterexample. This contradiction proves the theorem.
$\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the shortage
calculation, slack for omitted points and the final drop and hit
counts. The erasure, choice of three remainders and closure
arguments are written proofs. [Variable deletion](VariableDeletion.md)
also excludes $(n,i)=(5,3)$. The general case remains open.
