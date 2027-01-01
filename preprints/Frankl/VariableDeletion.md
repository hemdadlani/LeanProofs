# Deleting a variable number of low remainders

Use the [three-collision, excess-two setting](SevenLosses.md) in a
minimum-cardinality counterexample to Frankl's conjecture. Choose
the trim inside $J$. Write $\pi S=S\setminus W$, $e(B)=|B|-|\pi B|$
and let $b$ be the shorter overlap size. Put

```math
n=e(P),\quad i=e(\widehat X),\quad j=e(\widehat Y),
\quad j_0=e(Y\cup U_Y),\quad d=|I|.
```

**Theorem.** The pair $(n,i)=(5,3)$ is impossible.

## A criterion at any size

Suppose some $p\in L$ has only one loss in $P$, identifying $L,H$.
Let $s$ count proper subsets of $L$ in $P$ containing $p$.
We have $s\ge4$. If $p$ is common to $X$, use the five low longer
overlap members except $L$. Otherwise all of $Y$ hits $p$, so
use the four or more low trim members inside $J$.

For any such proper subset $V$, adjoining $V$ to the members of
any nonsingleton fibre of $P$ preserves their distinct intersections
with $W$ and puts them in a fibre hitting $p$. Hence they map
onto exactly $L,H$. Thus every nonsingleton fibre consists of a pair
$S,S\cup W$ inside $H$, and every point of $L$ omitted by $V$
hits all these pairs. The empty remainder is alone in its fibre
since $V$ is proper.

Erase and [balance the singles](SevenLosses.md#balancing-after-erasure).
Restore up to $j-i$ images when $j>i$, using the entire
untrimmed image if there are too few. Delete successive minima
on the larger remaining side until equal. The threshold and both
marker counts drop by

```math
h=n+\max(i,j_0-d),
```

since $d+j-j_0$ images are available. Put $m=n+\max(i,j)$ if
$j_0-d\le i$, and $m=n+j_0$ otherwise. In the latter case count
from the full shorter side, allowing all $d$ trim restorations
before erasure. Thus $m$ charges both the drop and restorations.

**Criterion.** For every integer $1\le z\le s$ with

```math
2z\le\min(1+n+\min(i,j),\ |D|+b-h),
```

order those $s$ sets in any order extending inclusion. Some point
common to the first $z$ must exceed the balanced threshold by
more than $z$.

Indeed if $T\in P$ and $\pi T\subseteq V$, then $T\subseteq V$,
since otherwise $V,V\cup T$ are a second loss through $p$.
Deleting all copies of the first $z$ images preserves closure,
as surviving proper subremainders miss $p$. Any omitted point of $L$
has slack at least $1+2n+i+j-m$ when counting from the trimmed
side, or $1+2n+i+j_0-m$ from the full side. Both bounds are at
least $1+n+\min(i,j)$. Exterior points have slack at least
$|D|+b-h$ by [block deletion](BlockDeletion.md#deletion-lemma).
If $u,v$ single copies were removed, balancing by further minima
drops both markers and the threshold by $z+\max(u,v)\le2z$.
Every common point loses at least $2z+u+v$ hits. If none exceeded
the previous threshold by more than $z$, this gives a smaller
counterexample with the unlabelled $L$ surviving.

## Five base losses and three longer-side losses

Suppose $n=5$, $i=3$. The empty fibre is trivial even without
a one-loss point, since a nonempty subset of $W$ would force
$i\ge5$ by adjoining it to the five low longer overlap members.
Here $d\ge4$ and $j_0\le5$, so balancing gives $h=8$
and $m=5+\max(3,j)\le10$. Exterior slack is at least six since
$|D|+b\ge14$.

Use the [frequency estimates](SevenLosses.md#a-point-with-only-one-loss-in-the-base).
After balancing, excess for a point common to $X$ is at most
$h-5=3$, or $h-7=1$ in $J$. For a point missed by some member
of $X$ it is at most $m-f-5$, where $f\ge2$ counts hits in the
longer overlap. Thus all excesses are at most three. The criterion
with $z=3$ excludes any one-loss point.

Each point in $L$ therefore loses at least two further base hits.
If $j=5$, it loses at least one further shorter single as well,
since every nonsingleton fibre then lies entirely in $\widehat Y$.
Thus a point missed by some member of $X$ has excess at most zero
whether $j=5$ or $j\le4$. Only points of $M$ can violate the
threshold, by at most one. There must be one by minimality.
Fix such a $p$. No further loss in $\widehat X$ can hit $p$.

## Applying the argument in one single layer

Take a proper low longer overlap member $A$. It contains $p$.
If $T\in P$ and $\pi T\subseteq A$, then $T\subseteq A$.
Otherwise $A,A\cup T$ give another loss through $p$ in
$\widehat X$, which is closed under adjoining $P$.
Take a minimal member $V$ of $\pi P$ containing $p$ below or
equal to $A$. Thus $V$ itself lies in $P$ and is low.

Adjoining $V$ to any nonsingleton fibre of $\widehat X$ now maps
it injectively onto $L,H$ by the same argument as before.
Hence any $q\in L\setminus V$ hits all three losses in
$\widehat X$, thus at least three in each base layer as well.
It also hits the shorter loss at $L,H$. Its slack is at least
$1+3+6+1-m$. Here $j=5$ was impossible for the violating $p$
by the further shorter loss, so $m\le9$ and this slack is at least two.

Delete all copies of $V$, which cannot be regenerated as surviving
proper subremainders miss $p$. Balancing costs at most two, while
each point in $V$ loses at least one hit beyond that cost.
The unlabelled $L$ survives, a contradiction. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks that deleting an
initial segment among the sets hitting a point prevents regeneration,
and checks the final drop and hit counts. The fibre argument,
frequency estimates and exclusion are written proofs.
The criterion does not cover arbitrary
configurations where every point has several losses.
See [five base losses](FiveLosses.md) for the restrictions on
the remaining cases with $n=5$.
