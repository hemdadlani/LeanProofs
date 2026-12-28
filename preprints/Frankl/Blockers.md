# A forced split in the incomparable case

[Repeated traces](TraceCredit.md) · [Deleting partial remainders](PartialDeletion.md) · [Lean checks](../../lean/Frankl/Blockers.lean)

## Statement

Let $F$ be a counterexample of minimum cardinality to Frankl's
union-closed sets conjecture. In the [three-collision setting](BlockDeletion.md)
fix a permitted trim with exactly two high collisions and excess two
($s=h=2$). The [chain argument](ChainExcessTwo.md) leaves only
incomparable collisions.

**Theorem.** At least six members of $C\setminus D$ contain some but
not all of $W$. Another contains all of $W$. At least two distinct
points of $W$ have frequencies within one of the maximum on $W$. Moreover
```math
\gamma\ge10,\qquad a\ge4\gamma+88,\qquad r\ge4\gamma+92\ge132.
```
The proof uses a [deletion test](PartialDeletion.md) valid for every
overlap size. It does not exclude all larger overlaps or treat other
values of the excess.

## Setup and supply

Use the notation of [repeated traces](TraceCredit.md).
The shared remainders in $K=D\cap C$ are $L,J,H$, with
$W=H\setminus L$, $M=H\setminus J\subseteq L$ and $L\cup J=H$.
Call a remainder **partial** if it meets $W$ without containing it.
Every partial remainder belongs to $C\setminus D$ since $P=D\cup C$
and every member of $D$ is either high (contains $W$) or low
(misses $W$).

Write $X$ for the side of the [common layer](CommonLayer.md)
and $Y$ for the opposite side, with partners $`U_X,U_Y`$.
The trace theorem gives $R=L$, $`l_X=r>l_Y`$ and $L,H$ in both
overlaps. Thus only side $Y$ was trimmed. In the projected family $G$
the single-marker layers are $\widehat X=X\cup U_X$ and
$\widehat Y=(Y\cup U_Y)\setminus I$, with $I$ the trim.
The unlabelled layer is $P$ and the double-marker layer consists
of its nonempty members. Both single-marker layers are closed upwards
in $P$ by union with unlabelled members. Both markers have frequency $k'$ in the
$2k'+1$ sets of $G$.

Let $\mathcal Q$ be the high members of $D\setminus K$.
The [common layer theorem](CommonLayer.md) and
[nonempty difference](EmptyDifference.md) give
$\mathcal Q\subseteq U_X$. Also $J\in U_X$ by union with a
minimal member of $\mathcal Q$ below it. Thus all high members
of $D$ lie in $\widehat X$. In any inclusion-respecting order
on $\mathcal Q$, the first member has no $\widehat Y$ copy.

We record the supply bounds **before** strengthening the trace count.
Recall that $a,b$ are the high overlap counts on sides $X,Y$,
$`A_0,B_0`$ are the low counts in $X,Y$, and $\gamma=|C|$.
The [earlier trace estimates](TraceCredit.md#from-repeated-traces-to-the-overlap-bound)
give, with $b\ge2$, $l_Y\ge b+1$, $r-a\ge b+2+\delta$ and $f\ge j\ge1$,
```math
\begin{aligned}
A_0\ge m&\ge 2\gamma+2(r-a)+2l_Y-1-b+f+2j,\\
a&\ge2m-f-j\ge4\gamma+26,\qquad B_0\ge \gamma+r-1-b .
\end{aligned}
```
In particular $`3\min(A_0,B_0)>6(\gamma-3)+\delta`$.
Of the $a$ high members in $X$, at most $\gamma-3$ lie outside
$D$, and only $H$ can belong to $K$ since $J\in Y$ and
$X\cap Y\subseteq E$. Thus $`|\mathcal Q|\ge a-(\gamma-3)-1>2\gamma+1`$.

## Replacing one copy

Call a point of maximum frequency in $F$ among points of $W$
a **peak**. The losses on $W$ are constant, so peaks have frequency
$k'+2$ in $G$. Every point $x\in L$ has slack at least three below $k'$ in $G$.
Indeed, the two loss lists have size $r$, both contain $L,H$,
and one contains the point throughout by cross coverage. Add the
two copies from $E$ and at least two from $K$ against a threshold
drop of $r+3$. The slack is at least four if $x\in J$ or if its
original frequency was below $k$.
Exterior points have slack at least $d+l_Y$ by
[block deletion](BlockDeletion.md#deletion-lemma).

The family $\mathcal B=P\setminus\widehat X$ is a downset in $P$
by this upward closure.

**First test.** Every maximal member $B$ of $\mathcal B$ contains a peak.
Otherwise add its $X$ copy to $G$. This preserves upward closure of the layer
in $P$, and cross unions still land in the double-marker layer since
the $Y$ remainders are nonempty.

Now delete all copies of a minimal high $Q$ of $D\setminus K$.
There are exactly three, unlabelled, $X$ and double, by the
[common layer theorem](CommonLayer.md#the-common-side). Every proper
subremainder in $P$ misses $W$, so closure survives. The threshold
and each marker count drop by one. Peaks lose three hits and
the other points of $W$ start at most at $k'+1$ and lose at least
two net hits. All other non-marker points had slack at least three
and gain at most one. This smaller family retains the unlabelled $H$,
contradicting minimality. Thus every maximal $B$ belongs to $C\setminus D$,
since it meets $W$ and all high members of $D$ lie in $\widehat X$.

**Second test.** Every such $B$ contains a point of $M$ of original
frequency $k$ that occurs only at $L,H$ in the $Y$ overlap.
Again add the $X$ copy of $B$, this time deleting all copies of
the first **two** members of $\mathcal Q$. The
[initial segment argument](BlockDeletion.md#deletion-lemma) applies.
At most one $Y$ copy was deleted. If none was, delete a minimal
remaining $Y$ copy. Each marker has now lost three hits net and
the size has decreased by six. Each point of $W$ has lost at least
five hits net. The only possible violation is a point hit by the
addition with slack exactly three. Such a point must exist by
minimality. It lies in $M$, has original frequency $k$ and has
only the two hits $L,H$ on the $Y$ loss list, since all of $X$
contains $M$ by the common layer theorem.

## Two close frequencies

There is a $Z\in Y\cap D$ outside $\widehat X$. Indeed
$`|Y|=t-u_Y\ge\gamma+u_X-2`$, at most $\gamma-3$ members lie outside
$D$ and $Y\cap X\subseteq E\subseteq U_X$.
This $Z$ is low.
Fix a maximal $B$ as above containing this $Z$ and a peak $w\in B$.
We have $B\in U_Y$ by union with the $Y$ copy of $Z$.
Choose a minimal member $S$ of $P$ containing $w$ below $B$.
It is outside $\widehat X$ by the downset property, so it too
belongs to $C\setminus D$.

Delete all copies of $S$ and of a minimal high $Q$ as before, starting
from the original $G$. Proper subremainders of $S$ miss $w$, so
these deletions preserve closure. The copies of $S$ are unlabelled
and double, with possibly a $Y$ copy. If it has no $Y$ copy,
also delete a minimal member of the $Y$ layer, which preserves
closure as in [block deletion](BlockDeletion.md#deletion-lemma).
This layer contains $H$, so such a deletion is possible.

There are six deletions in total and three losses per marker.
All points off $W$ stay rare. Points in $S\cap W$ lose at least
five hits, and the others in $W$ lose at least three. Thus some
$w'\in W\setminus S$ must have had frequency at least $k'+1$ in
$G$, or the surviving family with its unlabelled $H$ would be
a smaller counterexample. This proves the frequency assertion.

We now have two distinct partial remainders
```math
B'=S\cup Z,\qquad T_0=S\cup L
```
containing $w$ without $w'$. Both lie in $C$ by union with a
$D$ copy. The first lies in $U_Y$ by union with the $Y$ copy
of $Z$, but is outside $\widehat X$ since it lies below $B$.
The second lies in both partners by union with $L$ in $X,Y$.

A partial remainder has the same number of copies in $F$ and $G$.
Indeed, neither $X$ nor $Y$ has partial members, so the copies
are in $C,P$ and whichever partners contain the remainder in $F$.
In $G$ there are two base copies and one single-marker copy per partner.
Call their number its **weight**. Thus $B'$ has weight three
and $T_0$ has weight four. Since the frequencies of $w,w'$
differ by at most one, the reverse remainders (containing $w'$
without $w$) have total weight at least six. There are at least
two of them. Adjoin $L$ to one to obtain a reverse remainder
$T_0'$ of weight four.

## A full remainder outside D

Every $y\in L$ is missed by a high member of $D$. Otherwise
members containing $w$ without $y$ have remainders in $C\setminus D$,
giving at most $6(\gamma-3)$ copies from $`C,P,X,Y,U_X,U_Y`$.
By cross coverage all of $X$ or all of $Y$ contains $y$.
Each low member on that side gives three hits of $y$ without $w$
using its own label, $P$ and one of $D,C$. Their number exceeds
$6(\gamma-3)+\delta$ by the supply estimate, impossible since
$w$ has frequency $k-\delta$ and $y$ has frequency at most $k$.

Choose $y\in L\setminus B$, possible since $L\in\widehat X$.
Form $V$ by adjoining to $B$ a high member of $D$ missing $y$.
Then $V$ lies in $C$ and both partners, since $B\in U_Y$
by union with $Z$ and every high member of $D$ lies in $U_X$.
It is high, misses $y$ and hits $M$ by the second test.
Hence $V\notin K$ and so $V\notin D$.
Also $V\notin X$, since it contains $Z\in Y$ but is not in $E$.
It cannot lie in $Y$ either, since then it would be a third
$Y$ overlap hit of the point from the second test.

## Counting the extra copies

The [partial deletion argument](PartialDeletion.md) uses only
the preceding sections. It gives at least six partial remainders,
so $\gamma\ge3+6+1=10$ including $K$ and $V$.

Use the [trace comparison](TraceCredit.md#counting-copies) with
its varying point $p\in L$ and the chosen peak $w$. All of $Y$
contains $p$. Thus $B',V$ contain $p$ through $Z$. Recall that
$N$ counts hits of $w$ without $p$ and $N'$ the reverse.

Consider partial remainders which contain $p$ or miss $w$, and
also include $V$. Let $c$ count these remainders and $x,y$ count
their respective $`U_X,U_Y`$ copies. All are in $C\setminus D$
outside both $X,Y$. They give the following improvements.

* The $x$ copies use $U_X$ slots outside $X$ distinct from $J$,
  the $q$ misses counted there and the high members of $Y$.
  Thus the lower bound on $B_0$ increases by $x$.
* The $2c$ base copies and $y$ partner copies are unavailable for
  $N$. None was already excluded as a high $Y$ overlap.
* The four copies of $T_0'$ contribute to $N'$ and were not counted
  among low members or their partners. The $U_X$ copy of $L$
  also contributes one, since the earlier lower bound counted only
  $Y$ partner copies.

In particular,
```math
\begin{aligned}
B_0&\ge\gamma+r+q-1-b+d_0+x,\\
N&\le2\gamma-6-2c_0+3q+4(a-i)+u_Y-l_Y-2c-y,\\
N'&\ge3B_0+3f+l_Y-b+5 .
\end{aligned}
```
Each selected remainder contributes its number of copies plus two for
membership in $U_X$ to $2c+3x+y$. The four remainders $`B',T_0,T_0',V`$
give $3+6+6+6=21$. If there are at least three distinct partial
intersections with $W$, adjoining $L$ to a representative of a third
intersection gives six more. Otherwise the
[two-intersection bound](PartialDeletion.md#two-intersections)
gives reverse weight at least nine, hence at least five beyond $T_0'$.
In either case $2c+3x+y\ge26$.

Using $N'\le N+\delta$ and the same substitutions as in the trace
argument gives
```math
m\ge2\gamma+2(r-a)+2l_Y-b+d_0+30+f+2j
  \ge 2\gamma+42+f+2j.
```
Thus $a\ge2m-f-j\ge4\gamma+84+f+3j\ge4\gamma+88$,
and $r\ge a+b+2\ge4\gamma+92\ge132$. $\square$

[Lean](../../lean/Frankl/Blockers.lean) proves closure for adding
a maximal missing single-marker copy and for erasing all copies
of a remainder minimal among those hitting a specified point.
It also checks the numerical implications. Applying these lemmas
to the original family, balancing the layers, counting copies and
using minimality remain written arguments.
