# The remaining cases with five base losses

In the [three-collision, excess-two setting](VariableDeletion.md),
suppose erasing $W$ loses $n=5$ remainders of $P$. Write
$i,j$ for the losses of $\widehat X,\widehat Y$ with the trim
inside $J$. Thus $i=4$ or $5$ by [three deletions](SevenLosses.md)
and [variable deletion](VariableDeletion.md).

**Theorem.** Every point of $L$ hits at least two losses in $P$.
After erasure and balancing, some point exceeds the new threshold.
Every such point belongs to $M=H\setminus J$ and hits exactly two
losses in each of $P$ and $\widehat X$. They come from the same
two distinct pairs in both families. Its excess is at most
$i-3$. If $i=4$ then $j\le4$.

A point hits a loss if the merged sets contain it, counting a
fibre of size $a$ as $a-1$ losses. The pair $L,H$ supplies one
loss in every layer. No nonempty subset of $W$ lies in $P$.
Adjoining it to the five low longer overlap members would give
five losses in addition to the one at the empty remainder.

## Excluding a single base loss

Use the [balanced erasure](VariableDeletion.md#a-criterion-at-any-size).
Since $d\ge4$ and $j_0\le5$ there is no shortage. The threshold
drop is $h=5+i$, and charging restorations gives
$m=5+\max(i,j)\le10$. By the [frequency estimates](SevenLosses.md#a-point-with-only-one-loss-in-the-base)
the excess is at most $i$ on $M$, and at most three elsewhere
in $L$. Indeed points of $J$ common to $X$ have bound $h-7$,
and those missed by $X$ have bound $m-7$.

Suppose some point of $L$ hits just one base loss. The
[criterion](VariableDeletion.md#a-criterion-at-any-size) with
$z=3$ gives a point $p\in M$ of excess at least four.
For the exterior bound, all nonsingleton fibres of $P$ are
low/high pairs by that same argument. Hence $\widehat X$
contains at least five low members and $i$ high ones, giving
$t=|\widehat X|+r\ge5+i+6$ and
$|D|+b-h\ge t+2-h\ge8$.

An extra base loss hitting $p$ would cost two hits, impossible.
Thus all four other pairs in $P$ miss $p$, as do $i-1$ pairs
in $\widehat X$. These latter pairs belong to $U_X\setminus X$
since all of $X$ contains $M$. In particular
$|U_X|\ge r+2(i-1)$.

Let $g$ count members of $D$ meeting $M$ other than $L,H$.
Each contains $H\setminus R$ by the [chain rule](NestedShort.md).
Write $\gamma=|C|$. The hits of $p$ in $P$ number at most
$g+2+\gamma-3$ since only $\gamma-3$ members lie outside $D$.
The hits in $\widehat Y$ number at most $g+2+|U_Y|$ since
$Y\setminus U_Y\subseteq D$. The slack at $p$ before erasure
was at most two, since it lost at least four hits, restorations
miss $M$ and $h\le10$. Thus by the
[layer formulas](BlockDeletion.md#inputs-from-the-first-descent)

```math
\begin{aligned}
|D|+\gamma+t-r-6
&\le 2(g+\gamma-1)+(t-r-2(i-1))+(g+2+|U_Y|),\\
\gamma+|U_Y|+2i+2
&\le t\le |D|\le\gamma+|U_Y|+3g-2i+8.
\end{aligned}
```

Here $t\ge\gamma+|U_X|+|U_Y|-2$ and $r\ge6$.
Consequently $3g\ge4i-6$, so $g\ge i$ for $i=4,5$.

Take the first $i$ of these $g$ members in inclusion order.
Their images are distinct proper subsets of $L$ because the only
loss through $p$ is at $L,H$. For a chosen high member $S$,
$\pi T\subseteq\pi S$ implies $T\subseteq S$ for $T\in P$.
For low $S$ the same holds since otherwise $S,S\cup T$ give
a further loss through $p$. All such $T$ belong to $D$ since
$S\in D\setminus K$ and a contained $C$ member would put $S$
in $K$. Thus surviving proper subremainders miss $M$.

Every chosen high member contains a chosen low member by the
[minimal-member argument](EraseHigh.md#a-low-member-for-a-second-deletion).
So a point of $L$ omitted by any chosen image is omitted by a
chosen low member. It lies in $R$, starts with slack at least
four and hits every nonsingleton fibre by the one-loss criterion.
Its remaining slack is at least $4+10+i+j-m\ge2i$.
Exterior slack is also at least $2i$, since
$t\ge2r+2(i-1)$ and $|D|+b-h\ge t+2-h$.
Delete all copies of the chosen images and balance as in
[three deletions](SevenLosses.md#balancing-the-final-deletion).
The drop is at most $2i$ and common points lose at least $i$
hits beyond it. The unlabelled $L$ survives. This contradiction
excludes every point with just one base loss.

## The longer single layer

Every point of $L$ now loses at least two extra base hits, and a
further single hit in each single layer with five losses.
This protects all of $J\cap L$ since $h,m\le9$ unless
one single layer loses five. On $M$ the excess is at most two,
and two extra base losses suffice to prevent any violation
since for $i=5$ both losses also occur in $\widehat X$.
By minimality a violation exists, necessarily through a point
$p$ hitting exactly two base losses.

Suppose all losses hitting $p$ in $\widehat X$ lie over $L$.
As in the [single-layer argument](VariableDeletion.md#applying-the-argument-in-one-single-layer),
every projected subremainder of a proper low longer overlap member
has only a low lift. Among projected sets containing $p$ below
any such member, take the first two in inclusion order across
the union of these downsets. There are at least four candidates.
Adjoining either selected low lift to any nonsingleton fibre
of $\widehat X$ preserves distinct intersections with $W$ and
puts the images in a nonsingleton fibre hitting $p$. This fibre
must project to $L$, even if it has three members. Hence a point
of $L$ omitted by either selected set hits every loss of
$\widehat X$, hence at least four in each base layer. Its slack is at least
$1+4+8+1-m\ge4$. Exterior slack is at least $14-h\ge4$.
Deleting both images in all copies and balancing therefore gives
a contradiction, as surviving proper subremainders miss $p$.

Thus $p$ hits a loss away from $L$ in $\widehat X$. Since
$\widehat X\subseteq P$ and $p$ hits just two base losses,
both families have the pair $L,H$ and one other two-element
fibre through $p$. This gives excess at
most $i-3$. If $i=4$, equality $j=5$ would cost a further hit,
impossible. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the bound on $g$
from the size and frequency inequalities. The set constructions
and frequency comparisons are written. Both remaining cases
$(5,4)$ and $(5,5)$ are open.
