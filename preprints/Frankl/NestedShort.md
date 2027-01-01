# A nested chain with an entirely high shorter overlap

[Three-collision projection](BlockDeletion.md#inputs-from-the-first-descent) · [Restoring two members](LowUnlabelled.md) · [Chain reduction](LowMarker.md)

In a minimum-cardinality counterexample to Frankl's conjecture, fix a
marker of a triple with exactly three collisions. Suppose a permitted
trim has excess two. By the [chain reduction](LowMarker.md) the
collisions are all high and have remainders

```math
K=D\cap C=\lbrace R,J,H\rbrace,\qquad R\subsetneq J\subsetneq H.
```

Use the [eight layers](NoExcessOne.md#setup). Write $M=H\setminus J$,
$W=H\setminus L$. Call the side with the larger overlap $X$ and the
other $Y$, with partners $U_X,U_Y$. Suppose the shorter overlap
$Y\cap U_Y$ is entirely high and **every member of $X$ contains $M$**.
The latter condition holds whenever some low member of $Y$ misses
a point of $M$. Indeed every low member of $Y$ lies in $D$, since
a $C$ copy would give a low overlap member. A member of $D$ meeting
$M$ contains $H\setminus R$, by adjoining $R$ to obtain $H$ in $K$.
Thus a low member missing a point of $M$ misses all of $M$, and
cross coverage applies.

**Proposition.** Some $x\in M$ has original frequency $k$ in the
family of size $2k+1$ and occurs in the $Y$ overlap only at $H$.
At most two members of the trim meet $M$. Furthermore $J$ belongs
to the $Y$ overlap, and every high member of $D\setminus K$ meeting
$M$ has at least two proper high submembers in $D\setminus K$.

## Which points can obstruct a restoration?

Let $a,b$ count the high members of the overlaps on $X,Y$, respectively.
Put $r=|X\cap U_X|$. By the [excess formula](BlockDeletion.md#inputs-from-the-first-descent),

```math
r=a+b+s(I)+\delta+3,
```

where $s(I)$ counts high members in the trim $I$ on $Y$, and
$\delta$ is the smallest original deficit on $W$. The trim has
$a+\delta+3\ge4$ low members. The $X$ overlap also has low members.
Adjoining any low member of $Y$ in $D$ to a low member of the
$X$ overlap yields $L$ in that overlap. There is no low member
of $D\cap U_Y$, since joining it to a low member of $Y$ would put
a low member in the $Y$ overlap.

For a point $p\in L$ let $d_p$ be its deficit below $k$ in the
original family, $c_p$ its number of hits in $K$, $h_p$ its hits
in the $Y$ overlap besides $H$, and $t_p$ its hits in $I$. If all
of $X$ contains $p$, its slack in the projected family is exactly

```math
d_p+c_p+h_p+t_p.
```

Indeed the two loss lists cost $r+1+h_p+t_p$ hits, and the projection
also loses $c_p$ hits in $K$ and two in $E$ against a threshold drop
of $r+3$. If some member of $X$ omits $p$, then $p\in J$ and all of
$Y$ contains $p$. Its slack is at least three, by $c_p\ge2$ and the
two hits $L,H$ in the $X$ list.

Suppose either that $d_p+h_p\ge1$ for every $p\in M$ or that at least
three trim members meet $M$. Every trim member is in $D$, so in the
second case $t_p\ge3$ for every $p\in M$. In either case we have

* Every point of $L$ has slack at least two. Those of slack two
  occur throughout $X$ and miss the trim.
* For each point common to $X$, its slack is at least
  $2+\min(2,t_p)$. This covers a threshold drop of two even when
  up to two trim members are restored.

## Applying the restoration argument

These estimates suffice to repeat the
[two restorations](LowUnlabelled.md#restoring-two-trimmed-members)
and [passage to the partner](LowUnlabelled.md#passing-to-the-partner).
We detail why the changed hypotheses cause no other loss.

Write $\mathcal Q$ for the high members of $D\setminus K$. As there,
$3|\mathcal Q|\ge r+b-1\ge5$, and the surviving $Y$ difference has
size at least $\gamma-2\ge1$, where $\gamma=|C|$. No minimum of
$\mathcal Q$ has both single copies, by deleting its four copies.
Some minimum has no projected $Y$ copy, by taking a minimum below a
high trim member or using the one-restoration argument for a low trim.

If two members of $\mathcal Q$ are absent from the projected $X$
layer, take the first two such members in inclusion order, delete
all copies and restore as many trim members as the number of lost
$Y$ copies. The threshold drops by two. The slack estimates above
require two restorations and a violating point omitted by $X$.
Consequently every minimum without a projected $Y$ copy has an $X$
copy, since otherwise it could be first in this deletion. As in the
linked proof, this excludes high minima on the projected $Y$ side.
Both deleted remainders then contain low $Y$ members, since
$D\cap U_Y$ has no low member. Thus they hit every point omitted
by $X$, a contradiction.

The passage to the partner uses only the slack-two condition in the
first bullet and a low balancing member of the surviving $Y$
difference when the threshold drops by four. Thus all but at most
one member of $\mathcal Q$ lie in $U_X$, every high member of $X$
lies in its overlap and at least one projected single-marker layer
has no high minimum.

Finally use the [two frequency comparisons](LowUnlabelled.md#the-two-frequency-comparisons).
The test point is omitted by some member of $X$, so it belongs to
$J$. Hence **only $R$** can contribute a hit of the peak without
this point among the collisions, exactly the bound used there.
The lower count for the reverse hits allows a duplication at $L$
and remains valid if $L\notin Y$. Both the low and high traces of
$X$ contain $L$ as a member, since $L,H\in X$. All the displayed
inequalities therefore apply and yield the same contradiction.

This proves that some $x\in M$ satisfies $d_x=h_x=0$ and that
at most two trim members meet $M$.

## A restriction on high predecessors

Some low trim member misses $M$, so is contained in $J$. Adjoining
$J$ to it using the $D,C$ copies puts $J$ in the $Y$ overlap. Every
point in $R\cap L$ now has slack at least four. Indeed it hits all
three collisions, and the list on either side has at least two hits
from $L,H$ or $J,H$ while one list hits throughout.

Suppose a high $S\in D\setminus K$ meeting $M$ could come first
or second in an inclusion-respecting order of $\mathcal Q$.
Delete the first two and balance as in the
[deletion lemma](BlockDeletion.md#deletion-lemma). For threshold
drop $m\le4$, at least $m-1$ copies of $S$ are deleted. There are
always two base copies, and a drop of four requires both chosen
remainders on one single-marker side. Since $S$ contains
$H\setminus R$, every point of $L$ with slack less than four loses
at least $m-1$ hits and started with slack at least one. This gives
a smaller counterexample, impossible. A member with at most one
proper predecessor could be placed in these first two positions,
proving the claim. $\square$

The argument is written and uses the stated projection and
restoration results. By [trimming the high members](TrimHigh.md)
and [coverage on the longer side](ShortCoverage.md), these necessary
conditions now apply to every excess-two trim with three collisions.
The [trim replacement argument](TrimMisses.md) improves the bound
of two to one and shows how to avoid even that hit by changing
the trim. See also the [erasure bound](EraseHigh.md).
