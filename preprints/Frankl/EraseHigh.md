# Erasing the high block

In a minimum-cardinality counterexample to Frankl's conjecture,
fix a marker of a triple with exactly three collisions and suppose a
permitted trim has excess two. Use the [eight layers](NoExcessOne.md#setup)
and [nested-chain restrictions](NestedShort.md). In particular
$W=H\setminus L$, $M=H\setminus J$, every member of $X$ contains
$M$, and the shorter overlap $Y\cap U_Y$ is entirely high and contains
$J,H$.

Write $\pi S=S\setminus W$ and let $e(B)=|B|-|\pi B|$ count losses
in a family of remainders. Put

```math
n=e(P),\qquad i=e(X\cup U_X).
```

**Theorem.** We have $n+i\ge7$. Since $i\le n$, erasing $W$ must
reduce the size of $P$ by at least four.

## A low member for a second deletion

By [trim replacement](TrimMisses.md), choose an excess-two trim $I$
whose members are all contained in $J$. This changes neither $n$
nor $i$. Write $G$ for the [balanced projection](BlockDeletion.md)
with threshold $k'$, and put

```math
\widehat X=X\cup U_X,\qquad
\widehat Y=(Y\cup U_Y)\setminus I,\qquad
\mathcal Q=\lbrace Q\in D\setminus K:W\subseteq Q\rbrace.
```

Every point of $L$ has [slack](NestedShort.md#which-points-can-obstruct-a-restoration)
at least one in $G$, and points of $R\cap L$ have slack at least
four. Any member of $D$ meeting $M$ contains $H\setminus R$.

We claim that some $V\in D$ meeting $M$ is a proper subset of $L$.
Indeed $|X|\ge |C|+|U_Y|-2\ge |C|$, and only $|C|-3$ remainders
in $P$ are outside $D$. Thus at least three members of $X$ belong
to $D$. Choose one other than $L,H$. If low, it suffices. If high,
it belongs to $\mathcal Q$ and cannot contain $L$.

In the latter case take a minimal member $V_0$ of $D$ meeting $M$
below or equal to this high member. Suppose $V_0$ is high. It is
in $\mathcal Q$ and has a proper predecessor there by the
[high predecessor bound](NestedShort.md#a-restriction-on-high-predecessors).
Choose a minimal such predecessor $Q$. Delete all copies of $V_0,Q$
in $G$. Any subremainder in $P$ of either belongs to $D\setminus K$,
since a contained $C$ member would put the larger member in $C$.
Proper subremainders of $V_0$ miss $M$ and those of $Q$ are low.
Thus neither can be regenerated.

Balance the singles by deleting minima as in the
[deletion lemma](BlockDeletion.md#deletion-lemma). For a threshold
drop $m\le4$ the losses on $W$ are at least $m+2$. At least $m-1$
copies of $V_0$ are removed, since a drop of four requires both
chosen remainders to occur in one single layer. This protects every
point of $H\setminus R$ in $L$ even at slack one. Slack four
protects $R\cap L$, and the exterior and marker estimates of
the lemma apply. The unlabelled $H$ survives, a contradiction.
So $V_0$ is low and proves the claim.

Choose $V$ minimal among the low members of $D$ meeting $M$
properly below $L$. Every proper subremainder of $V$ in $D$
misses $M$.

## Erasure and balancing

Suppose $n+i\le6$. Write $r=|X\cap U_X|$, $b=|Y\cap U_Y|$ and
$d=r-b=|I|$. We have $b\ge2$, $d\ge4$ and at least $b+3\ge5$
low members of the longer overlap by the [excess formula](NestedShort.md#which-points-can-obstruct-a-restoration).
Both $L,H$ lie in that overlap. Also $L\in Y\cup U_Y$ since
$L\in D\cup C$ and we can adjoin a low member of $Y$. The trim
misses $M$, so $L$ survives. Thus all four layers of $G$ contain
the pair $L,H$.

We have $1\le i\le n$, hence $n\le5$ and $i\le3$. No nonempty
subset of $W$ belongs to $P$. Adjoining one to each low longer
overlap member would give at least five distinct losses in
$\widehat X$, which is closed under adjoining $P$.

Erase $W$ in $G$. The two base layers lose $n$ copies each since
the empty remainder is alone in its fibre. The singles lose $i$
and $j=e(\widehat Y)\le n$ copies. If $j\le i$, delete $i-j$
successive minimal projected $Y$ singles. Otherwise restore $j-i$
distinct images from the trim. Indeed $e(Y\cup U_Y)\le n$, so
the number of available images outside $\pi\widehat Y$ is at least
$d+j-n\ge j-i$. They form a downset in $\pi(Y\cup U_Y)$ since
$\pi\widehat Y$ is closed under adjoining $\pi P$. Restoring
successive maxima therefore preserves closure, just as deleting
an initial segment from the untrimmed image does.

The resulting family has threshold $k'-n-i$ with both markers
critical. Restorations add no exterior hits. The original exterior
slack in $G$ is at least $|D|+b\ge r+2b+1$, enough for this
drop and two more. The unlabelled $L$ survives.

## Where can the threshold fail?

Erasure alone loses at least four hits of every $p\in L$ from
the pairs $L,H$. If $p$ belongs to all of $X$, its slack in $G$
is at least its hits in $K$, its hits in the shorter overlap
besides $H$, and its hits in $I$ added together. The last term
covers all restorations hitting $p$. Thus the net slack is at
least $5-n-i$, and at least $7-n-i$ if $p\in J$, using $J,H$ in
$K$ and $J$ in the shorter overlap.

If some member of $X$ misses $p$, then $p\in J$ and all of $Y$
contains $p$. Write $f$ for its hits in the longer overlap,
including $L,H$. Its slack in $G$ is at least $f+1$ by the loss
lists, or $f+2$ on $R$. Put $m=n+\max(i,j)$ to include the worst
restoration cost. The net slack is at least $f+5-m$, or $f+6-m$
on $R$.

* For $i\ge2$ we have $n\le4$, so $m\le8$. Since $f\ge2$, only
  a point outside $R$ can exceed the threshold, by at most one.
* For $i=1$ we have $m\le10$. If every low longer overlap member
  hits $p$, then $f\ge6$. Otherwise every nonsingleton fibre of
  $P$ must hit $p$. Indeed adjoining a low longer overlap member
  missing $p$ to two distinct remainders of a fibre missing $p$
  preserves their different intersections with $W$. This gives a
  second loss in $\widehat X$ besides $L,H$, impossible. Thus the
  two base layers alone lose $2n$ hits, enough since $m\le2n$.

By minimality some point $p$ must still exceed the threshold.
We have proved that every such point lies in $H\setminus R$
and has excess exactly one. Moreover its only loss in $P$ is
at the pair $L,H$. Any further loss hitting it would improve the
slack bound by two from the two base layers.

## The last deletion

Fix one such $p$. It belongs to $V$. Every $T\in P$ with
$\pi T\subseteq V$ was already contained in $V$. Otherwise
$V\cup T$ and $V$ would be distinct members of $P$ in a fibre
hitting $p$ other than the fibre of $L$. Also every member of
$P$ contained in $V$ lies in $D$, since a contained $C$ member
would put the low $V$ in the all-high $K$. Consequently all
proper subremainders of $V$ in $\pi P$ miss $M$.
Delete every copy of $V$. It cannot be regenerated.

Every $q\in L$ omitted by $V$ belongs to **every nonsingleton
fibre** of $P$. Otherwise adjoining $V$ to two distinct members
of a fibre missing $q$ preserves their difference on $W$ and
gives a nonsingleton fibre hitting $p$ but missing $q$. This is
impossible since $L,H$ both hit $q$. Thus such a point lost
$2n$ hits on the base layers and two more at $L,H$ in the singles.
Even allowing for restorations its slack is at least
$1+2n+2-m\ge3$.

If $V$ has $u,v$ single copies respectively, balance as before.
The additional drop is $1+\max(u,v)\le2$. Every point of $V$
loses $2+u+v$ hits, at least one more than this drop. All other
points have sufficient slack, and both marker counts fall by the
drop. The unlabelled $L$ still survives. This smaller counterexample
is impossible, proving $n+i\ge7$. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks preservation of a
difference on $W$, the inclusion argument at a singleton fibre
and two numerical estimates. The choice of $V$, the balancing
constructions and the counts are written arguments.
[Three deletions after erasure](SevenLosses.md) strengthen the
bounds to $n\ge5$ and $n+i\ge8$.
