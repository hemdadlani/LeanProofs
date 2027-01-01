# Choosing a trim contained in the middle collision

In a minimum-cardinality counterexample to Frankl's conjecture,
fix a marker of a triple with exactly three collisions. Suppose
a permitted trim $I$ has excess two. Use the
[layer notation](NoExcessOne.md#setup) and write

```math
K=D\cap C=\lbrace R,J,H\rbrace,\qquad
R\subsetneq J\subsetneq H,\qquad M=H\setminus J.
```

By [trimming the high members](TrimHigh.md) and
[coverage on the longer side](ShortCoverage.md), the
[shorter overlap restrictions](NestedShort.md) apply.
Every member of the longer side $X$ contains $M$. The overlap
$Y\cap U_Y$ is entirely high and contains $J,H$.

**Theorem.** At most one member of $I$ meets $M$. If one does,
call it $S$. Then $S$ is low, every other trimmed member except
possibly one high member is contained in $S$, and $X\subseteq U_X$.
We can replace $S$ by a low member missing $M$ and keep excess two.

Thus whenever there is an excess-two trim, there is one for which
every trimmed member is contained in $J$. For this choice the
[critical point](NestedShort.md) in $M$ has slack exactly one.

## Two absent remainders

Suppose some trim member meets $M$. Write

```math
\mathcal Q=\lbrace Q\in D\setminus K:W\subseteq Q\rbrace,\quad
\widehat X=X\cup U_X,\quad
\widehat Y=(Y\cup U_Y)\setminus I,
```

where $W=H\setminus L$. Work in the [projection](BlockDeletion.md)
$G$ with both markers critical. Every trim member is in $D$,
so one meeting $M$ contains $H\setminus R$ by adjoining $R$.
Write $t_p$ for the number of trimmed members containing $p$.
The [slack formula](NestedShort.md#which-points-can-obstruct-a-restoration)
gives the following bounds.

* Points of $M$ have slack at least $1+t_p\ge2$.
* Points of $J\cap L$ have slack at least three. For those common
  to $X$ the slack is at least $3+t_p$, using the collisions $J,H$
  and the shorter overlap member $J$.
* Points of $R\cap L$ have slack at least four.

Call $Q\in\mathcal Q$ absent if it has no $\widehat X$ copy.
The absentees form a downset by closure under adjoining $D$.
We first show that **at least two are absent**.

If at most one were absent, every minimal member of
$\mathcal Q\cap\widehat X$ would have at most one proper
predecessor in $\mathcal Q$. By the
[high predecessor bound](NestedShort.md#a-restriction-on-high-predecessors)
it would miss $M$, hence be in $U_X$ and outside $X$.
Upward closure puts all nonabsentees in $U_X$. The possible
absentee also misses $M$. Thus all high members of $X$ are in
its overlap, using a $C$ copy for those outside $\mathcal Q$.

At least one projected single layer has no high minimum.
Otherwise take a minimal member of $\mathcal Q$, which exists by
the [supply bound](ShortCoverage.md#the-projected-family).
Delete all its copies and fill each missing single deletion by
deleting a high minimum on that side. Its surviving proper
subremainders are low. The four high deletions lower both marker
counts and the threshold by two, enough by the slack bounds to
give a smaller counterexample.

Now apply the [two frequency comparisons](LowUnlabelled.md#the-two-frequency-comparisons).
The test point is missed by some member of $X$, so is in $J$
and only $R$ can give a collision hit without it. The possible
absentee is outside $U_X$ and its two indicators sum to at most
one. The low count allows duplication at $L$ even if $L\notin Y$.
We have $L,H\in X$, no low member of $D\cap U_Y$, and every
minimum of $\mathcal Q\cap\widehat X$ is outside $X$, as needed
for the repeated-trace bound. Thus both alternatives give the
same numerical contradictions as there.

## Excluding two hits

Use the [deletion lemma](BlockDeletion.md#deletion-lemma) throughout.
The unlabelled $H$ survives, exterior slack exceeds every threshold
drop below, and restorations in $D$ add no exterior hits.
No minimal member of $\mathcal Q$ has both singles, by the four-copy
deletion above.

If two trim members met $M$, all points of $L$ would have slack
at least three. Delete the first two members of $\mathcal Q$
in any inclusion-respecting order and balance by deletions.
The threshold must drop by four, since a drop of at most three
would give a smaller counterexample. Thus some single layer loses
both remainders. Every minimal member must have a single, and any
two minima can be taken first together, so their unique sides agree.
The common side cannot be $\widehat X$ by the absentees.
Hence all of $\mathcal Q$ lies in $\widehat Y$ by upward closure.
The trim must then be entirely low. Delete the three copies of a
minimal member and restore a maximal trim member. Both markers and
the threshold lose one, $W$ loses three hits, and points of $L$
gain at most one. This is impossible.

There is therefore a unique trim member $S$ meeting $M$.
It is maximal in $I$.

## The unique hit is low

Every high $V\in D\setminus K$ meeting $M$ contains a low member
of $D$ meeting $M$. Otherwise take an inclusion-minimal member
$V_0$ of $D$ below $V$ meeting $M$. It is high. Choose a minimal
high predecessor $Q$ of $V_0$ in $\mathcal Q$, which exists by
the high predecessor bound. Delete all copies of $V_0,Q$ and
balance. Closure holds because every proper subremainder of
$V_0$ in $P$ misses $M$, and those of $Q$ are low. Here every
subremainder in $P$ of a member of $\mathcal Q$ is in $D\setminus K$.
The threshold drops by at most four and $W$ loses at least two
more hits than the drop. Outside $R$ in $L$ the two base copies
of $V_0$ suffice by slack two, and on $R\cap L$ slack four
suffices. This is impossible.

Suppose $S$ is high. Take such a low member below $S$. Its union
with any low trim member below $S$ would be low, meet $M$ and
belong to $Y\setminus U_Y$ since a partner copy would put $S$
in the partner. It would be trimmed by the downset property,
contradicting uniqueness. All four or more low trim members
therefore lie outside the downset of $S$.

Take any first two absentees in inclusion order, which can come
first overall. Delete all their copies. Let $j$ count their
$\widehat Y$ singles. Restore $j$ successive maximal trim members
outside the downset of $S$, ignoring the deleted remainders.
There are enough by the preceding paragraph. As in
[the restoration argument](LowUnlabelled.md#restoring-two-trimmed-members),
the surviving trim stays a downset on surviving remainders and no
deleted remainder can be regenerated. The threshold and marker
counts drop by two and $W$ loses at least four hits net.

Points of $M$ gain nothing. Points of $J\cap L$ common to $X$
have enough slack for all restorations. For the others only $j=2$
needs checking. Thus no minimal absentee can lack both singles,
since we could take it first and have $j\le1$. But a minimal
member of $\mathcal Q$ below $S$ lacks the $Y$ single by upward
closure, so has just the $X$ single. Deleting its three copies
together with any high minimum of $\widehat Y$ rules out such a
high minimum. Each of the two deleted $Y$ singles therefore
contains a low member of $Y$ since its subremainders lie in
$D\setminus K$ and $D\cap U_Y$ has no low member. Both hit every
point missed by $X$. This contradiction proves $S$ is low.

## A replacement

No minimal absentee can have a $Y$ single, by deleting its three
copies and restoring $S$. Start the pair deletion with a minimal
absentee $Q_0$. The second absentee $Q_1$ must have the $Y$ single,
since otherwise the four base deletions suffice. Both miss $M$
by the high predecessor bound.

No minimal member of $\widehat X$ can contain $M$. Otherwise
use that member to balance the lost $Y$ single. Its hit on $M$
suffices for a drop of three, and five high copies are lost on
$W$. Thus $X\subseteq U_X$, since a nonempty $X\setminus U_X$
would be a downset in $\widehat X$ whose members all contain $M$.

Any surviving trim member outside the downset of $S$ would let us
restore one maximal such member after the pair deletion. It misses
$M$, so slack two there and three elsewhere on $L$ suffice for a
drop of two. The only possible exception is $Q_0$ itself, since
$Q_1$ has its $Y$ single and is not trimmed.

Finally $Q_1$ must have a proper predecessor in $\widehat Y$.
Otherwise delete both copies of $Q_0$ and only the $Y$ single
of $Q_1$, restoring $S$. Removing $Q_0$ is safe by minimality
in $\mathcal Q$. The restored copy cannot regenerate the deleted
single since $S$ meets $M$ and $Q_1$ misses it. The net threshold
and marker drop is one, $W$ loses three hits and all points of $L$
gain at most one, impossible.

Choose a minimal $\widehat Y$ member $T$ properly below $Q_1$.
The only possible high predecessor $Q_0$ has no $Y$ single,
so $T$ is low, in $D$ and thus in $Y\setminus U_Y$. It misses
$M$. Every proper predecessor of $T$ in that difference is
already in $I$ and none is $S$. Replacing $S$ by $T$ therefore
gives a downset of the same size. Both are low, so the excess
is unchanged. This proves the theorem. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks that the swap
preserves the downset property given maximality, minimality and
$S\not\subseteq T$. The existence of these members, the deletion
arguments and the frequency comparisons are written proofs.
The all-miss case remains open.
