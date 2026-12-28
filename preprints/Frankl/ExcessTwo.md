# Excluding excess two at overlap four

[Block deletion](BlockDeletion.md) · [Arithmetic checks](../../lean/Frankl/ExcessTwo.lean)

**Proposition.** Under the [overlap-four hypotheses](BlockDeletion.md#restrictions-at-the-next-overlap)
in a minimum counterexample, the triple $(s,z,h)=(1,3,2)$ is impossible.

Use the previous notation and fix one permitted trimming list $I$. The
two low members of $K$ are nested by union closure. Write them as
$R\subsetneq J$. Every low member of $D$ is contained in $J$, since
adjoining $J$ gives a low member of $K$. Every high member of
$D\setminus K$ has union $H$ with either $R$ or $J$, since $H$ is the
only high member of $K$.

## Two deletions determine a side

By (2) of the previous note, the number $n$ of high members of
$D\setminus K$ satisfies $3n\ge d+l-3\ge6$. Fix any inclusion-minimal
one $Q$. It cannot have both single-marker copies in the projected
family $G$. Otherwise delete its four copies alone as in the
[deletion lemma](BlockDeletion.md#deletion-lemma). The threshold drops
by two, the markers lose two occurrences each and every point of $W$
loses four, enough for excess two. Each point of $L$ omitted by $Q$
has slack at least three since it belongs to all of $K$. Points outside
$H\cup T$ have slack at least $d+l$. This gives a smaller counterexample.

Now start an inclusion-respecting order of the high members of
$D\setminus K$ with $Q$ and use the deletion lemma on the first two.
For any necessary balancing deletions, prefer minimal members from the
remaining original differences $A\setminus U$ and $B\setminus V$ after
trimming and deleting. These are downsets in their respective remaining
single-marker layers. If a difference runs out, use any minimal member.

The threshold drops by $m\le4$. A point violating the new threshold
must be some $x\in L$ omitted by a chosen remainder, by the deletion
lemma and minimality. Such a point belongs to all of $K$, so it had
slack at least three. Thus $m=4$, its slack was exactly three, and
none of the deleted copies contains it. In particular both chosen
remainders omit $x$. One single-marker layer contained both chosen
remainders, since $m=2+\max(i,j)$. As $Q$ has at most one single-marker
copy, that layer is determined by $Q$.

The two original loss lists each have length four. Together they
contain $x$ exactly five times, since the losses from $K,E$ are three
and two, the threshold dropped by seven in forming $G$, and the slack
is three. One list contains $x$ only at $H$ and the other throughout
by the cross-pair property. Call their respective original families
$X,Y$ (a permutation of $A,B$), with partners $`U_X,U_Y`$ (the same
permutation of $U,V$). Every member of $Y$ contains $x$ by crossing
with an $X$ list member missing it.

Set $`l_X=|X\cap U_X|`$ and define $l_Y$ similarly. Since $l_X\ge2$,
there is a proper overlap member on side $X$ omitting $x$. Its union
with $Q\in D$ is still in the overlap, is high and omits $x$.
Thus $X$ carries the unique high overlap copy other than the two
copies of $H$, since $z=3$. This identifies the same side $X$ for
every choice of $Q$ and witness.

## The size contradiction

All $l_X-2$ low overlap members on side $X$ omit $x$. They belong
to $P=D\cup C$. Any low member of $X$ in $D$
is contained in $J$, forcing $J\in X\cap U_X$ by using the two
copies of $J$ in $D,C$. This is impossible since $x\in J$ and
only $H$ contains $x$ in that overlap. Hence the low overlap members
lie in $C\setminus D$, and
```math
\gamma\ge3+l_X-2=l_X+1.
```
Also $l_X\ge3$. Otherwise the overlap consists of two high members
and side $X$ is the trimmed side, with two low members in
$I\subseteq X\cap D$, just ruled out.

If $Q$ occurred only on side $X$, side $Y$ would require at least
one balancing deletion. Before deleting the two remainders its
original difference $Y\setminus U_Y$, after discarding any list $I$
on that side, has size
```math
t-|U_Y|-4\ge\gamma+|U_X|-6\ge 2l_X-5\ge1.
```
None of these members could be among the two remainders since all
contain $x$. Our first balancing deletion would therefore contain
$x$, a contradiction. Every minimal high $Q$ consequently occurs
on side $Y$ and lies in $U_Y$, since it misses its witness.

Finally $X\setminus U_X\subseteq D\setminus K$ consists entirely
of high members by the argument with $J$. Each contains a minimal
high $Q$ as above, hence belongs to $U_Y$ by union with its own
unlabelled copy. It cannot belong to $Y$, since $X\cap Y\subseteq E$
and $H$ is absent from the difference. Thus
```math
\gamma+|U_Y|-2-l_X
\le t-|U_X|-l_X
=|X\setminus U_X|
\le |U_Y|-l_Y.
```
This gives $`\gamma\le2+l_X-l_Y\le l_X`$, contradicting the lower
bound. $\square$

The Lean checks cover numerical implications. The deletion and
containment arguments are written proofs. No priority claim is made.
