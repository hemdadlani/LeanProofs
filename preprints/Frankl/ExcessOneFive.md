# Excluding excess one with two high shared remainders

[Overlap five](FifthOverlap.md) · [Block deletion](BlockDeletion.md)

**Proposition.** In the [three-collision setting](BlockDeletion.md#result-and-hypotheses)
at $r=5$ with $s=2$, no permitted trim can have excess $h=1$.

Suppose one does, and fix it. By the [earlier restriction](FifthOverlap.md#both-remaining-cases-need-a-further-high-overlap-copy)
and (1) of block deletion, $3\le z\le4$ and $s(I)\le1$.
Write $R,J,H$ for the members of $K$, with $R$ low and $J,H$ high.
Every low member of $D$ lies in $R$ by adjoining $R$. Since $l\ge2$
and $d\ge l+6$, (2) gives $3n\ge d+l-7\ge3$.

## The side may depend on the witness

Fix **any** minimal high member $Q$ of $D\setminus K$. Apply the
[deletion lemma](BlockDeletion.md#deletion-lemma) to this one member.
If balancing is needed, choose a minimal member of the opposite
original difference after trimming whenever possible. This difference
is a downset in the corresponding single-marker layer.

By minimality a point $x\in L\setminus Q$ must violate the new
threshold. Its slack in $G$ was at least the number of members of
$K$ containing it, hence at least one. As the threshold drops by at
most two, the drop must be two, the slack one, and no deleted member
can contain $x$. Thus $Q$ has at least one single-marker copy and
both $R,J$ omit $x$. Their union lies in $K$ and is high but misses
$x$, so $R\subsetneq J$.

The two loss lists contain $x$ exactly six times. Indeed at least
six occurrences are forced by cross coverage and the two copies
of $H$, in addition to one in $K$ and two in $E$, against a threshold
drop of eight when forming $G$. Thus one list contains $x$ only at
$H$, the other throughout. Denote the corresponding sides by $X,Y$
respectively, with partners $`U_X,U_Y`$ and overlap sizes $`l_X,l_Y`$.
Every member of $Y$ contains $x$ by cross coverage.

Adjoining the two copies of $J$ to a member of the first list
other than $H$ produces a high member of $X\cap U_X$ omitting $x$.
Hence at most one high member other than $H$ occurs in $Y\cap U_Y$
since $z\le4$. Every low member of $Y$ is outside $D$, as all low
members of $D$ omit $x$. In particular
```math
\gamma\ge3+(l_Y-2)=l_Y+1.
```

## A common conclusion for all orientations

All members of $Y\setminus U_Y$ are in $D\setminus K$, hence high.
Since at most one high member was trimmed, $l_Y\ge4$. The number
in that difference remaining after trimming is
```math
t-|U_Y|-5\ge\gamma+|U_X|-7\ge1.
```
For $l_Y=5$ use $\gamma\ge6$ and $l_X\ge2$. For $l_Y=4$ use
$\gamma\ge5$ and $l_X=5$. If $Q$ had no copy on side $Y$ then
the balancing deletion there would contain $x$, a contradiction.
Thus $Q\in U_Y$ because $Q$ omits $x$.

Even if the orientation varies, **every** minimal high member of
$D\setminus K$ therefore belongs to $U\cup V$. Union with unlabelled
supersets gives the same conclusion for every high member there.

Now fix the orientation from just one witness. All of $Y\setminus U_Y$
lies in $U_X$ and is disjoint from $X$, since $X\cap Y\subseteq E$
and the only high member of $E$ is $H\in U_Y$. Consequently
```math
\gamma+|U_X|-2-l_Y
\le |Y\setminus U_Y|
\le |U_X|-l_X,
```
contradicting $\gamma\ge l_Y+1$ and $l_X\ge2$. $\square$

This is a written proof. In particular it excludes $z=4$ when
$s=2$, and for $z=3$ it forces $h=2$ for every permitted trim.
