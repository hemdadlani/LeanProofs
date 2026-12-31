# Coverage at an entirely high shorter overlap

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture, suppose a marker of a triple has exactly three collisions
and a permitted trim has excess two. Call the longer side $X$ and the
shorter side $Y$. If the shorter overlap is entirely high, every member
of $X$ contains $M=H\setminus J$ in the
[nested chain](NestedChain.md) $R\subsetneq J\subsetneq H$.

Use the [layer notation](NoExcessOne.md#setup) and the
[projection and deletion lemma](BlockDeletion.md). We adapt the
[partner argument](LowUnlabelled.md) without assuming $L\in D$.
Suppose some member of $X$ misses a point of $M$. Cross coverage
puts that point in every member of $Y$. Thus every member of
$Y\cap D$ contains $H\setminus R$, since its union with $R$ belongs
to $K=\lbrace R,J,H\rbrace$ and must be $H$.

## The projected family

Write $r=|X\cap U_X|$, let $a$ count its high members, and put
$b=|Y\cap U_Y|$. Both overlaps contain $H$. For the trim $I$
of length $r-b$ with $s(I)$ high members, we have

```math
r=a+b+s(I)+\delta+3,
```

where $w\in W$ has maximum original frequency $k-\delta$ on $W$.
In particular the trim has $a+\delta+3\ge4$ low members. Every
member of $Y\setminus U_Y$ belongs to $D\setminus K$ since a $C$
copy would put it in $U_Y$. This includes every low member of $Y$.
There is no low member of $D\cap U_Y$, since adjoining any low
member of $Y$ to it would give a low member of the overlap.
Adjoining a low trim member to a low member of $X\cap U_X$ puts
$L$ in $X\cap U_X$ by cross coverage.

The single-marker layers after projection are

```math
\widehat X=X\cup U_X,\qquad
\widehat Y=(Y\cup U_Y)\setminus I.
```

The surviving difference $T=(Y\setminus U_Y)\setminus I$ is a
downset in $\widehat Y$. Indeed a member of $U_Y$ below a member
of $T$ would put the latter in $U_Y$ by adjoining its $D$ copy.
Writing $\gamma=|C|$ and $u_X,u_Y$ for the partner sizes gives

```math
|T|=t-u_Y-r\ge\gamma+u_X-2-r\ge\gamma-2\ge1.
```

Write $\mathcal Q$ for the high members of $D\setminus K$.
The [supply bound](BlockDeletion.md#how-many-high-remainders-are-available)
gives $3|\mathcal Q|\ge |D|-4-a\ge r+b-1\ge5$, using
$|D|\ge t=|X|+u_X\ge2r$ and $r\ge a+b+3$. Both projected single layers
are upward closed within $\mathcal Q$ by union with $D$ copies.
Every subremainder in $P$ of a member of $\mathcal Q$ belongs to
$D\setminus K$, since a contained $C$ copy would put that member
in $C$.

For $p\in L$ its slack in the projection is its original deficit
plus its hits in $K$ and in the two loss lists, minus $r+1$.
Here the two $E$ hits offset two of the threshold drop $r+3$.
If $p$ is missed by $X$, it occurs throughout the $Y$ list
and at $L,H$ in the $X$ list. If common to $X$, it hits the
entire $X$ list and at least $H$ and its trim hits on the other
list. In this second case every point of $H\setminus R$ hits the
entire trim. Consequently

* every point of $L$ has slack at least two,
* on $R\cap L$ slack is at least four for points omitted by $X$
  and at least three plus the number of trim hits for all others.

## Excluding high minima on the projected shorter side

Deleting all copies of the first two members of $\mathcal Q$ in
any inclusion-respecting order preserves closure. Every surviving
proper subremainder of either is low. If $i,j$ respective single
copies are lost, balance by deleting successive minimal singles
on the side losing fewer. The threshold and marker counts drop by
$2+\max(i,j)$ and $W$ loses at least two more hits than this.
Exterior points are protected by the deletion lemma, and the
unlabelled $H$ always survives. For a drop of three, one hit on
all of $H\setminus R$ suffices by the slack bounds. When $i=1,j=0$
we can take such a balancing deletion from $T$.

Call a second member eligible if the chosen pair can start an
inclusion-respecting order. No minimal member of $\mathcal Q$ has
both singles. Deleting its four copies would lower the threshold
and both marker counts by
two and remove four hits on $W$, giving a smaller counterexample.
If one has only the $X$ single, no minimal member of $\widehat Y$
can be high, by deleting its three copies and that high single.

Suppose $\widehat Y$ has a high minimal member. Thus every minimal
member of $\mathcal Q$ lacks the $X$ single. If the trim has a high
member $S$, take a minimal $Q_0\in\mathcal Q$ below or equal to $S$.
It has neither single since $S\notin\widehat Y$. If $Q_0\ne S$,
take the second member below or equal to $S$ in an order starting
with $Q_0$. These two can come first overall, and neither has a
$Y$ single. The pair deletion above works with drop two or three.
If $Q_0=S$, take any eligible second member. Now $i,j\le1$ and $Q_0$ itself
contains $H\setminus R$, again impossible.

Thus the trim is entirely low. A minimal member of $\mathcal Q$
with only the $Y$ single could be deleted in all three copies
while restoring a maximal trim member. On surviving remainders the
remaining trim is still a downset in the original difference, and
the deleted remainder cannot be regenerated. The threshold and
marker counts drop by one, $W$ loses three hits and points of $L$
gain at most one, impossible. Hence a minimal $Q_0$ has neither
single. Take any eligible second $Q$. The pair deletion works unless
$Q\in\widehat Y$ and $Q$ misses some point of $H\setminus R$.
Then $Q$ misses all of $M$ by the collision rule. It is minimal
in $\widehat Y$, since the only possible proper high predecessor
is $Q_0$ and any low predecessor would belong to $Y\cap D$.

Delete the two copies of $Q_0$ and just the $Y$ single of $Q$,
restoring a maximal trim member. As above restoration preserves
closure after removing $Q_0$. It cannot create a proper $Y$
predecessor of $Q$ since the restored member contains $M$.
The same drop of one and loss of three hits on $W$ give a
contradiction. This proves that no minimal member of
$\widehat Y$ is high.

## Passing to the partner

Every member of $\mathcal Q\cap\widehat Y$ therefore contains a
low member of $Y\cap D$ and hence contains $H\setminus R$.
Indeed any minimal projected $Y$ member below it lies in
$D\setminus K$. In $D$ the high and low alternatives are
exhaustive, so this minimum is low and cannot be in $U_Y$.

At most one member of $\mathcal Q$ lacks the $X$ single.
Otherwise take the first two such absentees, possible since they
form a downset. Delete all copies and restore $j$ successive
maximal trim members among surviving remainders. There are at
least four low trim members available. The remaining trim stays
a downset in the surviving original difference and no deleted
remainder can be regenerated. The threshold and marker counts
drop by two, with at least four net hits lost on $W$. On
$H\setminus R$ the $j$ lost singles alone cover all restorations.
On $R\cap L$ the slack bounds cover the drop and all restorations.
This contradiction proves the assertion.

Write $Q_0$ for the possible absentee. Suppose a minimal member
$Q$ of $\mathcal Q\cap\widehat X$ belongs to $X$. If it has a
proper predecessor in $\mathcal Q$, only $Q_0$ is possible and
$Q_0$ has no $Y$ single, since a low member of $Y$ contained in
$Q$ would force $Q=H$. Delete $Q_0,Q$ first. Here $i=1,j\le1$,
and either the lost $Y$ single or the balancing deletion from
$T$ covers $H\setminus R$, a contradiction.

Otherwise take $Q$ first and any eligible second member. Then $Q$ has no
$Y$ single, so $j\le1$. The same argument works for $i=1$.
For $i=2$ the drop is four. Choose all $2-j$ balancing deletions
from the remaining $T$ if possible. If this is impossible then
$|T|=1$, so $\gamma=3$ and $C=K$. Now $P=D$, so every minimal
member of $\widehat Y$ is low and hence in $Y$. Every member of
$\widehat Y$ contains such a low minimum, so arbitrary balancing
minima suffice in this case. Thus both lost $Y$ singles contain
$H\setminus R$, and at least one balancing single contains a
member of $Y$. Together with $Q\in X$ this covers $L$ by cross
coverage, giving the one hit needed on $R\cap L$. The two hits
on $H\setminus R$ suffice as well.

Thus every minimal member of $\mathcal Q\cap\widehat X$ belongs
to $U_X$, and upward closure puts all of $\mathcal Q$ except
possibly $Q_0$ in $U_X$. Every high member of $X$ lies in its
overlap, using its $C$ copy if outside $\mathcal Q$.

## Frequency comparison

Choose $p\in L$ omitted by a member of $X$ with $i$ high hits
in $X$ satisfying $2i\ge a$. For $a\ge2$ apply minimality to
the high members of $X$ after stripping their intersection.
For $a=1$ choose a point of $L$ omitted by a proper low overlap
member. All of $Y$ contains $p$. Let $f\ge1$ count its low hits
in $X$, and let $B$ count the low members of $Y$. Let $N$ count original
hits of $w$ without $p$, $N'$ the reverse, and $q,u$ the
contributions to $N$ from $U_X\setminus X,U_Y$ respectively.
Let $\epsilon$ indicate $Q_0\in Y\setminus U_Y$ and $\tau$
indicate $p\notin Q_0$, both zero if there is no absentee.
Then $\epsilon+\tau\le1$.

```math
\begin{aligned}
B&\ge\gamma+r-2-b+q-\epsilon,\\
3B+3f-1&\le N'\le N+\delta,\\
N&\le2\gamma+2\tau+3q+4(a-i)+u,\\
u&\le\gamma-1.
\end{aligned}
```

Indeed each high member of $Y$ outside its overlap except possibly
$Q_0$ occupies a slot in $U_X$ outside $X$ and the $q$ misses.
Use $|Y|\ge\gamma+u_X-2$. For $N'$ count each low hit in $X,Y$
with its two base copies, allowing two shared base copies at $L$
and adding its $E$ copy. The upper bound follows from rarity of
$p$ and the frequency of $w$.

For $N$ count two base copies for each of at most $\gamma-3$
remainders in $C\setminus D$, three for each of the two proper
collisions and two for each of at most $\tau+q+a-i$ remainders
in $\mathcal Q$. Add $q+a-i$ partner copies in $U_X$, $a-i$
in $X$ and $u$ in $U_Y$. No member contributing to $u$ belongs
to $\mathcal Q$, since it would contain a low member of $Y$.
This leaves at most $\gamma-3$ noncollisions and two collisions.

Consequently, using $2i\ge a$, $3\epsilon+2\tau\le3$ and $f\ge1$,

```math
0\ge N'-N-\delta
\ge3(r-b)-6-2a-3\epsilon-2\tau-\delta+3f
\ge a+3+2\delta+3s(I)>0.
```

This contradiction proves the theorem. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the supply estimate,
the slack needed for restorations and the final numerical contradiction.
The family constructions, minimality and counts are written arguments.
Together with [trimming the high members](TrimHigh.md), this puts
every excess-two case under the hypotheses of the
[remaining orientation](NestedShort.md).
