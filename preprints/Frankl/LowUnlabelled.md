# When the unlabelled layer contains the low remainder

[Projection and deletion](BlockDeletion.md) · [Shared low remainder](ThreeHighLifts.md) · [Frequency comparison](NoExcessOne.md#a-frequency-comparison)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture, fix a marker of a three-element member with exactly three
collisions. Suppose all three are high, the two proper collisions are
incomparable and $L\in D$. Every permitted trim has excess at least three.

## Setup

Use the [notation for the layers](NoExcessOne.md#setup). Call the
longer side $X$, the shorter side $Y$, and write $u_X,u_Y$ for the
partner sizes. Let $a,b$ count the high members of the two overlaps
in that order. Put $r=|X\cap U_X|$. Excess is positive and
[cannot be one](NoExcessOne.md). Suppose it is two.
The [excess formula](BlockDeletion.md#inputs-from-the-first-descent)
gives

```math
r=a+b+s(I)+\delta+3,
```

where $s(I)$ counts high trimmed members and $w\in W$ has maximum
original frequency $k-\delta$ on $W$. The longer overlap has a low
member. Adjoining $L$ to it puts $L$ in that overlap. By the
[shared remainder theorem](ThreeHighLifts.md) the shorter overlap
has no low member, so its size is $b\lt r$. All low members of $Y$
belong to $D$, since any member in $C$ would be in the overlap.
There is no low member of $D\cap U_Y$. Indeed the trim contains
$a+\delta+3$ low members of $Y$, and union with any one of them
would give a low overlap member. Both $X$ and $Y$ contain $L$ by
union with its $D$ copy.

Write $\widehat X=X\cup U_X$, $\widehat Y=(Y\cup U_Y)\setminus I$
for the projected single-marker layers of $G$. Every point of $L$
has slack at least two there, since it lies in at least two
collisions, both members of $E$ and at least $r+1$ loss-list entries.
The collision bound follows from incomparability. A point of slack
exactly two belongs to **all** of $X$ and misses the whole trim.
Indeed one list contains it throughout and the other only at $H$.
The $X$ list contains $L,H$, so the $Y$ list misses it somewhere,
and cross coverage applies.

The surviving part of $Y\setminus U_Y$ is a downset in $\widehat Y$
of size $t-u_Y-r\ge\gamma+u_X-2-r\ge1$.
Write $\mathcal Q$ for the high members of $D\setminus K$.
The [supply bound](BlockDeletion.md#how-many-high-remainders-are-available)
gives $3|\mathcal Q|\ge r+b-1\ge5$, so at least two are available.

## Restoring two trimmed members

We use the [deletion lemma](BlockDeletion.md#deletion-lemma).
For the first two members of $\mathcal Q$ in any inclusion-respecting
order, remove all copies. If $i,j$ single copies are lost on the two
sides, balance by deleting successive minima from the side losing
fewer. The threshold drops by $2+\max(i,j)$ and the marker, exterior
and $W$ estimates hold. Only points of $L$ need checking.
All deletions below retain the unlabelled $H$.

No minimal $Q$ in $\mathcal Q$ has both singles. Otherwise deleting
its four copies lowers the threshold by two and frequencies on $W$
by four, a contradiction. The same argument shows that if such a
$Q$ has just the $X$ single, no minimal member of $\widehat Y$ can
be high. Delete the three copies of $Q$ and that high single.

**Some minimal $Q$ has no $Y$ single.** If the trim has a high
member, take a minimal high remainder below it in $\mathcal Q$.
A projected $Y$ copy would put the trimmed member in $\widehat Y$
by upward closure. If the trim is entirely low and a minimum has
just the $Y$ single, restore a maximal trimmed member and delete
the three copies of that minimum. Closure holds as in the
[restoration argument](NoExcessOne.md#restoring-one-trimmed-copy).
The net loss is one hit of each marker and three hits on $W$ against
a threshold drop of one. Points in $L$ gain at most one and exterior
points gain nothing, a contradiction.

**At most one member of $\mathcal Q$ is absent from $\widehat X$.**
Otherwise take the first two among these absentees. They can come
first overall since the absentees form a downset. Here $i=0$.
Instead of balancing by further deletions, restore $j$ successive
maximal members of the trim, ignoring the two chosen remainders.
There are enough since the trim has at least four low members.
To see closure, work first on the remaining remainders of $P$
after the two deletions. There the surviving part of the trim
is still a downset in the original difference, so restoring
successive maxima preserves closure. Neither deleted remainder
can be regenerated since its surviving subremainders are low.

The threshold and both marker counts drop by two. At least four
hits on $W$ are lost net, and exterior points gain nothing. For
$j\le1$, the points of $L$ stay rare as the slack-two points miss
the trim. Thus every such pair must have $j=2$.

In particular a minimum with no $Y$ single cannot be an absentee,
since we could take it first in a pair. It has just the $X$ single,
so no minimum of $\widehat Y$ is high. Each chosen absentee
therefore contains a low member of $\widehat Y$. Indeed every
subremainder in $P$ lies in $D\setminus K$. The low member belongs
to $Y$ since $D\cap U_Y$ has no low member. Hence the absentee
itself belongs to $Y$ by its $D$ copy.

Now every point of $L$ hit by either absentee loses at least
three hits against at most two restored. A point missed by both
occurs throughout $X$. Its loss lists therefore cost at least
$r+1$ hits **plus** its hits in the trim, since the $Y$ list
also contains $H$. Its slack covers the threshold drop of two
and every restoration. This contradiction proves the assertion.

## Passing to the partner

Write $Q_0$ for the possible single absentee. It is minimal in
$\mathcal Q$. If it has a $Y$ single, the minimum with no $Y$ single
has just the $X$ single. As above, $Q_0$ then contains a low member
of $Y$. No high member of $X$ other than $H$ can contain $Q_0$,
by cross coverage.

**Every minimum $Q$ of $\mathcal Q\cap\widehat X$ is outside $X$.**
Suppose $Q\in X$. Its only possible proper predecessor in $\mathcal Q$
is $Q_0$. If this is a predecessor, it has no $Y$ single by the
preceding paragraph. Delete $Q_0,Q$ first and balance by deletion.
Then $i=1$, $j\le1$, and $Q$ hits every point of slack two,
enough for the drop of three.

If there is no predecessor, $Q$ is minimal in $\mathcal Q$ and has
just the $X$ single. Take it first in a pair deletion. A drop of
three is again impossible, so $i=2$ and $j\le1$. Since $\widehat Y$
has no high minimum, a minimal member of the surviving original
$Y$ difference before the pair deletion is low. Use it first when
balancing. It and $Q$ cover $L$. Every point with slack three
loses at least one hit, and those with slack two lose all three
copies of $Q$, enough for the drop of four.

By upward closure $\mathcal Q$ except possibly $Q_0$ lies in $U_X$.
All high members of $X$ therefore lie in the overlap, using their
$C$ copy for those outside $\mathcal Q$. Also **at least one projected
single-marker layer has no high minimum**. If some minimum of
$\mathcal Q$ has just the $X$ single we already know this.
Otherwise the minimum with no $Y$ single has neither. Delete its
two copies and a high minimal single on each side if both exist.
This lowers the threshold by two and frequencies on $W$ by four,
again impossible.

## The two frequency comparisons

Write $A,B$ for the low counts in $X,Y$. For any point $p\in L$
omitted by some member of $X$, all of $Y$ contains $p$.
Let $i,f$ count the high and low hits of $p$ in $X$.
Let $N$ count hits of $w$ without $p$ in the original family,
$N'$ the reverse, and $q,u$ the contributions to $N$ from
$U_X\setminus X$ and $U_Y$, respectively. Let $\epsilon$ indicate
$Q_0\in Y\setminus U_Y$, and $\tau$ indicate that $Q_0$ misses $p$.
Use zero for both if there is no absentee. Then $\epsilon+\tau\le1$.

```math
\begin{aligned}
B&\ge\gamma+r-2-b+q-\epsilon,\\
3B+3f-1&\le N'\le N+\delta,\\
N&\le2\gamma-3+2\tau+3q+4(a-i)+u,\\
u&\le A+a+2-\gamma-b.
\end{aligned}
```

Indeed every high member of $Y$ outside its overlap, except possibly
$Q_0$, occupies a slot of $U_X$ outside $X$ and outside the $q$
misses. Use $|Y|\ge\gamma+u_X-2$. For $N'$ count three labels per
low member of $Y$ and per low hit of $X$, losing two shared base
labels at $L$ but adding the $E$ copy. For $N$ there are at most
$\gamma-3$ remainders in $C\setminus D$, at most one collision since
the proper collisions cover $H$, and at most $\tau+q+a-i$ others.
Count two base labels each and a third at the collision, then add
the $q+a-i$ partner copies, $a-i$ original copies and $u$ opposite
partner copies. Finally $u+b\le u_Y\le |X|+2-\gamma$.

If $\widehat Y$ has no high minimum, then $u\le\gamma-2$.
A contributing member in $\mathcal Q$ would contain a low member
of $Y$ as above, impossible since all of $Y$ contains $p$.
Only $C\setminus D$ and at most one collision remain.
Choose $p$ occurring in at least half the high members of $X$
and omitted by a member of $X$. For $a\ge2$ use minimality after
removing their common intersection. For $a=1$ choose a point of
$L$ missing from one of the $r-a\ge4$ low overlap members.
Since $L\in X$, $f\ge1$. Consequently

```math
N'-N-\delta\ge3(r-b)-2-2a-3\epsilon-2\tau-\delta+3f>0.
```

Otherwise $\widehat X$ has no high minimum. Let $m$ count the
low members $S$ of $X$ with $S\cup W\in X$. If $S\cup W$ lies
in $\mathcal Q$, choose a minimum $Q$ of $\mathcal Q\cap\widehat X$
below it. A minimal member of $\widehat X$ below $Q$ is low, lies
in $D$ and cannot be in $X$ by union with $Q$, since $Q\notin X$.
Hence it is in $U_X$ and contained in $S$, putting $S$ in the
overlap. All remaining high remainders are in $C$,
so $m\le r-a+\gamma$.

By the [tagged family argument](TraceCredit.md#a-point-in-the-trace-family)
some $p\in L$ omitted by a member of $X$ satisfies

```math
4i+2f+m\ge2a+A+2j,\qquad f\ge j\ge1,
```

where $j$ counts its hits among the repeated low members. Here
$L$ repeats, and the tagged construction also works for $A=m$
by using only the high traces. The previous inequalities give

```math
\begin{aligned}
N'-N-\delta
&\ge2\gamma+3r-6-2b-3a-\delta-3\epsilon-2\tau-m+f+2j\\
&\ge\gamma+2(r-a-b)-6-\delta-3\epsilon-2\tau+f+2j>0.
\end{aligned}
```

This final contradiction proves the theorem. $\square$

The [other location of the low remainder](LowMarker.md) completes the
incomparable case. [Lean](../../lean/Frankl/MissingLow.lean) checks
the restoration estimates and both numerical contradictions. The
family constructions, counts and uses of minimality are written.
