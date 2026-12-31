# Locating a low member in the nested case

[Three collisions](BlockDeletion.md) · [Why the collisions are nested](LowMarker.md)

Fix a marker of a three-element member in a minimum-cardinality
counterexample to Frankl's union-closed sets conjecture. Assume exactly
three collisions and a permitted trim of excess two. By the
[chain reduction](LowMarker.md), all three collisions are high and

```math
K=D\cap C=\lbrace R,J,H\rbrace,\qquad R\subsetneq J\subsetneq H.
```

Use the [eight layers](NoExcessOne.md#setup). Write $H=\bigcup D$,
$E=\lbrace L,H\rbrace$, $W=H\setminus L$ and $M=H\setminus J$.
In $D,X,Y$ a low member is contained in $L$, and a high member
contains $W$. Any $Q\in D$ meeting $M$ contains all of $H\setminus R$,
since $Q\cup R$ is a collision outside $J$ and must equal $H$.

**Theorem.** Some low member of $D$ contains $H\setminus R$.
Moreover, if $L\notin D$ and both overlaps contain a low member,
exactly one original side $Y$ has a low member in $D$, and every
member of $Y\cap D$ contains $H\setminus R$.

## Finding a low member

The [block bounds](BlockDeletion.md#inputs-from-the-first-descent) give

```math
r=a+b+s(I)+\delta+3,\qquad
|X|+u_X=|Y|+u_Y=t,\qquad \gamma+u_X+u_Y\le t+2.
```

Here $\gamma=|C|$, $u_X,u_Y$ are the partner sizes, $a,b$ the high
counts in the overlaps of sizes $l_X,l_Y$, $r$ their larger size
and $s(I)$ the high count in the trim. The smallest original deficit
on $W$ is $\delta$. Both loss lists have length $r$ and contain a
low member. Both contain $H$. Every point of $L$ has slack at
least one by cross coverage, the two hits in $E$ and the hit in
$K$ at $H$ against the threshold drop $r+3$.

If $L\in D$, then $L$ itself proves the first assertion. Suppose
$L\notin D$. Both sides cannot have low members in $D$, since
their union would give $L\in D$. Nor can both lack them. As in
[the earlier low member argument](LowMarker.md#which-side-can-contain-a-low-member-of-d),
all low members of both sides would then belong to $C$ and be in
the respective overlaps. Temporarily orient $X$ as the longer side.
The entire trim would be high, giving $l_Y-b\ge a+3$, while
$\gamma\ge r-a+3$. The surviving original differences are high
downsets in the projected single-marker layers, with sizes

```math
t-u_X-r\ge l_Y+1-a\ge2,\qquad t-u_Y-r\ge\gamma-2\ge2.
```

Delete two successive minima from each difference. This preserves
closure, costs four hits on $W$ and lowers the threshold and each
marker count by two. Each point of $L$ occurs throughout one
original side, so it also loses at least two hits. Exterior points
have enough slack by the [deletion lemma](BlockDeletion.md#deletion-lemma).
The unlabelled $H$ survives, contradicting minimality.

Henceforth let $Y$ contain a low member of $D$. All low members of
$X$ belong to $C$ and to the $X$ overlap. A low member of $X$ joined
to a low member of $Y\cap D$ puts $L$ in $X$. As $L\in C$ it is
in the overlap too.

Suppose no low member of $D$ meets $M$. The low member of $Y\cap D$
is then contained in $J$. Adjoining the $D,C$ copies of $J$ puts
$J$ in the $Y$ overlap. Every member of $X$ contains $M$ by cross
coverage. At least

```math
|X|-(\gamma-3)-1\ge u_Y\ge2
```

members of $X$ lie in $D\setminus K$, since only $H$ can lie in
$K$ and the $Y$ overlap includes $J,H$. Take the first two members
of $D\setminus K$ meeting $M$ in inclusion order. Both are high
by assumption and contain $H\setminus R$.

Delete all their projected copies and balance as in the deletion
lemma. Every subremainder in $P$ of a chosen member is in
$D\setminus K$, since a contained $C$ remainder would put that
member in $C$. The surviving subremainders miss $M$, so the
deleted members cannot be regenerated. The threshold drops by at
most four. Each point of $H\setminus R$ loses at least four hits,
and the lemma gives the additional two hits needed on $W$ relative
to the actual drop. Every point of $R\cap L$ already had slack at
least four. Indeed it occurs throughout one list and at least
twice on the other, using $L,H$ on side $X$ and $J,H$ on side $Y$.
Add three losses in $K$ and two in $E$. This gives a smaller
counterexample retaining $H$, which proves the first assertion.

## When both overlaps have a low member

Continue with $L\notin D$. Let $D_0$ be the union of the low
members of $D$. We have proved $H\setminus R\subseteq D_0$. If
both overlaps have a low member, adjoining $D_0$ to one in each
overlap puts a low hit of every point of $M$ in each overlap.
All points of $L$ now have slack at least two. For points outside
$M$ this follows from the two collisions $J,H$ alone and the
usual loss-list bound.

Suppose all members of $X$ contain $M$. We verify that the
[argument for the other location of the low remainder](LowMarker.md#forcing-the-whole-opposite-side-into-its-partner)
applies in this orientation.

1. Any point of $L$ omitted by a member of $X$ is in $J$ and
   hits at least two collisions. It occurs throughout $Y$ and at
   $L,H$ in the $X$ overlap. Hence it has slack at least three.
   The proof forcing $X\subseteq U_X$ and $l_X=r$ uses just this
   bound and slack two elsewhere on $L$. If a trim on $X$ is
   changed there, both bounds persist since they use overlap hits.
2. Any point common to $X$ in $L$ has slack at least two plus its hits
   in the trim on $Y$. For a point of $M$, use the low overlap
   hit on $Y$ just obtained, as well as $H$. Outside $M$ use
   $J,H$ in $K$. Thus the [restoration argument](LowMarker.md#what-two-restorations-force)
   still forces any violating point to be omitted by a member of
   $X$ and have slack exactly three. It lies in $J$, so equality
   again gives original frequency $k$ and only $L,H$ as its hits
   in $X$.
3. The [final comparison](LowMarker.md#the-final-frequency-comparison)
   chooses a point $p$ omitted by a high member of $X$. In particular
   $p\in J$, so only $R$ can be a collision missing $p$. This is
   the required collision bound in the forward count. The other
   counts, including the four reverse hits per proper high hit of
   $p$, apply unchanged. Both alternatives contradict rarity.

It follows that some member of $X$ misses a point of $M$. That
point is common to $Y$, so every member of $Y\cap D$ contains
$H\setminus R$ as claimed. $\square$

## A size bound when both overlaps have low members

**Corollary.** At excess two, if both overlaps have low members,
then $|R\cap L|\ge5$.

Indeed [the shared remainder exclusion](NestedEnd.md) gives
$L\notin D$. In the orientation above, $L$ belongs to the $X$
overlap, so it cannot belong to $Y$ since its $C$ copy would put
it in the other overlap too.

All $A=l_X-a$ low members of $X$ lie in $C\setminus D$. If $X$
is trimmed, its trim is entirely high, so $s(I)=r-l_X$. Otherwise
$l_X=r$. In either case the excess formula gives $A\ge b+3$.
Since $X\cap Y\subseteq\lbrace L,H\rbrace$, none of these $A$
members lies in $Y$. Thus

```math
|Y\cap D|\ge |Y|-(\gamma-3-A)\ge u_X+A+1
\ge a+2b+7\ge10.
```

Every member counted here contains $H\setminus R$. Within each
of the high and low parts it is therefore determined by its trace
on $R\cap L$, since its membership on $W$ is fixed. At most two
points would allow at most eight members in total.

Suppose $|R\cap L|=3$. The union $D_0$ of the low members of $D$
contains $H\setminus R$ and is a proper subset of $L$. Thus the
low members of $Y\cap D$ all omit a common point of $R\cap L$,
leaving at most four low traces. At least six high traces remain.
Only four subsets of a three-point set contain any specified point,
so each point of $R\cap L$ is omitted by some high member of $Y$.
Cross coverage forces every member of $X$ to contain $R\cap L$.

Every member of $X\cap D$ is high, hence contains all of $R$.
Joining it to the $C$ copy of $R$ puts it in $C$. Since
$X\subseteq D\cup C$, this gives $X\subseteq C$. But
$|X|\ge\gamma+u_Y-2\ge\gamma$ since the $Y$ overlap contains
both $H$ and a low member. Therefore $X=C$. In particular all
three collisions lie in the $X$ overlap, so $a\ge3$.

Now $Y\cap C=Y\cap X=\lbrace H\rbrace$ since $L\notin Y$.
Thus $Y\subseteq D$. Its loss list has at least
$r-b-s(I)=a+\delta+3\ge6$ distinct low members, contradicting
the bound of four.

### Four points

Suppose $|R\cap L|=4$. Let $c$ count the points of $R\cap L$
common to all of $Y$. High traces in $Y\cap D$ contain these
points. Low traces also omit a fixed point outside $D_0$, distinct
from the common points since $Y\cap D$ has a low member. Thus
$10\le |Y\cap D|\le 2^{4-c}+2^{3-c}$, so $c\le1$.

If $c=0$, cross coverage again puts $R\cap L$ in every member
of $X$. As above $X=C$, so $|X|\ge\gamma+u_Y-2$ forces $u_Y=2$.
Hence $b=1$ since the overlap contains a low member and $H$.

If $c=1$, write $p$ for the common point. Every member of $X$
contains the other three points. At least $u_Y+1\ge3$ members
of $X$ belong to $D$, since at most $\gamma-3$ lie outside $D$.
These are high. Adjoining $R$ maps them into $K\cap X$ by the
$D,C$ copies of $R$, and adds at most $p$. Each image thus has
at most two preimages. Since every member of $K\cap X$ is in
the overlap, $a\ge2$. Now $12\ge |Y\cap D|\ge a+2b+7$ forces
$b=1$ here too.

Join a low member of the $Y$ overlap to $D_0$. The result is a
low member of that overlap distinct from $L$, so it misses some
$v\in L\setminus D_0\subseteq R\cap L$. Every high member of $D$
contains $v$, since adjoining it to this result gives a high member
of the overlap, necessarily $H$.

For $c=1$ the high traces in $Y\cap D$ now contain both $p$ and
$v$, distinct since $p\in D_0$. There are at most four such traces
and at most four low traces, contrary to the lower bound of ten.

For $c=0$ all of $C=X$ contains $v$. Take $w\in W$ of original
frequency $k-\delta$. Since every remainder lies in $D\cup C$,
every hit of $w$ is a hit of $v$. The $A$ low members of $X$
give additional hits. But $A\ge b+\delta+3$ by the same excess
formula used above, so the frequency of $v$ exceeds $k$.
This contradicts rarity and excludes four points. $\square$

## Remaining cases

If both overlaps contain $L$, the [slack restriction](NestedTwo.md)
and [extra hit](NestedThree.md) force
[at least 19 pairs of lifts](NestedPairs.md). These pairs enable
[a final deletion](NestedEnd.md) that excludes excess two. This
includes the case $L\in D$ when both overlaps contain low members.
There are two possibilities left at excess two.

* If both overlaps have low members, then $L\notin D$ and at
  least one overlap lacks $L$. The theorem above controls the
  side containing a low member of $D$.
* If one overlap is entirely high, it is the shorter one. The
  [shorter overlap argument](NestedShort.md) treats one orientation.

These are necessary conditions. Neither the nested case nor the
general conjecture is resolved here.

[Lean](../../lean/Frankl/NestedChain.lean) checks the implication
from meeting $M$ to containing $H\setminus R$, selected slack and
threshold estimates and the frequency arithmetic in the companion
notes. The deletion arguments and family constructions are written.
