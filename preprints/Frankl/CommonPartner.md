# A common partner and three hits in the nested chain

Use the [nested chain setting](NestedChain.md) in a minimum-cardinality
counterexample to Frankl's conjecture with exactly three collisions
at one marker of a triple and a permitted trim of excess two.
Assume both overlaps contain low members. Orient $Y$ as the side
with a low member of $D$, and put $c=|R\cap L\cap\bigcap Y|$.

**Theorem.** The entire side $X$ belongs to its partner $U_X$ and
has overlap size $r$. At least three points of $R\cap L$ are common
to $Y$, so $|R\cap L|\ge7$. Some point of $M=H\setminus J$ of
original frequency $k$ occurs in $X$ exactly at $L,H$ and one
further high member $Z\in D$.

Keep the [layer notation](NoExcessOne.md#setup). In particular $A$
is the low count in $X$, and $a,b$ are the high overlap counts.
The [trace argument](NestedChain.md#a-restriction-at-every-size)
gives $a\ge2$ and $A\ge b+\delta+3$, where $w\in W$ has maximum
original frequency $k-\delta$ on $W$. We use the
[deletion lemma](BlockDeletion.md#deletion-lemma) throughout.

## Forcing the longer side into its partner

Suppose $X\setminus U_X$ is nonempty. Then
$e_X=t-u_X-r\ge1$, since if $l_X\lt r$ we have $u_Y\ge r$
and $e_X\ge\gamma-2$. Choose $v$ as in the nested chain argument, missed by every low
member of $D$ and present throughout $X$. Choose a minimal
$v$-containing $S$ of $D\setminus K$ outside $U_X$. Every proper
subremainder in $P$ lies in $D\setminus K$ and misses $v$ by
upward closure of $U_X$ under adjoining members of $D$. If $l_X\lt r$
and $S\in X$, choose the trim to include $S$. This is possible since $S$ is minimal in the difference when it belongs to $X$. All such trims
are high and preserve the excess.

Every point of $L$ has slack at least two, every point of
$R\cap L$ at least three, and any point of $R\cap L$ omitted
by $X$ at least four, using the whole $Y$ list and $L,H$ in
the $X$ overlap in addition to the three collisions and both
$E$ hits.

Neither $S$ nor any minimal high member of $D\setminus K$ has a projected $Y$
single. Otherwise delete all its copies and, if its projected
$X$ single is absent, a minimum of the surviving $X$ difference.
This deletes four high copies and lowers the threshold and both
marker counts by two, contradicting minimality by the deletion lemma.


Take a minimal high member $Q$ of $D\setminus K$ distinct from $S$ if possible.
Otherwise $S$ is the unique minimum, so every high member of $D$
contains $v$ (including the collisions since $v\in R$).
Every original hit of $w$ without $v$ therefore has remainder
in $C\setminus X$ and at most five labels. The reverse count
includes four copies of each low member of $X$ and the $E$
copy of $L$. Thus
$5|C\setminus X|\ge4A+1-\delta\ge17$ since $A\ge b+\delta+3$.
Hence $|X\setminus C|\ge u_Y+2$. None of these high members
belongs to $Y$, so at least two lie outside $Y\cup U_Y$.
Among high members of $D\setminus K$ the complement of this
union is a downset. The unique minimum $S$ lies below all of these members. Take its second member $Q$ in inclusion
order after $S$.

Delete all projected copies of $S,Q$. Neither can be regenerated,
since surviving proper subremainders miss $v$ for $S$ and are
low for $Q$. There are no projected $Y$ singles among them.
Let $j$ count the projected $X$ singles. If $j=2$ then $S\in X$
and $l_X=r$, so $e_Y=t-u_Y-r\ge\gamma-2\ge2$.

When $e_Y\ge j$, delete the first $j$ members of the surviving
$Y$ difference in inclusion order. Both markers and the threshold
drop by $2+j$, and $W$ loses at least $4+j$ hits. The balancing
deletions hit all of $H\setminus R$ since they belong to $Y\cap D$.
On $R\cap L$ only $j=2$ needs checking, and then any point missed
by $S\in X$ already has slack four.

Otherwise $j=1$ and $e_Y=0$. Since
$e_Y\ge\gamma-2-(r-l_X)$, the $X$ trim has length at least
$\gamma-2\ge3$. Restore one maximal surviving trimmed single.
This preserves closure by the downset property on surviving
remainders and the same nonregeneration argument. Both markers
and the threshold drop by two and $W$ loses four hits net.
Slack three suffices on $R\cap L$. In $H\setminus R$, a point
common to $Y$ has slack at least two plus its trim hits by
$L,H$ in the $X$ overlap. Every other point occurs throughout
$X$ and in all $|Y\cap D|\ge u_X+A+1$ members of $Y\cap D$,
now in the overlap since $e_Y=0$, giving slack at least three.

In both cases exterior points have enough slack by the deletion
lemma and the unlabelled $H$ survives. This contradicts minimality,
proving $X\subseteq U_X$ and hence $l_X=r$.

## How large must the other partner be?

Now $|X|=l_X=r=A+a$. Put $d=u_Y-l_Y$. The layer identities give
$r\ge\gamma+u_Y-2$, so the trim has length at least
$\gamma+d-2\ge2$. We can apply the
[argument outside both partners](OneCommon.md#at-most-one-high-member-outside-both-partners)
without any bound on the number of common points. Indeed it uses
only the trim length, $X\subseteq U_X$, the slack estimates above
and $H\setminus R$ in every member of $Y\cap D$.

Let $\mathcal B$ be the high members of $D\setminus K$ outside
$U_X$. At most one is outside $U_Y$ as well. Choose a varying
point $s$ abundant among the $a\ge2$ high members of $X$, by
minimality after stripping their intersection. Write $i$ for its
high count in $X$, so $2i\ge a$. Use the
[frequency comparison](OneCommon.md#frequency-comparison) of
$w$ with $s$ up to the last sign, where the bound on $d$ was
used. In fact retaining $4i-2a$ instead of discarding it gives

```math
0\ge N'-N-\delta\ge
\gamma+r+4A-3b-8-3d-\delta+4i-2a. \qquad (1)
```

Here $N$ counts hits of $w$ without $s$ and $N'$ the reverse.
Using $r\ge\gamma+d+l_Y-2$, $\gamma\ge A+3$,
$A\ge b+\delta+3$ and $l_Y\ge b+1$ gives

```math
2d\ge4b+15+5\delta,\qquad d\ge10.
```

By the [map adjoining the smallest collision](NestedChain.md#when-the-high-overlap-member-is-unique),
which only needs cross coverage and the location of the low members,
we get

```math
10\le d\le u_Y-2\le |X\setminus C|\le3(2^c-1).
```

Thus $c\ge3$. The [four omitted points](NestedChain.md#a-restriction-at-every-size)
give $|R\cap L|\ge7$.

## A forced extra hit

In fact $\mathcal B$ has at least two members. Otherwise the count
of remainders in $\mathcal B$ missing $s$ in the comparison above
drops from $d+1$ to at most one. This saves $2d$ base copies in
(1), making its right side positive by $r\ge\gamma+d+l_Y-2$.

Delete the first two members of $\mathcal B$ in inclusion order.
This is a downset of the high members of $D\setminus K$. Restore
as many trim members as the number of projected $Y$ singles lost,
just as in the argument outside both partners. This time the lost
singles may lie in $U_Y\setminus Y$, so we cannot assume coverage
of $H\setminus R$. The marker, exterior and $W$ estimates persist,
as does the protection of $R\cap L$. A point common to $X$ has
slack at least two plus its trim hits, using $H$ and the low
overlap member containing $D_0$ on side $Y$ for points of
$H\setminus R$. Thus minimality forces a point $x\in H\setminus R$
omitted by $X$ and common to $Y$, of slack at most three.

Write $k-e$ for its original frequency, $h$ for its hits in $X$
and $j$ for its hits in $K$. The slack is $e+h+j-1$ by the
two loss lists and the $E$ hits. Consequently $e\le1$ and
$h\le3$, since $L,H$ both hit $x$.

Using $d\le r+2-\gamma-l_Y$ in (1) gives

```math
0\ge 4\gamma+2A-3b-14+3l_Y-\delta+4i-4a. \qquad (2)
```

Some high member of $X\cap D$ misses $s$. Otherwise all $a-i$
high misses lie among the $\gamma-3-A$ remainders in
$C\setminus D$ outside the low members of $X$. Substitution into
(2) gives $0\ge6A+1-\delta$, impossible.

Suppose all high hits of $x$ in $X\cap D$ contain $s$. Adjoining a high
member of $X\cap D$ missing $s$ to any member of $D$ hitting $x$ shows
that $x$ implies $s$ on $D$. The implication also holds on $Y,E$.
Hits of $x$ without $s$ can use at most four labels $C,P,U_X,U_Y$
on each of the $\gamma-3-A$ remainders above, plus at most four
further hits. Indeed there is at most one $X$ hit of $x$ besides
$L,H$. If low it supplies at most four copies since $Y$ contains
$s$, and if high it adds only the $X$ label. The reverse count is
at most one greater. Every high hit of $s$ in $X$ except at most
two supplies four reverse hits. Hence

```math
4(i-2)\le4(\gamma-3-A)+5,\qquad i+A\le\gamma.
```

Using $2i\ge a$ and $\gamma\ge i+A$, the right side of (2)
is at least $6A-11-\delta>0$.

Thus some high hit $Z$ of $x$ in $X\cap D$ misses $s$. The three hits of $x$ in $X$
are exactly $L,H,Z$, forcing $j=1$, $e=0$ and $x\in M$.
The same argument works for every varying abundant point of the
high part of $X$, so $Z$ misses all of them.

In particular $V=H\setminus Z$ is nonempty and contained in
$R\cap L$ by the collision rule. Adjoining $Z$ to any member
of $X$ or $D$ gives $Z$ or $H$, so each contains all or none
of $V$. Every low member of $X$ contains $V$, since a contained
$C$ remainder would put $Z$ in $C$ although it is not in $K$.
Every member of $Y$ contains $V$ by cross coverage with $Z$.
$\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the numerical
implications of (1) and the reverse count. The deletions, layer
counts and minimality arguments are written proofs.
These are necessary conditions. Neither the existence of such a
configuration nor the separate entirely high overlap case is settled.
