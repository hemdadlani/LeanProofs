# Excluding a single common point in the nested chain

**Theorem.** In the [nested three-collision setting](NestedChain.md)
of a minimum-cardinality counterexample to Frankl's conjecture,
suppose a permitted trim has excess two and both overlaps have low
members. Let $Y$ be the side containing a low member of $D$.
At least two points of $R\cap L$ belong to every member of $Y$.
Since at least four other points are omitted by some member of $Y$,
this gives $|R\cap L|\ge6$.

## Forcing the longer side into its partner

Use the [nested chain notation](NestedChain.md) at excess two with
both overlaps containing low members. The [trace argument](NestedChain.md#a-restriction-at-every-size)
gives at least one common point. Suppose exactly one point
$p$ of $R\cap L$ is common to $Y$. We prove that $X\subseteq U_X$
and $l_X=r$.

By the count using $R$ in the [unique high overlap argument](NestedChain.md#when-the-high-overlap-member-is-unique),
which uses only cross coverage and the location of the low members
of $X$, we have

```math
|X\setminus C|\le3,\qquad |C\setminus X|\le5-u_Y\le3.
```

The [previous bound](NestedChain.md#when-the-high-overlap-member-is-unique)
gives $b\ge2$. Since $l_X=A+a\ge7$ and $l_Y\le u_Y\le5$, only
$Y$ is trimmed and the trim $I$ has at least two members.
Its surviving difference has size
$t-u_Y-r\ge\gamma-2\ge A+1$, since $u_X\ge r$ and $C$ contains
the $A$ low members of $X$ and three collisions. All these surviving
members belong to $Y\cap D$, hence contain $H\setminus R$.

Choose $v$ missed by the union of a low $Y$ overlap member and
$D_0$ as in the nested chain argument. Every member of $X$ hits $v$.
Some high member of $D$ must miss $v$. Otherwise every original hit
of $w\in W$ of frequency $k-\delta$ without $v$ has remainder in
$C\setminus X$, with at most five labels $C,P,U_X,U_Y,Y$.
The reverse count includes four copies of each low member of $X$
and the $E$ copy of $L$, giving the contradiction

```math
15\ge5|C\setminus X|\ge4A+1-\delta\ge17+3\delta.
```

Here $A=r-a\ge b+\delta+3$ by the excess formula.
Thus there is a minimal high member $Q$ of $D\setminus K$ missing
$v$, by descending from such a member.

Suppose $X\setminus U_X$ is nonempty. Its members are all high.
In the projected family every point of $L$ has slack at least two,
every point of $R\cap L$ at least three, and $p$ at least four
by the three collisions, the two $E$ hits, all $r$ losses on $Y$
and $L,H$ on $X$.

Take a minimal member $S$ of the [family used in the partner argument](LowMarker.md#forcing-the-whole-opposite-side-into-its-partner)

```math
\mathcal V=\{B\in D\setminus K:v\in B,\ B\notin U_X\},
```

which contains $X\setminus U_X$. We can delete all projected copies
of either $S$ or $Q$ or both. Surviving proper subremainders of $S$
miss $v$, and those of $Q$ are low. Indeed a $C$ subremainder would
put the corresponding member in $C$. In particular $S\ne Q$.

Neither can have a projected $Y$ single. Otherwise delete all copies
of that remainder alone, also deleting a minimum of the surviving
$X$ difference if the remainder lacks an $X$ single. This removes
four high copies, lowering both marker counts and the threshold by
two, a contradiction. Here and below the original differences are
downsets in the projected single layers, as in the
[deletion lemma](BlockDeletion.md#deletion-lemma).

Now delete both remainders. If they have $j$ projected $X$ singles
between them, also delete the first $j$ surviving $Y$ difference
members in inclusion order. Both markers and the threshold drop by
$2+j$, and $W$ loses at least $4+j$ hits. Exterior points have the
required slack by the deletion lemma. Points of $H\setminus R$
lose the $j$ balancing hits. On $R\cap L$ only $j=2$ needs checking.
Then $S\in X$ since $S\notin U_X$, so it contains every such point
except possibly $p$, which already has slack four. The unlabelled
$H$ survives, contradicting minimality. This proves the claim.

## At most one high member outside both partners

Let $\mathcal B$ consist of the high members of $D\setminus K$
outside $U_X$. Suppose two of them also lie outside $U_Y$. This
subfamily is a downset among the high members of $D\setminus K$,
by upward closure of both partners under adjoining members of $D$.
Delete the first two in inclusion order, all copies, as in the
[deletion lemma](BlockDeletion.md#deletion-lemma). There are no
projected $X$ singles since $X\subseteq U_X$. Let $j$ count their
projected $Y$ singles. All $j$ come from $Y$ itself.

Restore $j$ successive maximal members of the surviving trim.
At most $2-j$ trimmed members were deleted, so there are enough.
As in [the restoration argument](LowMarker.md#what-two-restorations-force),
on the surviving remainders the remaining trim is a downset.
The deleted remainders cannot be regenerated since their surviving
subremainders are low. The threshold and marker counts drop by two.
Points of $W$ lose at least four hits net and exterior points gain
nothing.

If $j=0$, slack two suffices on $L$. Otherwise one deleted
remainder lies in $Y\cap D$ and thus contains $H\setminus R$.
Its two base copies offset both possible restorations there.
On $R\cap L$, any point omitted by $X$ is common to $Y$ and has
slack at least four as for $p$. Any point common to $X$ has slack
at least three plus its hits in $I$, by counting the three
collisions, both $E$ hits, the full $X$ list and $H$ on the $Y$
list separately from $I$. Thus all points stay rare, and the
unlabelled $H$ survives. This contradiction proves the assertion.

## Frequency comparison

Choose a point $s$ omitted by some high member of $X$ and present
in at least half of them. Indeed there are $a\ge2$ such members,
and stripping their common intersection gives a smaller union-closed
family with a nonempty member. Thus minimality applies. We have
$s\in L$, so all of $Y$ contains $s$. Let $i,f$ count its high
and low hits in $X$. Then $2i\ge a$ and $f\ge1$ since $L\in X$.

Write $B$ for the low count in $Y$ and $d=u_Y-l_Y$. Count hits of
$w$ without $s$ by $N$, the reverse by $N'$, and the contributions
to $N$ in $U_X\setminus X$ by $q$. As in the
[earlier comparison](LowMarker.md#the-final-frequency-comparison),

```math
\begin{aligned}
B&\ge\gamma+r-3-b+q,\\
N&\le 2\gamma-2A+3q+4(a-i)+3d+2,\\
N'&\ge 3B+4f-1.
\end{aligned}
```

* High members of $Y$ outside the overlap lie in $D\setminus K$.
  All but at most one are in $U_X$ outside $X$, distinct from
  the $q$ misses. Use $|Y|\ge\gamma+u_X-2$.
* For $N$, count two base labels per remainder for at most
  $\gamma-3-A$ members of $C\setminus D$ and three for each of
  the two proper collisions. In $D\setminus K$ at most
  $q+a-i+d+1$ remainders contribute two base labels each. Indeed
  those outside $U_X$ either occupy one of the $d$ positions in
  $U_Y\setminus Y$ or are the one possible exception. Add at most
  $q+a-i$ partner hits in $U_X$, $a-i$ in $X$ and $d$ in $U_Y$.
* For $N'$, count each low $Y$ member and low $X$ hit with its
  two base labels. The latter also has a partner copy. Allow one
  lost hit as in the earlier comparison.

Substitution using $r=A+a$ gives

```math
N'-N-\delta\ge\gamma+r+4A-3b-8-3d-\delta>0,
```

since $d\le4-b$, $A\ge b+\delta+3$, $\gamma\ge A+3$ and $r\ge7$.
This contradicts rarity of $s$ and proves the theorem. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the peak comparison,
balancing inequality and final arithmetic given the counts.
The family and minimality arguments are written proofs. The bound
leaves open two or more common points and the separate case of an
entirely high overlap.
