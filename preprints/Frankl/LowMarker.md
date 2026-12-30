# Excess two forces a chain of three high collisions

[Projection and trim](BlockDeletion.md#inputs-from-the-first-descent) · [Earlier shared remainder argument](ThreeHighLifts.md)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture, fix a marker of a three-element member with exactly
three collisions. If some permitted trim has excess two, the
collisions are all high and form a chain under inclusion. This holds
at every overlap size, with no assumption about which overlaps
contain the smaller double-marker remainder $L$.

The [earlier exclusion](LiftContradiction.md) forces all three
collisions to be high. Suppose the two proper ones are incomparable.
The [unlabelled case](LowUnlabelled.md) excludes $L\in D$, using
the shared remainder theorem when both overlaps contain $L$. Here
we treat the remaining possibility $L\notin D$.

## Which side can contain a low member of D?

Use the [eight layers](NoExcessOne.md#setup), calling the two sides
$X,Y$ with partners $U_X,U_Y$ of sizes $u_X,u_Y$. The collision
family $K=D\cap C$ has top $H=\bigcup D$. Write $E=\lbrace L,H\rbrace$
and $W=H\setminus L$. In $D,X,Y$ a high member contains $W$ and a
low member is contained in $L$. Every layer is contained in
$P=D\cup C$, so $L\in C$.

Write $A,B$ for the counts of low members of $X,Y$, and $a,b$ for
the high counts in the overlaps $X\cap U_X,Y\cap U_Y$ of sizes
$l_X,l_Y$. Put $l=\min(l_X,l_Y)$ and $r=\max(l_X,l_Y)$. The
[block inequalities](BlockDeletion.md#how-many-high-remainders-are-available)
give, with $n$ the high count in $D\setminus K$,

```math
a+b+s(I)+\delta=r-3,\qquad
3n\ge |D|+l-4-a-b\ge r+l-1.
```

Here $s(I)$ counts high members of the trim, $\delta$ is the smallest
original deficit on $W$, and $|D|\ge t\ge2r$. Since $H$ is in both
overlaps, $r\ge5$, $l\ge1$ and $n\ge2$. Each loss list consists of
the overlap and any trim on that side. Both have length $r$ and
contain a low member. In particular both sides have low members.

Write $\gamma=|C|$. The layer identities give

```math
|X|+u_X=|Y|+u_Y=t,\qquad \gamma+u_X+u_Y\le t+2.
```

In the projected family $G$, let $e_X=t-u_X-r$ count the surviving
members of $X\setminus U_X$, and define $e_Y$ similarly. These
surviving differences are downsets in their respective single-marker
layers. Indeed any member of $X$ above a member of $U_X$ lies in
$U_X$ by union, and likewise on the other side.

Every point of $L$ has slack at least two in $G$. The proper collisions
have union $H$, giving at least two hits in $K$. Add both hits in $E$
and at least $r+1$ hits on the loss lists by cross coverage and the
two copies of $H$. The threshold drops by $r+3$. Exterior points
outside the triple have slack at least $|D|+l$ by the
[deletion lemma](BlockDeletion.md#deletion-lemma).

**Exactly one side contains a low member of $D$.** If both did, a
cross pair of these members would have union $L$ in $D$. Suppose
neither does. Then all low members of both sides are in $C$, hence
in their respective overlaps by union with their $C$ copies. Orient
the sides temporarily so that $l_X=r$. The trim on $Y$ consists
entirely of high members, so $B=l_Y-b\ge a+3$. Also $A=r-a$ and
$\gamma\ge A+3$ since the collisions are high. Hence

```math
e_X\ge\gamma+l_Y-2-r\ge l_Y+1-a\ge2,\qquad
e_Y\ge\gamma-2\ge2.
```

Delete the first two members of each surviving difference in
inclusion order, as single-marker copies only. These deletions
preserve closure because each removes a minimum in its layer.
The threshold and both marker frequencies drop by two. Each point
of $W$ loses four hits, and all other points have sufficient slack.
This contradicts minimality since the unlabelled $H$ survives.

## Forcing the whole opposite side into its partner

From now on let $Y$ contain a low member of $D$. All low members of
$X$ are in $C$ and hence in the overlap. The surviving difference on
$X$ is entirely high. Let $D_0$ be the union of the low members of
$D$. This belongs to $D$ and is a proper subset of $L$. Fix
$v\in L\setminus D_0$. Every member of $X$ contains $v$ by cross
coverage with a low member of $Y$ in $D$.

Every point $x\in L$ omitted by a member of $X$ has slack at least
**three**. Indeed all of $Y$ contains $x$, so $x\in D_0$. Adjoining
$D_0$ to any low member of the $X$ overlap gives a low member of
that overlap containing $x$. This gives one more loss besides $H$
on the $X$ list.

**Claim.** $X\subseteq U_X$ and $l_X=r$.

Suppose $e_X\ge1$. Consider

```math
\mathcal V=\lbrace Q\in D\setminus K:v\in Q,\ Q\notin U_X\rbrace.
```

Every member is high, and $X\setminus U_X\subseteq\mathcal V$.
Every subremainder in $P$ of a member of $\mathcal V$ belongs to
$D\setminus K$, since a contained $C$ remainder would put the member
in $C$. If the subremainder contains $v$, it too lies in $\mathcal V$
by upward closure of $U_X$ under adjoining members of $D$.

Thus we may delete all copies in $G$ of one or two initial members
of $\mathcal V$ in inclusion order. No union can recreate them since
their surviving subremainders miss $v$. For two such deletions,
balance the single-marker losses as in the deletion lemma, preferring
the surviving original differences when possible. The threshold
drops by $m\le4$, both markers lose $m$ hits and $W$ loses at least
$m+2$. Only points of $L$ need further checking.

Fix a minimal $S\in\mathcal V$. If $l_X\lt r$, choose the trim on
$X$ to include $S$ when $S\in X$. This is possible by minimality in
$X\setminus U_X$, and preserves the excess since every such trim is
entirely high. The slack bounds still hold.

* $S$ has no projected $Y$ copy. Otherwise delete all its copies,
  balancing with a high member of the surviving $X$ difference if
  the projected $X$ copy is absent. Four members are deleted, both
  markers lose two hits, and $W$ loses four. Slack two suffices.
* Suppose $S$ has a projected $X$ copy. Then $S\in X$ and $l_X=r$,
  so $e_Y\ge\gamma-2\ge1$. Delete $S$ together with a minimal high
  member of $D\setminus K$ distinct from $S$. If $S$ itself is the
  only such minimum, take the second high member in inclusion order.
  Closure at $S$ follows from the $v$ argument, and at the second
  member from the usual high deletion argument. Any point of $L$
  in $S$ loses at least two hits. Any omitted point has slack three
  and occurs throughout $Y$. If $m=4$, the $Y$ side must lose two
  single-marker copies after balancing. At most one was lost before
  balancing since $S$ has no such copy. We can therefore delete a
  member of the surviving $Y$ difference, unless one was already
  deleted. This supplies the required hit. Again minimality fails.

Consequently $S$ has no single-marker copy. Since $e_X\ge1$ there is
a second member of $\mathcal V$. Take it next in inclusion order and
delete the two together. Now $m\le3$. If $m=3$, the second member
has a projected single-marker copy. Its $X$ copy, if present, belongs
to $X\setminus U_X$. If absent, choose a member of the surviving
$X$ difference in balancing. Either way an original $X$ member was
deleted. Every point it misses in $L$ has slack three, and every
point it hits has slack at least two. This is the last contradiction
to minimality. All these deletions leave the unlabelled $H$.

Thus $e_X=0$. If $l_X\lt r$, we would have $u_Y\ge r$ and
$e_X\ge\gamma-2\ge1$. Therefore $l_X=r$, the $X$ side is untrimmed
and $X\subseteq U_X$ as claimed.

## What two restorations force

We now have $|X|=r=A+a$, $\gamma\ge A+3$ and
$\gamma+u_Y\le r+2$. Thus

```math
A\ge b+\delta+3,\qquad a\ge u_Y+1\ge2,\qquad
|I|=r-l_Y\ge A+1.
```

Also $L\in X$ by adjoining a low member of $Y\cap D$ to a low member
of $X$. Hence the $X$ loss list contains both $L,H$. Any point of
$L$ occurring throughout $X$ has slack at least two **plus** its
number of hits in the trim, since the $Y$ list contains $H$.

Let $\mathcal B$ consist of the high members of $D\setminus K$
outside $U_X$. Suppose $|\mathcal B|\ge2$. Its members have no
projected $X$ copy. They form a downset among the high members of
$D\setminus K$, so we can delete all copies of the first two in any
inclusion-respecting order there. Write $j$ for their total number
of projected $Y$ copies. Restore $j$ maximal trim members successively,
skipping the deleted remainders. As in the
[two restorations argument](LowUnlabelled.md#restoring-two-trimmed-members),
we can first remove the chosen remainders from the untrimmed projection,
then trim a downset on the remaining remainders. There are enough
surviving trim members even if both deletions met the trim.

We lose four members net and two hits of each marker. Every point
of $W$ loses at least $4+j-j=4$ hits. The unlabelled $H$ survives.
Minimality forces a violating point $x\in L$, since exterior points
gain nothing. By the slack bounds, $x$ is omitted by a member of
$X$, occurs throughout $Y$ and has slack at least three. Thus $j=2$,
neither chosen remainder contains $x$, and its slack is exactly three.
The two chosen remainders therefore lie in $U_Y\setminus Y$. Since
every minimum of $\mathcal B$ could be first, upward closure gives

```math
\mathcal B\subseteq U_Y \qquad (|\mathcal B|\ge2).
```

Fix one such pair and witness. On the loss lists $x$ has at least
$r+2$ hits. Counting also two each in $K,E$ against a drop of $r+3$,
equality forces original frequency $k$ and **only** $L,H$ as its
hits in $X$.

## The final frequency comparison

Choose a point $p$ occurring in at least half the **high** members
of $X$ but omitted by one of them. This uses minimality on the high
part of $X$ after removing its common intersection. There are at
least two members, all containing $W$, so $p\in L$. All of $Y$
contains $p$. Let $i,f$ be its high and low counts in $X$. Thus
$2i\ge a$ and $f\ge1$ by $L\in X$.

When $|\mathcal B|\ge2$, the witness $x$ above gives a useful
bound on $\gamma$. On $D$, containing $x$ implies containing $p$.
Indeed, adjoin a member of $X$ missing $p$ to a member of $D$
containing $x$. The union lies in $X$ and must be $L$ or $H$.
The same implication holds directly on $X,Y,E$. Thus a member of
$F$ hitting $x$ without $p$ has remainder in $C\setminus D$ and
outside the $A$ low members of $X$. It can use only the four
labels $C,P,U_X,U_Y$. The reverse count is no greater because $x$
has original frequency $k$. Every high hit of $p$ in $X$ except $H$
gives four reverse hits through $X,U_X,P$ and one of $D,C$. Hence

```math
4(i-1)\le4(\gamma-3-A),\qquad
2\gamma\ge a+2A+4=r+A+4. \qquad (1)
```

Take $w\in W$ with original frequency $k-\delta$. Let $N$ count
hits of $w$ without $p$ in the original family, and $N'$ the reverse.
Let $q$ count contributions to $N$ from $U_X\setminus X$. Define
$\epsilon,c$ respectively as the numbers of members of $\mathcal B$
in $Y\setminus U_Y$ and missing $p$. Then

```math
\begin{aligned}
B&\ge\gamma+r-2-b+q-\epsilon,\\
3B+4f-1&\le N'\le N+\delta,\\
N&\le2\gamma-3-2A+3q+4(a-i)+u_Y-l_Y+2c.
\end{aligned}
```

For the first bound, each high member of $Y$ outside its overlap
lies in $D\setminus K$. Except for the $\epsilon$ members, each
occupies a slot in $U_X$ outside $X$ and distinct from the $q$
misses. Use $|Y|\ge\gamma+u_X-2$. For $N'$ each low member of $Y$
supplies three labels, and each low hit in $X$ supplies four since
$X\subseteq U_X$. At most two base labels are shared at $L$, where
the $E$ copy recovers one.

For $N$, at most $\gamma-3-A$ remainders in $C\setminus D$ are
available, and at most one member of $K$ misses $p$. The remaining
remainders are high in $D\setminus K$, with at most $q+a-i+c$
possibilities. Count two base labels each and a third for the
collision. Add at most $q+a-i$ copies in $U_X$, $a-i$ in $X$,
and $u_Y-l_Y$ in $U_Y$. Neither $Y$ nor $E$ contributes.

If $|\mathcal B|\le1$, use $\epsilon,c\le1$ and
$u_Y\le r+2-\gamma$. We get

```math
N'-N-\delta\ge 2\gamma+4A-3b-7+l_Y-\delta>0.
```

Otherwise $\mathcal B\subseteq U_Y$, so $\epsilon=0$ and
$c\le u_Y-l_Y$. By (1) and the same upper bound on $u_Y$,

```math
\begin{aligned}
N'-N-\delta
&\ge\gamma+r+4A-3b-3(u_Y-l_Y)-\delta\\
&\ge6A+2-3b+3l_Y-\delta>0.
\end{aligned}
```

Both strict signs follow from $A\ge b+\delta+3$ and $\gamma\ge A+3$.
Both contradict $N'\le N+\delta$. This excludes the last location
of $L$ and proves the theorem. $\square$

## Verification and scope

[Lean](../../lean/Frankl/MissingLow.lean) checks selected closure and
slack implications, (1) and the numerical contradictions under the
displayed counting hypotheses. Deriving the counts, constructing
the families and invoking minimality are written arguments. The case
of three high collisions forming a chain at excess two, and higher
excesses in general, remain unresolved.
