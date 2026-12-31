# Trimming the high members of the longer side

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture, suppose a marker of a triple has exactly three collisions
and a permitted trim has excess two. Then the shorter overlap is
entirely high. Indeed the longer overlap always contains a low
member by the [excess formula](BlockDeletion.md#inputs-from-the-first-descent),
since $r=a+b+s(I)+\delta+3$ exceeds either high count.

Suppose both overlaps contain low members. Use the
[layer notation](NoExcessOne.md#setup) and the orientation of
[the common partner argument](CommonPartner.md). In particular
$X\subseteq U_X$ has $A$ low and $a$ high members. There is a point
$x$ of original frequency $k$ occurring in $X$ exactly at $L,H,Z$,
where $H,Z$ are high. Put $V=H\setminus Z$. Every member of $X$
contains all or none of $V$.

## A smaller family of high members

Let $n$ count the high members of $X$ disjoint from $V$. By minimality
some varying point $s$ is present in at least half the high members
of $X$. Strip their intersection from this smaller union-closed family,
which has at least two members. The
[forced extra hit](CommonPartner.md#a-forced-extra-hit) shows that
$Z$ misses $s$, so $s\in V$. Thus $a-n\ge n$. Substituting $i=a-n$
in (2) there gives

```math
4n\ge4\gamma+2A-3b-14+3l_Y-\delta
\ge4\gamma+2A-11-\delta\ge4\gamma-3,
```

since $l_Y\ge b+1$ and $A\ge b+\delta+3\ge4+\delta$.
Hence $n\ge\gamma\ge A+3$.

Keep all $n$ high members disjoint from $V$. Among the high members
containing $V$, keep the last $n-1$ in an order extending inclusion.
The resulting family is union-closed. Two members disjoint from $V$
have union disjoint from $V$, and a union involving a retained member
containing $V$ lies in the retained upset.

Strip the intersection again. The $2n-1$ members remain distinct,
so some member is nonempty. By minimality some varying point $y$
has at least $n$ hits. Every point of $V$ has only $n-1$ hits,
so $y\in Z$. Since a high member of $X$ misses $y$, we have
$y\in L$ and every member of $Y$ contains $y$ by cross coverage.

## Comparing the two points

Fix a high member of $X$ missing $y$. Adjoining it to any member
of $D$ containing $x$ gives a high member of $X$ containing $x$,
hence $H$ or $Z$. Both contain $y$, so $x$ implies $y$ on $D$.

In the original family every hit of $x$ without $y$ therefore has
remainder in $C\setminus D$, since all layers lie in $P=D\cup C$.
All $A$ low members of $X$ lie in $C\setminus D$. Among them
only $L$ contains $x$, and it contains $y$. The only
possible labels are $C,P,U_X,U_Y$ since $L,H,Z$ all contain $y$,
as does every member of $Y$. This bounds the count by
$4(\gamma-3-A)$, including remainders outside $H$.

Conversely at least $n-2$ high members of $X$ contain $y$ without
$x$, allowing for $H,Z$. Each supplies four distinct copies in
$X,U_X,P$ and one of $D,C$. Since $x$ has frequency $k$ and $y$
has frequency at most $k$, we obtain

```math
4(n-2)\le4(\gamma-3-A),
```

contradicting $n\ge\gamma$. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks closure of the
retained family given the upper set, the transfer of a hit, the
lower bound on $n$ and the final numerical contradiction. The
choice of the upper set, minimality and the counts are written
arguments. For an entirely high shorter overlap, the
[coverage argument](ShortCoverage.md) leaves only the orientation
studied in [the shorter overlap note](NestedShort.md).
