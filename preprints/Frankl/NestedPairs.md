# Deleting the block omitted by the extra hit

[Forced high hit](NestedThree.md) · [Frequency comparison](NestedTwo.md#frequency-comparison) · [Lean arithmetic](../../lean/Frankl/NestedChain.lean)

Assume a minimum-cardinality counterexample to Frankl's conjecture,
exactly three collisions at a chosen marker of a triple, a trim
of excess two and both overlaps containing $L$. Use the orientation
and witness in [the extra-hit reduction](NestedThree.md). Thus the
$Y$ loss list hits $x\in M$ exactly at $L,H,Z$. The proper high
member $Z$ belongs to $D$, and $V=H\setminus Z$ is a nonempty
subset of $R\cap L$. Each member of $D$ contains or misses $V$
as a whole.

**Theorem.** In the family $\mathcal R$ of high members of
$D\cap U_X\cap U_Y$ there are at least **19 pairs** of distinct
members that become equal on deleting $V$. The pair $Z,H$ counts
once. The bound counts all pairs, including ones that may omit $x$.

## Counting distinct traces

Write $I_0=\bigcap X$ and $S=L\setminus I_0=\bigcap Y$.
Put $l=l_Y$ and $h=k_0+d$, the number of proper high members of
the $Y$ overlap in $D$ (here $h$ is a count, not the excess).
In particular $J,Z,H$ are distinct high members of this overlap,
so $b\ge3$, $h\le b-1$ and $l\ge b+1$. All of the high members of
$D\setminus K$ lie in $U_X$. Thus the two absentee indicators
in the [pointwise estimate](NestedTwo.md#frequency-comparison)
are zero. Also $J\in U_X$, so $e\le k_0-1$. Keeping these savings,
use the following constant in that estimate for $s\in S$.

```math
\begin{aligned}
\Delta&=2\gamma+2(r-a)+2l-4-b+h,\\
4i_s+3f_s+\Delta+4\rho+3u_s+t_s+L_0&\le2a+A. \qquad (1)
\end{aligned}
```

Here $i_s,f_s$ count high and low hits in $X$, respectively.
The counts $u_s,t_s$ are hits in $\mathcal R$ outside $X\cup Y$
and outside $Y$. In particular $t_s\ge u_s$ and $f_s\ge1$.

Let $n$ count **distinct** traces on $S$ of members of $\mathcal R$
containing $x$. The [tagged comparison](ThreeHighLifts.md#counting-the-lifts)
still gives

```math
A-L_0\ge\Delta+4\rho+3,\qquad 2n\le a-2\Delta. \qquad (2)
```

To check the multiplicity issue, repeat the comparison on the same
low traces and enlarged high traces. A new trace still has a
representative in $D,U_X$ outside $X,Y$. Among shared traces missing
the tagged witness $p$, only the trace of $R$ can require the
exception for a collision. Both $J$ and $H$ contain $S$, and
the projected $Y$ layer has no high minimum. Thus if $m$ traces
repeat and $j$ of them hit $p$, at least $m-j-L_0-1$ repeated
traces missing $p$ have no lift. The traces counted by $n$ hitting
$p$ number at most $t_p+1$, since the two representatives $H,Z$
inside $Y$ give just one trace. This proves exactly the same
upper bound for $n$ as previously used for the number of lifts.
The rest of the tagged arithmetic uses only (1).

From $u_Y=A+a-\gamma+2-\rho$ subtract at most $\gamma-3$ members
outside $D$, at most $L_0+l-b$ low members in $D$, and at most
one high member of $D$ outside $U_X$, namely $R$. By (2),

```math
\begin{aligned}
|\mathcal R|&\ge a+A-2\gamma+4-\rho-l+b-L_0,\\
|\mathcal R|-2n&\ge 3\Delta-2\gamma+7+3\rho-l+b=:G.
\end{aligned}
```

## Projecting the lift family

Delete $V$ from each member of $\mathcal R$, identifying duplicates.
Write $\lambda$ for the number of unordered pairs that coalesce.
Each fibre has one or two members since a lift contains all or none
of $V$. Hence the image is union-closed of size $|\mathcal R|-\lambda$.
It still separates $J$ and $H$ at $x$. Strip its common intersection.
This preserves its size and union closure and leaves a nonempty
member. Since the size is strictly less than $|F|$, minimality
gives a varying point in at least half the image.

Every lift containing $x$ contains $W$ and $I_0\cap Z$, so its
image is determined by its trace on $S$. Conversely $V$ is disjoint
from $S$, so distinct traces survive. Thus $x$ occurs exactly $n$
times in the image, as does each point of $M$, since a member of
$D$ meeting $M$ contains $H\setminus R$.

For a varying point $v$ outside $S\cup M$ in the stripped image,
we have $v\in I_0\cap Z$ since $W$ was common and $V$ was deleted.
Choose a lift missing $v$. Adjoining it to a member of $D$ hitting
$x$ produces a lift containing $x$, hence containing $v$. Adjoining
it to a member of $Y$ hitting $x$ produces $Z$ or $H$, also
containing $v$. Thus $x$ implies $v$ on $D,Y$, and also on $X,E$.
At most $4(\gamma-3)$ members of $F$ hit $x$ without $v$, using
the four remaining labels on $C\setminus D$. The reverse count
is at most as large since $x$ has frequency $k$. Each lift hitting
$v$ without $x$ has four copies in $D,P,U_X,U_Y$. Hence the image
has at most $n+\gamma-3$ hits of $v$.

If the abundant point is outside $S$, this gives

```math
\lambda\ge G-2\gamma+6\ge 2(r-a)+l+5-h+3\rho.
```

The second inequality follows by expanding $\Delta$ and using
$r-a\ge b+3$, $l\ge b+1$.

Otherwise let $s\in S$ be abundant. Let $\lambda_s$ count the
coalescing pairs containing $s$. In particular $\lambda_s\ge1$
since $Z,H$ both contain $S$. Restoring these duplicates gains
$\lambda_s$ hits. At most $h$ hits in $\mathcal R$ escape
$i_s+u_s$, since $H\in X$ and the remaining uncounted hits must
be proper high members in the $Y$ overlap. Therefore

```math
2(i_s+u_s)\ge|\mathcal R|-\lambda+2\lambda_s-2h.
```

Combining (1), the size bound and (2) gives

```math
\begin{aligned}
0&\ge 4(i_s+u_s)+3+\Delta+4\rho+L_0-2a-A\\
 &\ge A-L_0-4\gamma+11+2\rho-2l+2b-4h+\Delta
       -2\lambda+4\lambda_s\\
 &\ge 4(r-a)+2l+6-2h+6\rho-2\lambda+4\lambda_s.
\end{aligned}
```

Thus in both cases

```math
\lambda\ge 2(r-a)+l+5-h+3\rho\ge 2b+13\ge19,
```

using $h\le b-1$. This proves the theorem. $\square$

## Scope

[Lean](../../lean/Frankl/NestedChain.lean) checks the numerical
bound from the counting inequalities and the two abundance cases.
The choice of the two witnesses and the projection argument are
written proofs. The [final deletion](NestedEnd.md) uses the stronger
bound $\lambda\ge2b+13$ to find a lift outside $Y$ that misses $V$.
