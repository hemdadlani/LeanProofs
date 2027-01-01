# Counting and separating returns at a single prime

Use the [exact runs and padding](ReturnPairs.md) with $1\le i\lt j\le N$.
Put $X_j=m_{8j}$, $H_j=\log X_j$ and $D=256$. Fix one of
$p=2,11,13$ with respectively $b=16,8,4$ inverse branches
and digit loss $\lambda=10,2,2$ per block. Write

```math
v_{ij}=v_p(X_j-X_i),\qquad E_{ij}=v_{ij}\log p/H_j.
```

Call a pair large if $E_{ij}\ge\delta$, for fixed $0\lt\delta\le1$.

**Fixed-gap count.** Fix $s=j-i$ and put
$m=\max(s,\lceil\log_D(9/\delta)\rceil)$.
Across **all** runs, the number of distinct $X_j$ at large
pairs of this gap with $j>m$ is

```math
O\bigl(b^m m^2\log(m+1)\bigr).
```

Thus the same bound counts all large pairs at this gap in one
run, including the first $m$ positions. For fixed $s,\delta$ there
is a uniform but ineffective cutoff on $j$ since
$H_j\ge64^{j-1}\log205$.

**Spacing.** Put $a=1+\lceil\log_{64}(1/\delta)\rceil$.
Beyond an index depending only on $\delta$, large pairs at this
prime occur in segments of at most $a$ consecutive shifts
$(i,j),(i+1,j+1),\ldots$. There is at most one per later
position. After a segment starting at $(i,j)$, the next segment
starts at a later position greater than $2^j$.

## A periodic target

Let $P$ be the eight-step map. Put $A=X_i$, $B=X_j$,
$Y=X_{j-m}$ for $j>m$. Let $F$ be the inverse composition
along the $s$ blocks from $A$ to $B$, and $G$ the inverse
composition along the $m-s$ blocks from $Y$ to $A$ (possibly
the identity). By the [local branch calculations](ProductRuns.md#2-computing-one-period),
these act on the same complete residue ball. We have $F(B)=A$
and $G(A)=Y$. The contraction $F$ has a unique fixed point
$\alpha$ with $P^s(\alpha)=\alpha$. Neither $A$ nor $B$ can
equal $\alpha$ since $B>A$. Thus

```math
v_p(A-\alpha)=v_p(B-\alpha)+s\lambda>v_p(B-\alpha),
\qquad v_p(B-\alpha)=v_{ij}.
```

With $\beta=G(\alpha)$ this gives
$v_p(Y-\beta)=v_{ij}+m\lambda$. There are at most $b^m$
targets for fixed $p,s,m$. Each is a unit and is a root of
the nonzero polynomial $P^m-P^{m-s}$ of degree $D^m$, using
iteration for powers of maps.
The [height estimate](MovingGap.md#counting-approximations)
$h(x)\le D^{-k}h(P^k(x))+\log16384$ for $k\ge1$
gives $h(\beta)\le\log16384$ by letting $k$ tend to infinity
along the eventually periodic orbit.

## Counting all sizes of approximants

The [growth estimate](MovingGap.md#pulling-back-a-close-return)
gives $H_j\ge D^m(\log Y)/3$. Thus a large pair satisfies

```math
-\log|Y-\beta|_p\ge\delta H_j\ge3\log Y.
```

Apply [Gross's corollary](https://sites.bc.edu/rob-gross/wp-content/uploads/sites/88/2020/01/roth.pdf#page=1)
as in [the fixed-anchor count](MovingGap.md#counting-approximations)
separately to each target. Use $1/Y$ with targets $0$ at infinity
and $1/\beta$ at $p$. Their total approximation is at least
$4\log Y$. With $r$ the number of conjugates of $1/\beta$ plus
one and $n=\lfloor2304\log r\rfloor+1=O(m)$, there are
$O(m^2\log(m+1))$ distinct such $Y$ with
$\log Y\ge28(2n)!\log16384$.

Below that threshold, two such integers $Y\lt Y'$ for the same
target satisfy $Y'-Y\ge Y^3$ by divisibility at $p$.
Their logarithms grow by at least a factor of three, starting
at $\log205$ or more. Thus there are $O(m\log(m+1))$ smaller
approximants per target. Sum over the targets and use $B=P^m(Y)$
to prove the count.

## Separating the large pairs

Use the [local label word](ReturnPairs.md#applying-the-count),
including the first noncontinuing label if present. Its maximal
match length is $T_{ij}=\lfloor(v_{ij}-1)/\lambda\rfloor$.
Put $C=\lambda\log p$. For large pairs

```math
\delta H_j/C-1\le T_{ij}\le H_j/C.
```

By the count, eventually all large pairs have gap greater than
$2a$. Increase the cutoff so $\delta H_j/C>2^j+2a+2$.
Compare two large pairs $(i,j),(i',j+d)$ there with $d\ge0$,
of lengths $T,T'$. If $d\ge a$, then
$T'\ge\delta 64^a H_j/C-1>T$, so the
[first mismatch](ReturnPairs.md#two-overlapping-returns) gives
$j+d>T>2^j$.

For $d\lt a$, the copies at $i+d,i'$ match for at least
$\min(T-d,T')\ge\delta H_j/(2C)$ symbols.
If distinct, their later position $k$ is at most $j-a$,
so the length is at most $H_k/C\le\delta H_j/(64C)$,
impossible. Thus $i'=i+d$. The first $d$ labels agree,
so each shift up to $d$ subtracts exactly $\lambda$ from
the valuation while increasing the denominator $H_j$.
All intermediate pairs are therefore large. Grouping the
first large pair with all those in the next $a-1$ positions
and repeating proves the spacing assertion. $\square$

For fixed $s$, grouping $E_{i,i+s}$ in dyadic intervals gives
$\sum_i E_{i,i+s}^q\ll_{s,q}1$ for $q>\log_D b$, since the
count at $\delta=2^{-l}$ is $O_s(2^{l\log_D b}(1+l)^3)$.
The exponents $\log_D b$ are $1/2,3/8,1/4$ respectively.

[Lean](../../lean/OddGreedy/ReturnPairs.lean) checks the implication
from the valuation triangle inequalities and the integer gap given
the divisibility. The branch, approximation and counting arguments
are written. They do not force the three primes to have the same
segments or rule out infinite continuation.
See [simultaneous returns](JointReturns.md) for a sharp estimate
of the least start under several fixed divisibility constraints.
