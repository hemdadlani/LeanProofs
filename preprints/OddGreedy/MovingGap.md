# How many long returns can one position have?

Use the [exact recurrence, triples and padding](FixedGap.md).
Write $X_i=m_{8i}$ for the phase-zero value at block $i\ge1$.
Fix one value $A=X_i$. For every later block $j=i+s$, $s\ge1$,
write $B=X_j$ and let $t$ be the length of a match of the two
triple words. Require the usual two complete blocks after the later
word. Put $D=256$ and $R=20939776$.

**Theorem.** For $0\lt\delta\le1$ put $L=1+\log(1/\delta)$.
The number of distinct $B$ with

```math
t\log R\ge\delta\log B
```

is
```math
O\left(\delta^{-1/4} L^2\log(L+1)\right).
```

The constant is independent of $A$, the position and the run length.
This holds even over all finite exact runs with the specified $A$
since the forward values from $A$ are determined and strictly increasing.
In particular the bound counts **lags**, with overlaps allowed.
This counts exceptional lags without locating the last one.

Here is a version without matching words. For $p=2,11,13$ put
$e_p(B)=v_p(B-A)\log p/\log B$. Require two complete further blocks
after block $j$. The number of $B$ with $e_p(B)\ge\delta$ is

```math
O\left(\delta^{-\theta_p} L^2\log(L+1)\right),
\qquad (\theta_2,\theta_{11},\theta_{13})=(1/2,3/8,1/4).
```

For a triple match of length $t\ge2$,
$13^{2t}\mid B-A$ by the [phase-zero divisibility](FixedGap.md#a-polynomial-that-is-small-at-three-primes).
So use the estimate at 13 with threshold $2\delta\log13/\log R$.
For $t=1$ the growth estimate below gives only $O(1+\log(1/\delta))$
possible lags.

## Pulling back a close return

Write $P$ for the block map. By the
[continuing rows](ProductRuns.md#2-computing-one-period),
all the phase-zero values under consideration lie in the ball of
residue 1, 7 or 10 at 2, 11 or 13 respectively. In particular
$A\equiv205\pmod{286}$ and $A\ge205$. The numbers of inverse
branches on these balls and their gains in digits are
```math
(b_2,b_{11},b_{13})=(16,8,4),\qquad
(\lambda_2,\lambda_{11},\lambda_{13})=(10,2,2).
```
Each branch is defined on the entire ball with image inside it,
by the bijective lifting in [the construction](FixedGap.md#matching-construction).

Fix $p$ and take $k=\lceil\log_D(9/\delta)\rceil$.
Ignore $s\lt k$ for now. Follow backwards the last $k$ branches used
to reach $B$ and apply their composition also to $A$. This gives
$Y=X_{j-k}$ and $\beta\in\mathbb Q_p$ respectively, with
```math
P^k(\beta)=A,\qquad
v_p(Y-\beta)=v_p(B-A)+k\lambda_p.
```
There are at most $b_p^k$ possible $\beta$, each algebraic of
degree at most $D^k$. The two inputs are distinct since $B>A$.
For $e_p(B)\ge\delta$ we obtain
```math
-\log |Y-\beta|_p\ge\delta\log B\ge3\log Y.
```
Indeed each step from $m\ge205$ has output at least $m^2/16$,
so
```math
\log B\ge D^k\log(Y/16)+\log16
```
and
$\log(Y/16)\ge(\log Y)/3$. This also gives
$\log Y\ge D^{s-k}(\log A)/3$.

## Counting approximations

Use the absolute logarithmic Weil height $h$. For a single step
$g(x)=x(x+b)/a$ one has $h(g(x))\ge2h(x)-\log16384$.
At finite places $x(x+b)$ preserves the square of the maximum
of 1 and the absolute value, since $b$ is integral. At each
infinite place the lower bound loses at most a factor 1024
by splitting at $|x|=32$ and using $b\le16$. Division by $a$ costs at
most $\log16$ in height. Iterating backwards yields
```math
h(\beta)\le D^{-k}\log A+\log16384.
```

We use [Gross's quantitative Roth theorem, Corollary on page 1](https://sites.bc.edu/rob-gross/wp-content/uploads/sites/88/2020/01/roth.pdf#page=1).
For each fixed composition of branches take the rational number
$1/Y$ and use targets
$0$ at infinity and $1/\beta$ at $p$. Take the Galois-invariant
set of targets consisting of zero and all conjugates of $1/\beta$.
Its size $r$ lies between 2 and $D^k+1$, including when $\beta$ is
rational. Both $Y$ and $\beta$ are units at $p$. Thus for a return
under consideration the sum of the two local approximations is
```math
\log Y-\log |Y-\beta|_p\ge 4\log Y
\ge \tfrac52 h(1/Y).
```

Put $n=\lfloor2304\log r\rfloor+1$. With the additive error set
to zero, Gross bounds the number of such approximations by
$O(n^2\log(n+1))$ provided
```math
\log Y\ge 28(2n)!\max(1,h(\beta)).
```
Indeed inversion preserves height, and the stated count follows
from the corollary's factor $16c_1$ using $\log((2n)!)=O(n\log(n+1))$.
Since $n=O(k+1)$, the height bounds above imply the cutoff
uniformly once $s\ge k+C_0(k+1)\log(k+2)$ for a sufficiently large
absolute constant $C_0$. This discards initial lags only once,
independently of the branch.

Distinct $B$ give distinct $Y$ because $P^k(Y)=B$. Summing over
the possible roots and adding back the discarded lags costs
$O(b_p^k(k+1)^2\log(k+2))$. Since $k=O(L)$ and
$b_p^k\le b_p(9/\delta)^{\theta_p}$, this proves the stated
bounds. $\square$

## Summability

In one hypothetical infinite run let $t_s$ be the full match length
at lag $s$ from block $i$. Each is finite by phase-zero divisibility.
Put $B=X_{i+s}$ inside each sum. The estimates give, uniformly in $i$,
```math
\begin{aligned}
\sum_{s\ge1}\left(\frac{t_s\log R}{\log X_{i+s}}\right)^q
&\ll_q 1\quad(q>1/4),\\
\sum_{s\ge1}\left(\frac{\log[B-A]_{286}}{\log B}\right)^q
&\ll_q 1\quad(q>1/2),
\end{aligned}
```
where $[n]_{286}$ keeps all powers of primes dividing 286.
Indeed the normalized match length is at most 1 for $t_s\ge2$
by $R^{t_s}\mid B-A$, and bounded by $\log R/\log205$ otherwise.
The second ratio is the sum of the three $e_p$. Group ratios in
dyadic intervals and use the counting bounds, using threshold
one third as large for the individual prime tests in the second sum.
In particular both ratios tend to zero as the gap increases.
The same bounds apply to truncated sums in finite runs with the
stated padding.

This written argument uses an external approximation theorem.
It gives no contradiction to infinite continuation and has no
Lean formalization.

[Counting all pairs](ReturnPairs.md) allows both positions to
move. An elementary argument works for every positive power
at the cost of an iterated logarithm in the number of positions.
