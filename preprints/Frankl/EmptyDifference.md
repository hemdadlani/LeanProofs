# The opposite difference cannot be empty

Use the [incomparable collision notation](Incomparable.md) with $s=h=2$
for a fixed trim. Let $X$ denote the side of the
[common layer](CommonLayer.md) and $Y$ the opposite side.

**Theorem.** At every overlap size, $`e_Y=t-u_Y-r>0`$.

Suppose $e_Y=0$. Then $Y$ is its own overlap, $\gamma+u_X\le r+2$
and $l_X\lt r$. Write $A_0$ for the number of low members of $X$.
We use $a+b+\delta+2\le r$ and the earlier
[empty-difference comparison](Incomparable.md#empty-remaining-difference-on-y),
which gives
```math
A_0\ge r-a,\qquad 5+4l_X\le2(a+b).
```
In particular $2l_X\lt r$ and $b\ge l_X+2$ since $a\le l_X$.
As before, choose $w\in W$ of frequency $k-\delta$. For each point
$p$ used below, $N$ counts original members containing $w$ without
$p$, and $N'$ counts the reverse. Always $N'\le N+\delta$.

## Many low members

If $`A_0\ge2(r-l_X)`$, choose $p$ occurring in at least half the low
members of $Y$ and omitted by one, as in the earlier comparison.
Counting all $A_0$ low members of $X$ there gives
```math
N'\ge3A_0+2(r-b)-1,\qquad
N\le3(\gamma-3+u_X-l_X)+u_X-l_X+b\le4r-4-4l_X+b.
```
The last step uses $u_X\le r-1$. Subtraction yields
```math
N'-N-\delta\ge3r-2l_X-2b+a+5>0
```
since $2l_X\lt r$ and $b\lt r$, a contradiction.

## Few low members

Suppose $`A_0<2(r-l_X)`$. Every high member of $X\setminus U_X$
contains at least $r-l_X$ low members of this same difference.
Indeed, the fixed trim is low. By [equation (1)](BlockDeletion.md#inputs-from-the-first-descent),
every other permitted trim has excess two minus its number of high
members. The excess is positive and [cannot be one](UniformExcess.md)
when $s=2$. Thus every trim is low. Below or equal to any high
difference member, choose a minimal high difference member. Its
strict predecessors in the difference are all low. If there were
fewer than $r-l_X$ of them, listing these first in inclusion order
and then the chosen member would extend to an order whose trim
contains a high member, impossible.

Now [choose a point](Incomparable.md#choosing-a-point) $p$ occurring in at
least half the low members of $X$ and omitted by one. Fewer than
$r-l_X$ low members of $X$ miss $p$, so every high member of
$X\setminus U_X$ contains $p$. All of $Y$ contains $p$ by cross
coverage. Each low hit in $X$ supplies three labels, and each low
member of $Y$ supplies four since it is in the overlap. Only $L$
can be shared, duplicating at most two chosen labels. Adding its
$E$ copy gives
```math
N'\ge 3A_0/2+4(r-b)-1.
```

Every remainder counted by $N$ lies in $(C\setminus D)\cup U_X$.
Indeed every high member of $D$ other than $H$ belongs to the
common projected layer, including $J$ by union with a minimal high
member of $D\setminus K$ inside $J$. Those outside $U_X$ therefore
belong to the original difference and contain $p$.

The same union $(C\setminus D)\cup U_X$ contains all $b$ high
members of $Y$. This holds for $H$ by its partner copy, and any
other high member of $Y$ in $D$ belongs to the common projected
layer but cannot belong to $X$ since $X\cap Y\subseteq E$.
None of these $b$ remainders qualifies for $N$, nor do the
$l_X-a$ low members of the $X$ overlap. Thus the number $q$ of
qualifying remainders satisfies
```math
q\le\gamma-3+u_X-b-(l_X-a)\le r-1-l_X+a-b.
```
Count $P$, one of $D,C$ and both possible partner labels per
remainder. Only $J$ can contribute a duplicate from $D,C$, and
only the $a-1$ proper high overlap members can contribute on $X$.
Neither $Y$ nor $E$ contributes. Hence $N\le4q+a$. Using $A_0\ge r-a$
now gives
```math
2(N'-N-\delta)\ge r+8l_X-11a+2b+10\ge r-l_X+14>0.
```
This last contradiction proves the theorem. $\square$

[Lean](../../lean/Frankl/TraceCredit.lean) checks the arithmetic in
both cases. The [trace argument](TraceCredit.md) treats the remaining
nonempty difference.
