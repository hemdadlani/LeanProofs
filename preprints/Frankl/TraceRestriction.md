# Restricting high traces by their low frequencies

[Forced split](Blockers.md) · [Lean lemmas](../../lean/Frankl/TraceRestriction.lean) · [Finite check](../../experiments/Frankl/traceWeights.cjs)

Use the [three-collision hypotheses](Blockers.md#statement) in a
minimum-cardinality counterexample, with two high collisions and excess
two for a permitted trim. We derive a restriction valid at every
overlap size. In particular the two smallest values allowed by the
previous bound on $a$ are impossible. We obtain
```math
a\ge4\gamma+90,\qquad r\ge4\gamma+94\ge134.
```

## A uniform inequality

Use the [trace families](TraceCredit.md#a-point-in-the-trace-family).
Let $\mathcal A$ consist of the low members of $X$ and $\mathcal T$
of the high members after removing $W$. Write
```math
A=|\mathcal A|,\qquad a=|\mathcal T|,\qquad
m=|\mathcal A\cap\mathcal T|,\qquad D_\ast=2\gamma+42.
```
Both families contain $L$ and are union-closed. A cross union lies
in $\mathcal T$. For $p\in L$ let $`i_p,f_p`$ be its frequencies in
$\mathcal T,\mathcal A$, respectively. Call $p$ varying if some
member of $X$ misses it.

For **every** varying $p\in L$ we have
```math
4i_p+3f_p+D_\ast\le 2a+A. \qquad (1)
```
Indeed $p$ belongs to every member of $Y$ by cross coverage.
In the [extra copy count](Blockers.md#counting-the-extra-copies)
keep the same peak $w$ and remainders $`B',T_0,T_0',V`$. Recompute
the counts $q,c,x,y,N,N'$ at this $p$. Both $B'$ and $V$ still
contain $p$ through $Z\in Y$. The bound $2c+3x+y\ge26$ holds
unchanged. Before using any trace abundance inequality, substitution
now gives
```math
0\ge N'-N-\delta\ge4i_p+3f_p-2a-A+
2\gamma+2(r-a)+2l_Y-b+d_0+30 .
```
Use $l_Y\ge b+1$, $r-a\ge b+2$, $b\ge2$ to obtain (1).

## The restriction

Fix an integer $k\ge1$. Call a varying point of $L$ sparse for this
cutoff if $f_p\le k$. Let $c_k$ count the repeated traces
(members of $\mathcal A\cap\mathcal T$) meeting at least one sparse
point. If $m-c_k\ge2$, then
```math
D_\ast+3(k+1)\le A+2\max(0,a-2(m-c_k)+1). \qquad (2)
```

Let $U$ be the union of the repeated traces avoiding every sparse
point, and let $b_0$ count members of $\mathcal T$ contained in $U$.
Thus $`b_0\ge m-c_k\ge2`$. Among the members of $\mathcal T$ not
contained in $U$, delete the first
$h=\max(0,a-2b_0+1)$ in inclusion-respecting order. This is possible
since $h\le a-b_0$. A union outside $U$ has an operand outside $U$.
If that union had been deleted, so would that operand. Hence the
surviving family is union-closed.

At least two distinct members survive. Strip the common intersection,
preserving cardinality and closure and leaving a nonempty member.
The family is smaller than the original counterexample, so some
varying point $p\in L$ hits at least half the survivors. It lies
in $U$ since $`2b_0>a-h`$. Therefore $f_p\ge k+1$ and
$2i_p\ge a-h$. Apply (1) and use $`b_0\ge m-c_k`$ to get (2).

**Bounding the cost.** If $`c_k>0`$, take an inclusion-minimal set
of $d$ sparse points covering the $c_k$ repeated traces. Each chosen
point has a private trace hitting only it among the chosen points.
Unions of these witnesses are repeated traces realizing every nonempty
subset of the $d$ points. Thus $2^{d-1}\le k$. These $2^d-1$ traces
use $`d\,2^{d-1}`$ hits and each other covered trace uses at least one.
Consequently
```math
c_k\le 2^d-1+d(k-2^{d-1}).
```
Since $L\in\mathcal A$, a point with $f_p=1$ occurs in no other
low member. In particular $c_1\le1$.

## Two excluded values

For the particular varying point furnished by the
[tagged trace argument](TraceCredit.md#a-point-in-the-trace-family),
write $i,f$ for its frequencies and $j$ for its frequency among
the repeated traces. Then $f\ge j\ge1$ and
```math
m\ge D_\ast+f+2j,\qquad
A+3m\le2a+2f+2j. \qquad (3)
```
The first inequality follows by combining (1) with
$4i+3f\ge2a+A-m+f+2j$. The second follows from the same
lower bound and $i\le a-m+j$.

The previous bound gives $a\ge2D_\ast+4$.
At equality, (3) and $A\ge m$ force $f=j=1$ and
$A=m=D_\ast+3$. Now $c_1\le1$ and $m-c_1\ge2$.
The maximum in (2) is at most one, giving
$`D_\ast+6\le D_\ast+5`$, impossible.

Suppose $a=2D_\ast+5$. Applying minimality directly to $\mathcal T$
after stripping its common intersection gives a varying point $p$
with $2i_p\ge a+1$. Thus (1) and $f_p\ge1$ give $A\ge D_\ast+5$.
But (3) gives $`A\le D_\ast+10-f-4j\le D_\ast+5`$,
forcing $f=j=1$, $A=D_\ast+5$ and $m=D_\ast+3$.

Finally $\mathcal A\cup\mathcal T$ is union-closed of size
$2D_\ast+7$. As in the previous applications both families used for
minimality have at least two distinct members and are smaller than
$F$, since $X$ alone gives $A+a$ members. After stripping the
common intersection, some varying point $y$ therefore satisfies
$`i_y+f_y-j_y\ge D_\ast+4`$, where $j_y$ counts its repeated hits.
Since $j_y\ge1$ and $`f_y-j_y\le A-m=2`$,
```math
4i_y+3f_y\ge4(D_\ast+4)+4j_y-f_y\ge4D_\ast+17.
```
This contradicts (1), whose upper bound is $4D_\ast+15$.
Thus $a\ge2D_\ast+6$. Use $r\ge a+4$ and $\gamma\ge10$
to obtain the stated result. $\square$

## A sufficient inequality for all overlaps

It would suffice to prove that some varying $p\in L$ satisfies
$`4i_p+3f_p\ge2a+A`$ under the trace hypotheses. The positive term $D_\ast$
in (1) would then force a contradiction. This stronger inequality
is a research question. The [argument using all the lifts](LiftContradiction.md)
now excludes the original two-high, excess-two case independently of
this abstract inequality.

As a small test, [the enumeration](../../experiments/Frankl/traceWeights.cjs)
uses four points after stripping the common intersection of both
families together. It requires the full set in both families,
$3\le A\le a$, union closure of each and every cross union in
$\mathcal T$. Of the 1,841,108 ordered pairs tested, none violates
the proposed inequality. The minimum over pairs of the largest
pointwise surplus $`4i_p+3f_p-2a-A`$ is two. Four points cannot
realize the actual cardinality bounds of our case. This checks the
proposed inequality only in a smaller model.

[Lean](../../lean/Frankl/TraceRestriction.lean) proves closure for
the restriction and the numerical implications of (1)–(3), including
the two boundary exclusions. The choice of families, counts, use of
minimality and private-trace argument are written proofs.
