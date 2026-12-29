# Matching repeated traces and testing arbitrary upper sets

[Weighted question](TraceRestriction.md#a-sufficient-inequality-for-all-overlaps) · [Lean checks](../../lean/Frankl/WeightFibres.lean) · [Finite experiment](../../experiments/Frankl/weightFibres.cjs)

In the [incomparable excess-two case](Blockers.md#statement) we give a sufficient condition for the proposed weighted inequality. At **every** overlap size, failure by a margin of $D$ requires a matching of at least $D$ repeated traces to larger high-only traces, allowing two uses of each target. An additional term measures how accurately points can represent arbitrary upper sets of the low-only traces. This term grows with their width in the range described below.

## Statement

Use [the trace notation](TraceRestriction.md#a-uniform-inequality). The union-closed families $\mathcal A,\mathcal T$ on $L$ contain $L$ and have sizes $3\le A\le a$. A union across the families belongs to $\mathcal T$. Partition $\mathcal B=\mathcal A\cup\mathcal T$ into
```math
\mathcal C=\mathcal A\cap\mathcal T,\qquad
\mathcal Z=\mathcal A\setminus\mathcal T,\qquad
\mathcal V=\mathcal T\setminus\mathcal A.
```
These are respectively the repeated, low-only and high-only traces. Write $m=|\mathcal C|$, $z=|\mathcal Z|$. A point is varying if at least one member of $\mathcal B$ omits it. Write $`i_p,f_p`$ for its frequencies in $\mathcal T,\mathcal A$ and put
```math
S_p=4i_p+3f_p-2a-A.
```
The family constructions below use the minimality of $F$. It suffices that every union-closed family with a nonempty member and fewer than $4(a+A)$ members has a point in at least half its members. Indeed $|F|=2(|P|+t+2)+1$ by the [layer identities](BlockDeletion.md#inputs-from-the-first-descent), and both $|P|$ and $t$ are at least $|X|=a+A$.

Define $M$ as the largest number of distinct members of $\mathcal C$ that can each be assigned a strict superset in $\mathcal V$, using any one superset at most twice. For $\mathcal P$ an upper set in $\mathcal Z$ under inclusion, let $\alpha(\mathcal P)$ be the least number of disagreements between membership in $\mathcal P$ and containing a single varying point, counted over $\mathcal Z$. Put $\alpha=\max_{\mathcal P}\alpha(\mathcal P)$. The empty upper set and all of $\mathcal Z$ are allowed.

**Theorem.** We have
```math
\max_{p\text{ varying}} S_p \ge \alpha-M.
```
In particular the weighted inequality holds if $M\le\alpha$. This covers the case where $\mathcal C$ is upward closed in $\mathcal T$, when $M=0$. In the original counterexample setting the [uniform upper bound](TraceRestriction.md#a-uniform-inequality) is $S_p\le-D$ for $D=2\gamma+42$. Thus
```math
D+\alpha\le M\le\min(m-1,\,2(a-m)).
```
The right side uses $L\in\mathcal C$, which cannot be assigned a strict superset.

## The tagged families

Choose any upper set $\mathcal K$ in $\mathcal T$ and any upper set $\mathcal P$ in $\mathcal Z$. Use the partition
```math
\mathcal R=\mathcal C\setminus\mathcal K,\quad
\mathcal J=\mathcal C\cap\mathcal K,\quad
\mathcal E=\mathcal V\cap\mathcal K,\quad
\mathcal Q=\mathcal Z\setminus\mathcal P.
```
Use plain $R,J,E,P_1,Q$ for the respective sizes. In particular $|\mathcal K|=J+E$. The calligraphic letters here describe trace subfamilies only.

Suppose $\mathcal P\ne\mathcal Z$. Use two fresh tags with the following layers.

| Tags | Traces |
| --- | --- |
| Neither | $\mathcal B$ |
| First only | $\mathcal T\cup\mathcal P$ |
| Second only | $\mathcal K$ |
| Both | $\mathcal K$ |

The family $\mathcal T$ is upward closed in $\mathcal B$ by cross unions. Consequently $\mathcal T\cup\mathcal P$ and $\mathcal K$ are both upward closed there. This proves closure of the four layers together. A union carrying the second tag has an operand in $\mathcal K$. A union carrying only the first tag has an operand in $\mathcal T\cup\mathcal P$.

The size is $`2a+z+P_1+2|\mathcal K|<4(a+A)`$. The first tag occurs $a+P_1+|\mathcal K|$ times, strictly less than half since $P_1\lt z$. The second occurs $2|\mathcal K|$ times, also strictly less than half since $|\mathcal K|\le a$ and $`z>0`$.

Strip the common intersection. This preserves size and closure and leaves a nonempty member since at least three distinct traces occur. Minimality supplies a varying point $p$ in at least half. Write subscripts $h$ for hits of $p$ in the corresponding parts, and $i=i_p$. Counting the layers gives
```math
2\big((i+P_{1h}+Q_h)+(i+P_{1h})+2(J_h+E_h)\big)
\ge 2a+z+P_1+2(J+E).
```

If $\mathcal P=\mathcal Z$, use just untagged $\mathcal B$ and a tagged copy of $\mathcal K$. The tag is rare if $\mathcal K\ne\mathcal B$, so doubling the resulting inequality gives the same display. If $\mathcal K=\mathcal B$, then $\mathcal B=\mathcal T$ and $\mathcal Z$ is empty. Apply minimality to $\mathcal B$ alone after stripping and multiply the half-frequency inequality by four.

Substituting $`f_p=R_h+J_h+P_{1h}+Q_h`$ yields
```math
S_p+R+2E\ge
3R_h+(J-J_h)+4(E-E_h)+(P_1-P_{1h})+Q_h.
```
The last two terms count disagreements on $\mathcal Z$. In particular, choosing $\mathcal P$ to maximize $\alpha(\mathcal P)$ gives
```math
\max_{p\text{ varying}} S_p \ge \alpha-(R+2E)
```
for every $\mathcal K$.

## Minimizing the cost

Take the bipartite graph with left part $\mathcal C$ and two copies of each member of $\mathcal V$ on the right. Join a left trace to both copies of each strict superset. For any $\mathcal K$ as above, $\mathcal R$ and both copies of $\mathcal E$ cover all edges. Any left vertex outside $\mathcal R$ is in $\mathcal K$, so its right neighbors have traces in $\mathcal K$.

Conversely, given a vertex cover, take the upward closure in $\mathcal T$ of all left traces outside the cover. This choice of $\mathcal K$ has every member of $\mathcal R$ in the cover. Both copies of every member of $\mathcal E$ are neighbors of uncovered left vertices and are therefore covered. Thus the minimum of $R+2E$ equals the minimum vertex cover size. By Kőnig's bipartite matching theorem this is precisely $M$, proving the theorem. $\square$

## A lower bound from width

Let $w$ be the width of $\mathcal Z$, the maximum size of an antichain. For any integer $b$ with $0\le b\le w$,
```math
(A+1)\sum_{j=0}^{b}\binom wj<2^w\quad\Longrightarrow\quad \alpha>b.
```
Indeed every pattern on a maximum antichain extends to an upper set by taking its upward closure. At most $A+1$ patterns on this antichain come from points. The members of $\mathcal A$ missing a given point either form the empty family or are exactly the members contained in their union, which belongs to $\mathcal A$. Each pattern from a point can agree with all but at most $b$ entries of at most $\sum_{j=0}^{b}\binom wj$ patterns. The displayed condition leaves a pattern outside all these balls.

In particular if $2^w\ge(A+1)^6$, take $b=\lfloor w/4\rfloor$. The sum is at most
```math
3^{w/4}(1+1/3)^w=(4/3^{3/4})^w<2^{5w/6},
```
where the strict comparison follows from $`2^{14}<3^9`$ and $`w>0`$.

For the [tagged witness in the previous argument](TraceRestriction.md#two-excluded-values), we have $m\ge D+f+2j$, $a\ge2m-f-j$ and $j\ge1$. Thus $a\ge m+D+1$. Combining this with $m\ge D+\alpha+1$ and $r\ge a+4$ gives
```math
r\ge 4\gamma+90+\alpha,\qquad
2^w\ge(A+1)^6\ \Longrightarrow\
r\ge 4\gamma+91+\lfloor w/4\rfloor.
```
These bounds supplement the [bound of 134](TraceRestriction.md). A large matching and small disagreement term remain possible under the numerical estimates. The argument does not prove the weighted inequality in that range.

## Verification and scope

The [four-point experiment](../../experiments/Frankl/weightFibres.cjs) computes $M$ by minimizing the cover cost and $\alpha$ by testing all upper sets. Among the [same 1,841,108 ordered pairs](TraceRestriction.md#a-sufficient-inequality-for-all-overlaps), 526,935 have $M=0$ and another 299,088 have $0\lt M\le\alpha$. The smallest value of $`\max_p S_p+M-\alpha`$ is two. This tests the trace inequality in a small model where the actual overlap hypotheses are impossible.

[Lean](../../lean/Frankl/WeightFibres.lean) checks abstract four-layer closure, tag arithmetic, the pointwise score calculation and the final numerical implication. The instantiation, minimality, matching and antichain arguments are written proofs.
