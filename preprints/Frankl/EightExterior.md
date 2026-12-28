# A triple with eight exterior points

[Seven-point argument](SevenExterior.md) · [Finite check](../../experiments/Frankl/eightExterior.cjs) · [Catalogue](../../CONTENTS.md)

Let $F$ be a finite union-closed family with a three-element member $B$. Set
```math
D=\{A\in F:A\cap B=\varnothing\},\qquad X=\bigcup D,\qquad |X|=8.
```
Write $N=|F|$ and $`f(x)=|\{A\in F:x\in A\}|`$. A point is abundant if $2f(x)\ge N$, and rare otherwise. There is no restriction on the size of the ground set outside $B\cup X$. If some members are infinite, intersect with a finite set retaining $B\cup X$ and one distinguishing point for each pair of members. This preserves unions, family size, the disjoint members and all frequencies in question.

Write each member uniquely as $Y\cup R\cup T$ with $Y$ outside $B\cup X$, $R\subseteq X$ and $T\subseteq B$. For $Y\ne\varnothing$ call each **nonempty** collection
```math
M_{Y,T}=\{R\subseteq X:Y\cup R\cup T\in F\}
```
an outside trace family. It is union-closed, contains $X$ and is closed under taking unions with members of $D$, since $X\in D$ by finite union closure. Its mean is the average size of its sets.

**Theorem.** Some point of $B\cup X$ is abundant. Together with the [seven-point argument](SevenExterior.md), this implies that in any counterexample to Frankl's conjecture, each triple has a disjoint member of size at least nine.

Here we give a necessary inequality for all eleven points to be rare, and show that in this event some outside trace family must have mean strictly below three. The [companion argument](LowTraces.md) excludes that remaining case.

## Known configurations

The following thresholds force an abundant point **within** the indicated ground set in every union-closed family containing the configuration.

* Three distinct triples on at most five points, four on at most seven points or five on at most eight points suffice. See [Pulaj, *Characterizing 3-sets in Union-Closed Families*, Theorems 8–10 and Corollary 4](https://arxiv.org/pdf/1903.02317#page=7) and [Proposition 2](https://arxiv.org/pdf/1903.02317#page=8).
* Eight distinct four-sets on six points suffice by [Morris, *FC-families, and improved bounds for Frankl's Conjecture*, Theorem 2](https://arxiv.org/pdf/math/0702348#page=9).

Under rarity on $B\cup X$, no singleton or pair contained there belongs to $F$, and $X\cup T$ belongs to $F$ for all $T\subseteq B$. For the first assertion, adjoining a singleton or pair injects the members avoiding it into those containing all its points, contradicting rarity. For the second, fix $b\in B$ and let $`B\setminus\{b\}=\{c,d\}`$. There are $`N-f(c)-f(d)>0`$ more members avoiding both $c,d$ than containing both. Adjoining $B$ to the avoiding members must therefore identify two of them, necessarily $R$ and $`R\cup\{b\}`$ for some $R\in D$. Adjoin $X$ to the second, then take unions over the choices of $b$.

## A weight inequality

**Lemma 1.** Let $t,u,v,w,p$ count the members of $D$ of sizes $3,4,5,6,7$, respectively. Suppose all points of $B\cup X$ are rare. Let $14/3\le k\le28/3$. If every outside trace family has mean at least $4-3k/14$, then
```math
\max(16,10+k)t+ku+(k-6)v+(k-12)w+\max(-12,k-18)p
\ \ge\ 56+3k. \qquad (1)
```

**Proof.** Assign a member the weight
```math
W(Y\cup R\cup T)=8-2|R|-k(2|T|-3).
```
Its sum over $F$ is $`\sum_{x\in X}(N-2f(x))+k\sum_{b\in B}(N-2f(b))\ge 8+3k`$.

For each occurring $Y,R$ the traces $T$ are union-closed and contain $B$. Let $e$ indicate the empty trace and $m,q$ count singleton and pair traces. Their number $n$ and total $d$ of $2|T|-3$ satisfy
```math
n=1+e+m+q,\qquad d=3-3e-m+q,\qquad q\ge\binom m2.
```
If $e=0$, then $7d-3n=18-10m+4q\ge0$ by checking $m=0,1,2,3$.

Fix a nonempty $Y$. An empty trace $T$ would contradict the definition of $X$. Thus summing over $R$ gives average $2|T|-3$ at least $3/7$. Grouping the same members by $T$ gives average $|R|$ at least $4-3k/14$ by hypothesis. Their average weight is at most $8-2(4-3k/14)-3k/7=0$.

Now take $Y=\varnothing$. For each occurring $R$ of size $r$ the weight sums to $(8-2r)n-kd$. If $R\notin D$, then $e=0$ and the sum is nonpositive.

* For $r\ge3$ use $kd\ge 2n$.
* For $r=2$ two singleton traces would give two triples through $R$ which together with $B$ are three distinct triples on five points. Hence $m\le1$ and $d\ge n$.
* For $r=1$ only pair traces and the full triple can occur, so $d/n=(3+q)/(1+q)\ge3/2$. For $r=0$ only the full triple occurs.

If $R\in D$, then $e=1$, $n=2+m+q$ and $d=q-m$. When $`d<0`$ the only options for $(m,q)$ are $(1,0)$ and $(2,1)$, so $d=-1$ and $n=3$ or $5$. Otherwise use $2\le n\le8$. At $r=0$ only the empty and full traces occur, and at $r=8$ all eight occur. This gives the following upper bounds.

| $r$ | 0 | 1 or 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | $16$ | impossible | $\max(16,10+k)$ | $k$ | $k-6$ | $k-12$ | $\max(-12,k-18)$ | $-64$ |

Allow the $16$ even if the empty set is absent. The upper bound on total weight is the left side of (1) plus $16-64$. Comparing with $8+3k$ proves the lemma. $\square$

The right endpoint $k=28/3$ always applies. For any union-closed family of subsets containing the eight-point top and $s$ singletons, the total excess over size two is at least $6-2-s+\binom{s}{3}\ge0$. Here we count the top, a possible empty set, the singletons and all triples they force. In general a common lower bound $3-\delta$ on the means, $0\le\delta\le1$, allows $k=(14/3)(1+\delta)$.

## The case of means at least three

**Proposition 2.** If every outside trace family has mean at least three, some point of $B\cup X$ is abundant.

**Proof by finite enumeration.** Under rarity take $k=14/3$ in (1) and multiply by three to obtain
```math
48t+14u-4v-22w-36p\ge210. \qquad (2)
```
The known configurations give $t\le4$ and at most seven four-sets in each six-subset of $X$. In addition no three triples cover at most five points and no four triples cover at most seven points.

For each seven-subset $S\subseteq X$ let $`u_S,w_S`$ count the four- and six-members of $D$ inside $S$. If $S\notin D$, then the union of its contained members has size at most six, so $u_S\le7$. For $S\in D$, count incidences of its four-members with the seven six-subsets of $S$. A missing six-set contains at most five four-members, since their union must lie in a five-set. Each present six-set contains at most seven. Thus $`3u_S\le35+2w_S`$, implying $`u_S\le11+w_S`$ by integrality. Summing and counting each six-set at most twice gives
```math
4u\le 7(8-p)+11p+2w=56+4p+2w.
```
Inserting this into (2) gives a second necessary inequality
```math
196-22p-15w-4v\ge210-48t. \qquad (3)
```

We may replace $D$ by the union closure of its triples, four-sets and $X$. This preserves $t,u$, respects all the configuration restrictions and can only reduce $C=4v+22w+36p$. Hence it suffices to exclude (2) for these generated families. The [checker](../../experiments/Frankl/eightExterior.cjs) performs the following exhaustive search.

1. Grow all allowed triple families up to relabelling by adjoining one triple in all possible ways to each previous representative, filtering the forbidden covers. Deleting any triple from an allowed family leaves an allowed family, so induction ensures coverage. For each ordering of the triples, label each of the eight points by its incidence column, a binary number from 0 to 15. Sort these numbers and read them as eight base-16 digits. The minimum over orderings is a complete key for fixed $t$, since equality of sorted columns gives a point permutation matching those orderings.
2. Start each search with the closure of the representative and $X$. To adjoin $a$ to a union-closed family $G$ it suffices to add $a$ and all $a\cup g$ for $g\in G$, since every new union has that form. Adjoining a four-set creates no further four-set. Maintain the already used four-sets $U$ and a pool $H$ of candidates still available.
3. Reject a node if some six-subset contains eight or more used four-sets. Otherwise test the present family against (2). Reject its extensions if (3) fails, since $v,w,p$ are nondecreasing. Discard each candidate whose addition already violates (3). If $`14(|U|+|H|)<210-48t+C`$ then (2) is also impossible, since $C$ is nondecreasing. Take the last remaining candidate in turn and recurse with it and the candidates preceding it, rechecking this last bound as the pool shrinks. This covers every possible nonempty choice by its last selected candidate.

The exhaustive check finds no family satisfying (2), proving the proposition. $\square$

## Reproduction and scope

The [Lean arithmetic checks](../../lean/Frankl/EightExterior.lean) verify the trace bounds, the outside weight estimate, the pruning inequality and the final contradiction given the search bounds in both parts. The combinatorial reductions and finite searches remain separate. Run these checks from the repository root.

~~~sh
node experiments/Frankl/eightExterior.cjs
node experiments/Frankl/lowTraces.cjs
lean lean/Frankl/EightExterior.lean
~~~

The first script checks all 90 union-closed trace families on $B$ containing the top. For the bounds affine in $k$ on each side of $6$, it checks $3k=14,18,28$ by integer arithmetic. The search then visits the following nodes, including roots and rejected nodes.

| $t$ | Triple types | Nodes |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 1 | 854 |
| 2 | 3 | 18023 |
| 3 | 7 | 175101 |
| 4 | 11 | 7588 |

This is a computer-assisted exclusion with written reductions. The script assumes the cited configuration bounds and does not verify their proofs. The theorem uses both Proposition 2 and the separate [low-mean exclusion](LowTraces.md). No claim of priority is made.
