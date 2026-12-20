# A triple with at most seven exterior points

[Six-point argument](SixExterior.md) · [Lean arithmetic](../../lean/Frankl/SevenExterior.lean) · [Catalogue](../../CONTENTS.md)

## Statement

Let $F$ be a finite union-closed family containing a three-element member $B$. Write
```math
X=\bigcup\{A\in F:A\cap B=\varnothing\}.
```
If $|X|\le7$, some point of $B\cup X$ occurs in at least half the members of $F$. There is no bound on the number of points outside $B\cup X$.

Consequently, in a counterexample to Frankl's conjecture, **every triple has a disjoint member of size at least eight**. Indeed the nonempty union $X$ of the disjoint members belongs to the family by finite union closure.

## Two known inputs

Call a point abundant when it occurs in at least half the family. We use two Frankl-complete configurations. Four distinct triples on seven points force an abundant point among those points. All five four-subsets of a five-set also force an abundant point there, since their unions supply the five-set. See [Bruhn and Schaudt, §5, p. 16](https://arxiv.org/pdf/1309.3297#page=16) for both results and [Corollary 4 on triples](https://arxiv.org/pdf/1903.02317#page=7).

If the ambient sets are infinite, retain $B\cup X$ and one distinguishing point for each pair of distinct members. Intersection with this finite ground set preserves unions, cardinality of the family and the relevant frequencies.

## Proof

The [previous argument](SixExterior.md) handles $|X|\le6$. Assume $|X|=7$ and every point of $B\cup X$ is rare. Put $N=|F|$. As in §1 of that argument, $X\in F$, no singleton or pair in $B\cup X$ belongs to $F$, and $X\cup T$ belongs to $F$ for every $T\subseteq B$. The last assertion uses the collision of two sets avoiding the other two points of $B$ under union with $B$, separately for each chosen point.

Write each member as $Y\cup R\cup T$ with the three parts outside $B\cup X$, in $X$, and in $B$ respectively. Give it weight
```math
7-2|R|-7(2|T|-3).
```
The total is at least **28** because each point contributes its positive integer deficit $N-2f(x)$, counted seven times on $B$ and once on $X$.

### Outside members

For fixed $Y,R$ the traces $T$ contain the full triple and are union-closed. Let $m,q$ be the numbers of singleton and pair traces. Then $q\ge\binom m2$. When the empty trace is absent, the sum $D$ of $2|T|-3$ over the $n$ traces satisfies
```math
7D=7(3-m+q)\ge 3(1+m+q)=3n.
```
This follows by checking $m=0,1,2,3$. A nonempty $Y$ precludes an empty trace by definition of $X$.

For fixed $Y,T$, the traces $R$ contain the seven-point top and are union-closed. Their average size is at least two. If there are $s$ singleton traces, the total excess over size two is at least $5-2-s+\binom s3\ge0$, counting the top, possible empty set, singletons and their forced triples. Summing the two estimates separately over the same members with fixed nonempty $Y$ gives average weight at most $7-4-3=0$.

### Inside members

Take $Y=\varnothing$. For each occurring $R$ sum over the $n$ traces $T$. The weight is $(7-2|R|)n-7D$. When the empty trace occurs, $n=2+m+q$ and $D=q-m$. The bounds follow by substituting $0\le m,q\le3$ and $q\ge\binom m2$.

| Size of $R$ | Bound if $R\in F$ | Bound if $R\notin F$ |
|---|---:|---:|
| 0 | 14 | 0 |
| 1, 2 | impossible | 0 |
| 3 | 12 | 0 |
| 4 | 4 | 0 |
| 5 | $-2$ | 0 |
| 6 | $-8$ | 0 |
| 7 | $-56$ | impossible |

In the last column $7D\ge3n$ suffices from size two onward. At size one only pair and full traces are possible, and at size zero only the full trace can occur without the empty trace. At the top all eight traces occur.

Let $t,u,v,w$ count the members in $X$ of sizes $3,4,5,6$ respectively. The first known configuration gives $t\le3$. The total weight is at most
```math
14+12t+4u-2v-8w-56\le -6+4u-2v-8w.
```

### Counting inclusions

Each four-member lies in three five-subsets of $X$. A missing five-set contains at most one four-member by closure. A present five-set contains at most four by the second known configuration. Similarly each five-member lies in two six-subsets, with capacities one and six. Thus
```math
3u\le21+3v,\qquad 2v\le7+5w.
```
If $w\ge1$, these give $4u-2v-8w\le35-3w\le32$. If $w=0$ then $v\le3$, and $v\le2$ again gives at most 32.

For $w=0,v=3$, take complements within $X$ of all members contained there. This collection is intersection-closed, contains no singleton, and has three pairs. They must be disjoint. Any triple in the collection meets each pair in zero or two points. It must therefore consist of one pair and the unique remaining point. Hence $u\le3$.

In every case the total weight is at most **26**, contradicting 28. $\square$

## Independent finite check

By [Morris’s theorem on eight four-sets on six points](https://arxiv.org/abs/math/0702348), each point occurs in at most seven complement triples in a counterexample. Thus $3u\le49$. Relabel the $w$ singleton complements first. For each remaining point $i$, all complement triples containing it must share another point $j$. Otherwise their intersection is the forbidden singleton. If there are no such triples, any $j\ne i$ works.

The [second check](../../experiments/Frankl/sevenExterior.cjs) enumerates all $6^{7-w}$ assignments of companions. For each assignment it keeps all triples satisfying those implications. It bounds $u$ by the number kept, by 16, and for each point by seven plus the number kept avoiding that point. The maxima of these bounds for $w=0,\ldots,7$ are $5,7,8,10,12,15,16,16$. In particular $u\le5+2w$, giving total weight at most $14+48+20-56=26$ even allowing $t=4$ and dropping the $-2v$ term. The main proof needs no enumeration.

## Verification and scope

[SevenExterior.lean](../../lean/Frankl/SevenExterior.lean) checks the trace inequalities, seven-point average calculation, outside weight bound and final integer contradiction. Run `lean lean/Frankl/SevenExterior.lean` from the repository root. The partition argument, incidence counts and use of the two published configurations remain written mathematics. The proof does not assume a bound on the full ground set. Priority for this particular consequence has not been established.
