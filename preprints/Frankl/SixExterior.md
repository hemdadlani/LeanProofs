# A triple with at most six exterior points

**Abstract.** Let $F$ be a finite union-closed family and $B\in F$ have three elements. If the union of the members disjoint from $B$ has at most six points, then one of these points or a point of $B$ occurs in at least half the family. The argument extends the [five-point result](../../lean/Frankl/FranklFiveComplete.lean) by grouping the members that use additional points in two different ways. The six-point extension is a written proof. The accompanying code checks small inequalities only.

## 1. Statement and reductions

Write
```math
X=\bigcup\{A\in F:A\cap B=\varnothing\},\qquad
f(x)=|\{A\in F:x\in A\}|,\qquad N=|F|.
```
The empty set is optional. We assume only that the family is finite and $|X|\le6$. Members meeting $B$ may contain arbitrarily many further points. We prove that some $x\in B\cup X$ satisfies $2f(x)\ge N$.

For $|X|\le5$ apply **fiveExteriorClaim** in the linked Lean file. Suppose $|X|=6$. Then $X$ is a nonempty finite union of members and belongs to $F$. Assume for contradiction that every point of $B\cup X$ is rare, meaning $`2f(x)\lt N`$.

* No singleton or pair contained in $B\cup X$ can belong to $F$. For a singleton, adjoining it embeds the avoiding members into the containing members. For a pair, adjoining it embeds the members avoiding both points into those containing both, so the two frequencies sum to at least $N$.
* For each $b\in B$, put $`\{c,d\}=B\setminus\{b\}`$. The number of members avoiding both $c,d$ exceeds the number containing both, since the difference is $`N-f(c)-f(d)>0`$. Adjoining $B$ therefore has a collision on the avoiding members. The two inputs must be $R$ and $`R\cup\{b\}`$ for some $R\subseteq X$. Taking the union of the latter with $X$ gives $`X\cup\{b\}\in F`$. Consequently all eight sets $X\cup T$ for $T\subseteq B$ occur.
* Let $t$ count the three-element members inside $X$. By **abundant_three_of_four** in [FranklFiveComplete.lean](../../lean/Frankl/FranklFiveComplete.lean), each four-subset of $X$ contains at most two such members. Counting incidences gives $3t\le2\binom64=30$.

## 2. A common weight and the triple calculation

For each $A\in F$ decompose it uniquely into three parts
```math
Y=A\setminus(B\cup X),\qquad R=A\cap X,\qquad T=A\cap B.
```
Define $d(T)=2|T|-3$ and $w(A)=6-2|R|-5d(T)$. Rarity implies
```math
\sum_{A\in F}w(A)
=\sum_{x\in X}(N-2f(x))+5\sum_{b\in B}(N-2f(b))\ge6+15=21. \qquad (1)
```

Fix $Y,R$ occurring together. The resulting traces $T$ are distinct, union-closed and include $B$ by adjoining it. Let $e$ indicate the empty trace and let $m,q$ count singleton and pair traces. Put $n=1+e+m+q$ and $D=\sum_T d(T)=3-3e-m+q$. Closure gives $q\ge\binom m2$.

If $e=1$ then $D\ge-1$, and $`D<0`$ requires $n\ge3$. If $e=0$ then $7D-3n=18-10m+4q\ge0$ by checking $m=0,1,2,3$. This last ratio applies whenever $Y\ne\varnothing$, since an empty trace there would contradict the definition of $X$.

## 3. Members with additional points

Fix nonempty $Y$ and let $N_Y$ count its members. Summing the previous estimate over $R$ gives $\sum d(T)\ge3N_Y/7$. Now fix $Y,T$ instead. The distinct traces $R$ are union-closed and include $X$ by adjoining $X$.

For any union-closed collection of subsets of a six-set containing the top, the average size is at least two. Indeed, if $s$ singleton traces occur, they force at least $\binom s3$ triple traces. In the total excess over size two, the top contributes four, the empty trace costs at most two and singletons cost $s$. Thus the excess is at least $2-s+\binom s3\ge0$ for $0\le s\le6$. In particular the top was not counted among the triples.

Summing over $T$ gives $\sum |R|\ge2N_Y$. The two estimates concern the very same members, each counted once. Hence
```math
\sum_{A:\,A\setminus(B\cup X)=Y} w(A)\le(6-4-15/7)N_Y=-N_Y/7.
```

## 4. Members entirely inside the nine points

Now fix $Y=\varnothing$. For each occurring $R$ the contribution is $(6-2|R|)n-5D$.

| Size of $R$ | Upper bound | Reason |
|---:|---:|---|
| 0 | 12 | Only $\varnothing,B$ are possible, and $B$ is present. |
| 1 | 0 | No singleton or pair member, so every $T$ has size at least two and $D\ge n$. |
| 2 | 0 | $e=0$ since $R$ is a pair. Thus $2n-5D\le-n/7$. |
| 3 | $5e$ | Only $e=1$ can give $`D<0`$. |
| 4 or 5 | 0 | When $`D<0`$, use $D=-1$ and $n\ge3$ to get at most $-6+5$. |
| 6 | $-48$ | All eight traces occur at $X$ and their $d$ values sum to zero. |

At size three the indices with $e=1$ are precisely the $t$ three-element members inside $X$. Therefore the entire sum is at most
```math
12+5t-48-\tfrac17\sum_{Y\ne\varnothing} N_Y\le14,
```
contradicting (1). This proves the assertion. In particular any counterexample containing a triple must have, for **each** triple, a disjoint member containing at least seven points. If the union of disjoint members has seven or more points, that union is itself a member by finiteness and union closure.

## 5. Checks and scope

Run the [finite checks](../../experiments/Frankl/sixExterior.cjs) from the repository root with Node.js.

~~~sh
node experiments/Frankl/sixExterior.cjs
~~~

These enumerate all union-closed trace collections containing the top on three points, test the table and check the seven singleton counts. They do not enumerate general families. The proof above uses the already formalized five-point theorem and four-point trace lemma. No claim of literature priority or general resolution is made.

For context, [Fischetti's preprint on disjoint height at most three](https://aixiv.online/abs/2612.06434) studies a different hypothesis. Even after excluding members of size one or two and the empty set, a six-point exterior permits a chain of four disjoint-from-$B$ members of sizes 3, 4, 5 and 6. Conversely a bound on chain length need not bound the number of exterior points.
