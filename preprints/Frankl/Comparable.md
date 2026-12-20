# A small member comparable to every member disjoint from a triple

[Seven exterior points](SevenExterior.md) · [Eight exterior points](EightExterior.md) · [Arithmetic check](../../experiments/Frankl/comparable.cjs)

**Theorem.** Let $F$ be a finite union-closed family, $B\in F$ a triple,
$`D=\{A\in F:A\cap B=\varnothing\}`$ and $X=\bigcup D$. Suppose there is an
$S\in D$ with $1\le |S|\le7$ such that every member of $D$ contains $S$
or is contained in $S$. Then some point in $B\cup X$ belongs to at least
half of $F$. There is no bound on $|X|$.

In particular, in a hypothetical counterexample with nine exterior points,
for each nonempty member of $D$ of size at most seven there must be some
member of $D$ incomparable to it. This also applies to all larger exteriors.

## Decomposition

If $S=X$, apply the [seven-point theorem](SevenExterior.md). Otherwise
$S\subsetneq X$. Assume every point of $B\cup X$ is rare. As in
[the eight-point argument](EightExterior.md#known-configurations), no
singleton or pair in $B\cup X$ belongs to $F$, and $X\cup T\in F$ for
every $T\subseteq B$. The argument allows some of these traces to be absent at $S$.
Put $m=|S|$, so $3\le m\le7$. Let $t,u,v,w$ count the members of $D$
contained in $S$ of sizes three through six respectively.

Write each member uniquely as $Y\cup R\cup T$ with $R\subseteq S$,
$T\subseteq B$, and $Y$ outside $S\cup B$. Give it weight
```math
m-2|R|-k(2|T|-3),\qquad
k=\begin{cases}8& m=7,\ u=0,\\7&\text{otherwise}.\end{cases}
```
The total is at least $m+3k$ by summing the positive integer frequency
deficits $|F|-2f(x)$ on $S$ and $k$ times those on $B$.

## A lower bound for each nonempty label

Fix a nonempty $Y$ and a nonempty label $T$ that occurs with it. The
collection $M$ of corresponding $R$ is union-closed and contains $S$
by adjoining $S$. It is closed under union with every member of $D$
inside $S$. We claim
```math
\sum_{R\in M} c(|R|)\ge z,\qquad c(r)=2r-m+3k/7,
```
with the following bounds.

| Case | $z$ |
|---|---:|
| $3\le m\le6$ | 5 |
| $`m=7,\ u=0`$ | $29/7$ |
| $`m=7,\ u=1`$ | 6 |
| $`m=7,\ u\ge2`$ | 8 |

Indeed, if $s$ singleton traces occur, they force all their pairs and
triples. Counting the top separately gives the lower bound
```math
c(m)+\min(0,c(0))+s c(1)+\binom{s}{2}c(2)
+\mathbf1_{m>3}\binom{s}{3}c(3).
```
All uncounted traces of size at least two have nonnegative cost.
Checking $s=0,\ldots,m$ gives the first two rows. For $m=7,k=7$ the
expression is $6-2s+2\binom{s}{3}\ge2$. If the empty trace occurs,
all $u$ four-sets occur too, contributing another $4u$. If the empty
trace is absent but $`s>0`$, gain four from its absence and at least four
more from the union of a singleton with one four-set. This has size four
or five and is distinct from the top and the counted traces. If neither
empty nor singleton traces occur, the top alone contributes ten.

## Paying for the exceptional empty label

For fixed $Y,R$, take only the nonempty traces $T$. Whenever present
they contain the full triple among them and are union-closed. Write $n$
for their count and $d$ for the sum of $2|T|-3$. With $a$ singleton
and $b$ pair traces, $n=1+a+b$, $d=3-a+b$ and $b\ge\binom a2$.
In particular $7d\ge3n$.

If $Y\ne\varnothing$ and the empty label occurs, comparability forces
$R=S$. Its weight is $3k-m$. Every nonempty label at this $Y$ occurs
at $R=S$ by adjoining $S$. The total contribution of nonempty labels
is at most
```math
-nz-k(d-3n/7),
```
where $n,d$ refer to the row at $R=S$. Indeed the weight is
$-c(|R|)-k(2|T|-3-3/7)$. Sum the first term by label, and the second
by $R$, dropping nonpositive contributions away from $S$.

The displayed bound pays for the empty label. In detail, for each row
of the table, substituting $0\le a\le3$ and $\binom a2\le b\le3$
gives $nz+k(d-3n/7)\ge3k-m$. Without an empty label the layer is
already nonpositive. At $Y=X\setminus S$ all eight labels occur at $S$,
so $n=7,d=3$. Thus the **whole** contribution for $Y\ne\varnothing$
is at most $3k-m-7z$.

## The inner layer

Now take $Y=\varnothing$. At each occurring $R$, let $e$ indicate
whether $R\in D$. The total weight there is
```math
(m-2|R|)(n+e)-k(d-3e).
```
For $e=0$ this is nonpositive. At sizes at least two use $m-4\le3$
and $kd\ge3n$. At size one all labels have size at least two, and at
size zero only the full label can occur. For $e=1$ the empty remainder
contributes $2m$, and at $R=S$ the bound is $-q$ where
$q=\min(2m,3m-k)$. Indeed $d-3=b-a$ is at least $-1$, and a negative
value requires at least three labels including the empty one.

For proper nonempty $R\in D$ substitution of the same twelve possible
pairs $(a,b)$ gives the bounds below. In the last column $P$ is the
total over those proper nonempty remainders.

| $m$ | $k$ | $P$ at most |
|---:|---:|---:|
| 3 | 7 | 0 |
| 4 | 7 | $t\le2$ |
| 5 | 7 | $4t-2u\le8$ |
| 6 | 7 | $7t+u-5v\le28$ |
| 7 | 8 | $13t-v-7w\le39$ |
| 7 | 7 | $12t+4u-2v-8w\le68$ |

Here the triple and four-set restrictions are the
[known configurations](EightExterior.md#known-configurations). For the
last row use $4u-2v-8w\le32$ from the
[seven-point incidence argument](SevenExterior.md#counting-inclusions)
applied inside $S$. That count uses only union closure and the forbidden
configurations there. If $u=1$ the last row improves to $P\le40$.

Combining the two layers, rarity would imply
```math
m+3k\le 2m-q+P+3k-m-7z,\qquad P\ge q+7z.
```
For $m\le6$ this fails since $P\le28$ and $7z=35$.
For $m=7$ the three cases $u=0,1,\ge2$ require respectively
$P\ge42,56,70$, contradicting $39,40,68$. This proves the theorem.

## Verification and limits

Run `node experiments/Frankl/comparable.cjs` at the repository root.
The script checks the singleton estimates, all union-closed triple trace
tables with the top present and the final numerical comparisons. The
decomposition and cited configuration bounds are written inputs. The
proof does not handle a general nine-point exterior or establish priority.
