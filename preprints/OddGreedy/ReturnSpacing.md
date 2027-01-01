# Long matches occur in separated diagonal segments

Use the [exact runs, triples and finite padding](ReturnPairs.md).
Write $H_j=\log X_j$ and $T_{ij}=t_{ij}$ for the maximal match
length at $1\le i\lt j\le N$. Fix $0\lt\delta\le1$ and call a
pair large if $T_{ij}\ge\delta H_j$. Put

```math
a=1+\lceil\log_{64}(1/\delta)\rceil.
```

**Theorem.** Beyond an index depending only on $\delta$, the large
pairs in each run form separated segments. Each segment consists of
at most $a$ consecutive pairs
$(i,j),(i+1,j+1),\ldots$ with the same gap. There is at most
one large pair per later position. If the first pair of a segment
has length $T$, the next segment starts at a later position
strictly greater than $T$, hence greater than $2^j$.

Thus the several large returns allowed near one another by the
[all-pairs count](ReturnPairs.md#counting-pairs) eventually have
to be shifts of a single match. The cutoff is ineffective.

## Bounded gaps disappear uniformly

For any fixed gap $s\ge1$, no large pair $(i,i+s)$ is possible
for sufficiently large $i$, uniformly in the start. Choose a fixed
$h\ge1$ with $\delta 64^{h+s}\log R>2$, where $R=20939776$.
For $i>h$ restart the run at $u=X_{i-h}$. The positions relative
to this start are $h,h+s$ and the padding is unchanged. By the
[fixed-gap lower bound](FixedGap.md#lower-bound), for all
sufficiently large match lengths $T$ we have

```math
\log u\ge \tfrac12 T\log R.
```

But $T\ge\delta H_{i+s}\ge\delta 64^{h+s}\log u$ by
[growth](ReturnPairs.md#counting-pairs). This contradicts the
choice of $h$, and large pairs would have $T$ tending to infinity
with $i$ since $H_1\ge\log205$.

Apply this to every $s\le2a$. Choose the later-position cutoff
so all large pairs beyond it have gap greater than $2a$, and
$\delta H_j>\max(2a,2^j)$ there.

## Aligning the copies

Take two large pairs $(i,j),(i',j+d)$ beyond the cutoff with
$d\ge0$ and lengths $T,T'$. If $d\ge a$, then
$T'\ge\delta 64^d H_j>H_j\ge T$. The
[first mismatch argument](ReturnPairs.md#two-overlapping-returns)
gives $j+d>T$.

Suppose $d\lt a$. The copies at $i+d$ and $i'$ both match the
word at $j+d$ for at least

```math
\min(T-d,T')\ge\delta H_j/2
```

symbols. If they were distinct, put $k=\max(i+d,i')$.
Both gaps exceed $2a$, so $k\le j-a$. The length of their
mutual match is bounded by $H_k$ by
[phase-zero divisibility](ReturnPairs.md#applying-the-count).
But $H_k\le64^{-a}H_j\lt\delta H_j/2$, a contradiction.

Hence $i'=i+d$. The shifted length is exactly $T-d$ since the
first mismatch or the finite right boundary stays in place.
Every intermediate shift is large by monotonicity of $H_j$.
This includes uniqueness when $d=0$. Starting at the first large
pair, all large pairs in the next $a-1$ positions therefore fill
one consecutive segment. Every remaining pair has later position
greater than $T$. Repeat with the next pair to prove the theorem.
$\square$

In a hypothetical infinite run the gaps of large pairs thus tend
to infinity if there are infinitely many. Their earlier positions
must also tend to infinity by the [fixed-anchor bound](MovingGap.md)
applied to each bounded earlier position. Infinitely many separated
segments remain possible under these estimates.

[Lean](../../lean/OddGreedy/ReturnPairs.lean) checks the word
comparison after shifting. The cutoff and separation estimates
are written arguments and depend on the fixed-gap result, which
uses the $p$-adic Subspace Theorem.
For a bound on the number of exceptional values at each gap,
see [returns at a single prime](LocalSpacing.md).
