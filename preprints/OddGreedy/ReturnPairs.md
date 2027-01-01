# Long returns when both positions move

Use one finite or infinite [exact run](FixedGap.md), with
$X_j=m_{8j}$ for $j\ge1$. Count positions through $N$ with two
further complete blocks after block $N$. For $1\le i\lt j\le N$
write $t_{ij}$ for the length of the longest match of the triple words at $i,j$,
stopping before using either of the last two blocks of a finite run.
Matches can extend past $N$. Write $[n]_{286}$ for the part of a
positive integer supported on $2,11,13$.

**Theorem.** For every real $q>0$,
```math
\sum_{1\le i\lt j\le N}
\left[
\left(\frac{t_{ij}\log R}{\log X_j}\right)^q+
\left(\frac{\log[X_j-X_i]_{286}}{\log X_j}\right)^q
\right]\ll_q 1+\log^* N,
\qquad R=20939776.
```
Here $\log^*$ counts iterations of the base-two logarithm to
reach at most one. The constant is independent of the start and
run length. On **each** range $n\le j\le 2^n$ the sum is
$O_q(1)$, still including every $i\lt j$.

The [fixed-anchor bound](MovingGap.md) controls an entire row
uniformly for certain powers. This estimate allows both positions
to vary at the cost of an iterated logarithm. Its proof uses only
growth, local branch tables and a first mismatch.

## Two overlapping returns

In any word indexed by positive integers let $T$ be the finite
maximal common prefix length at $i,j$,
and $T'$ the corresponding length at $i',j'$, with $i\lt j\le j'$
and $i'\lt j'$. Finite words stop at the same right boundary.
Then
```math
T'>T\quad\Longrightarrow\quad j'>T.
```

Suppose $j'\le T$ and set $e=j+T$, $s=j-i$, $s'=j'-i'$.
Since $j'+T'>e$, the symbol at $e$ exists even in a finite word.
It differs from the symbol at $e-s$. The second match gives
equal symbols at $e,e-s'$ and also at $e-s,e-s-s'$ because
both $e$ and $e-s=i+T$ lie in $[j',j'+T')$.
The first match equates the symbols at $e-s',e-s-s'$ because
$s'\le T$ gives $j\le e-s'\lt e$. This is a contradiction.

## Counting pairs

Put $H_j=\log X_j$. The [continuing rows](ProductRuns.md#2-computing-one-period)
give $X_j\ge205$ since $X_j\equiv205\pmod{286}$. The eight
steps each have output at least the input squared divided by 16.
Thus
```math
H_{j+1}\ge256(H_j-\log16)+\log16\ge64H_j.
```

For any one word with maximal match lengths $T_{ij}\le H_j$,
call a pair large if $T_{ij}\ge\delta H_j$, where
$0\lt\delta\le1$. Take $a=1+\lceil\log_{64}(1/\delta)\rceil$.
There are at most $a$ large pairs per $j$. Indeed if two earlier
positions $i_1\lt i_2$ both match $j$ this well, they match each
other for at least $\delta H_j$ symbols. So $H_{i_2}\ge\delta H_j$
and $i_2>j-a$. Only the earliest position can be outside that range.

If $j\ge2a$ has a large pair, its length satisfies
```math
T_{ij}\ge\delta H_j\ge\delta 64^{j-1}\log205>2^j.
```
For any large pair ending at $j'\ge j+a$, its length is at least
$\delta H_{j'}>H_j\ge T_{ij}$. The overlap argument forces
$j'>2^j$. In $n\le j\le 2^n$, count first the fewer than $2a$
positions below $2a$. After the first remaining large endpoint,
all others are within fewer than $a$ positions of it. Therefore
this range contains at most $3a^2$ large pairs.

Grouping $T_{ij}/H_j$ in $(2^{-k-1},2^{-k}]$ for $k\ge0$
bounds the sum of the powers with exponent $q$ on the range by a constant
times $\sum_{k\ge0}(1+k)^2 2^{-kq}$. Starting at $n=1$ and
replacing $n$ by $2^n$ covers all endpoints through $N$ in at
most $1+\log^* N$ ranges.

## Applying the count

For triples take the observed word with the stated padding.
If $t_{ij}\ge2$ then $R^{t_{ij}}\mid X_j-X_i$ by
[phase-zero divisibility](FixedGap.md#a-polynomial-that-is-small-at-three-primes).
Thus $t_{ij}\le H_j$, also true for lengths zero and one. Infinite
matches are impossible by the same divisibility. This proves
the first estimate.

For $p=2,11,13$ let $\lambda_p=10,2,2$ respectively. Label a block
by its entry modulo $p^{1+\lambda_p}$. These are the
[local rows](ProductRuns.md#2-computing-one-period) at that prime.
On each continuing row the block map takes the row onto the
whole starting ball (residue 1, 7 or 10 modulo the respective
prime) and loses exactly $\lambda_p$ digits on differences.

For a finite run continue the word **locally at this prime** from
block $N$ by applying the same rational block map while the
current label is a continuing row. Include the first label outside
the continuing rows, if one occurs, then stop. The labels through
$N$ are continuing by the padding. This extension makes no
assumption about further integer blocks.

The resulting maximal match length $T_{ij}$ satisfies
```math
T_{ij}=\left\lfloor\frac{v_p(X_j-X_i)-1}{\lambda_p}\right\rfloor.
```
Indeed both entries start in the same ball. As long as labels
agree the earlier one is continuing, since a noncontinuing label
could occur only last. The later one is therefore continuing too.
Each such step subtracts $\lambda_p$ from the valuation. The
first valuation in $[1,\lambda_p]$ gives distinct labels, proving
the formula including at a terminal label.

Now $v_p(X_j-X_i)\log p\le H_j$ and $\lambda_p\log p>1$,
so $T_{ij}\le H_j$. Apply the count separately to each prime.
The valuation is at most $\lambda_p(T_{ij}+1)$, and the extra
ones cost at most $\sum_{j\ge1} j/H_j^q\ll_q1$ on the entire
run. Taking the power of a sum of finitely many nonnegative
terms costs at most a constant depending on $q$ times the sum
of their powers. This proves the second estimate. $\square$

[Lean](../../lean/OddGreedy/ReturnPairs.lean) checks the first
mismatch implication, including the finite boundary, and the
comparison of two matches at a common endpoint. The estimates,
growth argument and application to the recurrence are written
proofs. The bound permits infinitely many isolated large pairs
and leaves infinite continuation open.
For triple words, [separation of long matches](ReturnSpacing.md)
also determines the shape of each group of nearby large pairs.
