# A sharp gap between the two prime products in an odd greedy run

[Main report](report.md) · [Polynomial identities](Polynomial.md) · [Lean certificates](../../lean/OddGreedy/PrimeGap.lean) · [Exact tests](../../experiments/OddGreedy/primeGap.cjs)

## Abstract

Can the two families of primes in the polynomial factorization exclude an infinite repetition of $W$? We prove two results. Arbitrarily long genuine prefixes admit rational continuations in which **both** families keep producing pairwise coprime integers with the same prime delay bounds. On the other hand, their **relative sizes**, counting multiplicity, distinguish the two outcomes. A normalized ratio of the products away from $2,11,13$ stays above $1$ on an infinite genuine run. After failure, every sufficiently late group of eight consecutive ratios contains a value below $2^{-80}$. We give a sharp limiting constant and an explicit bound on the delay. The remaining question is whether every ordinary starting integer must produce such a small ratio.

## 1. What is being measured?

As in the [polynomial paper](Polynomial.md), start at the first 13 of $W=(8,11,16,13,16,11,8,13)$ and relabel the positions. Write
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\quad
a_{i+8}=a_i,\qquad D_0=205+286z,\quad z\in\mathbb Z_{\ge0}.
```
Continue the prescribed equations **over the rationals**, even after they cease to describe greedy choices. At position $i$ let $`a=a_i,\ b=a_{i+1}`$ and set
```math
q_i=(D_i+b)/a,\qquad D_{i+1}=D_i q_i,\qquad
L_i=\frac{D_{i+8}+D_i+b}{q_i^2}.
```
Let $`S=\{2,11,13\}`$. A unit at $p$ has valuation zero. A run is **genuine forever** if all $D_i$ are units at every $p\in S$. Indeed then every $q_i$ is an odd integer, all fractions are reduced, and $`0\lt b<2a`$ ensures the greedy choice. Conversely, on an infinite repetition no cancellation can occur and any prime in $S$ dividing a denominator would persist until it met a numerator divisible by that prime. See [the cancellation argument](PrimeTest.md#4-six-periods-and-the-first-failure) and [the checkpoint theorem](ProductRuns.md#3-an-integer-test-using-only-the-endpoint) for the equivalence with the original existence question.

For a positive rational $x$ let $`[x]_S=\prod_{p\in S}p^{v_p(x)}`$, including **negative** exponents. Define
```math
A_i=q_i/[q_i]_S,\qquad B_i=L_i/[L_i]_S.
```
These are positive integers. Indeed, the denominator primes of $`D_i,q_i`$ lie in $S$, and [the reflection identity](Polynomial.md#2-two-squares-and-a-factorization) writes $`L_i=\ell_i(D_i)`$ with $`\ell_i\in\mathbb Z[1/286][x]`$. The two products retain **every** prime outside $S$, including the finitely many exceptional primes of that paper. No factorization of a large integer is needed.

Put
```math
C_i=\prod_{j=0}^7 a_{i+j}^{\,2^{7-j}},\qquad
R_i=\frac{a_i^{256} A_i^{254}}{C_i B_i},\qquad
\kappa=\frac{2^{218}}{11^{68}13^{17}}.
```
The polynomial taking $D_i$ to $D_{i+8}$ has degree 256 and leading coefficient $1/C_i$. This explains the normalization.

**Theorem 1 (separation).** Exactly one of the following occurs.

1. The run is genuine forever. Then $`R_i>1`$ at every step.
2. There is a first index $m$ where some $D_m$ fails to be a unit at a prime of $S$. Then every interval of 128 indices starting at or after $m$ contains an $i$ with $`R_i<2^{-80}`$. Moreover
   ```math
   \limsup_{n\to\infty}\ \min_{0\le j<8} R_{n+j}\ \le\ \kappa\ <\ 2^{-80}.
   ```
   Equality with $\kappa$ occurs for $z=0$.

Thus one small ratio disproves infinite repetition for that start. Conversely, finding infinitely many windows of eight ratios all at least $2^{-80}$ for one fixed start would prove infinite repetition. Evaluating $R_i$ uses the prescribed recurrence through $D_{i+8}$. The bound of 128 counts ratio indices. The [Fourier estimate](Fourier13.md) bounds the number of starts that can avoid small ratios in a given interval.

## 2. What disjointness misses

**Theorem 2 (simultaneous avoidance).** For any integers $t,H\ge1$, infinitely many $z$ give at least $8t$ genuine transitions followed eventually by failure, with all the integers
```math
D_0,\ A_0,B_0,\ A_1,B_1,\ldots
```
pairwise coprime. Every prime of every $`A_i,B_i`$ exceeds $H$ and satisfies $i\le3p+2$. On these continuations $`B_i/A_i^{254}\to1`$.

**Proof.** Use the [construction over the rationals](PrimeTest.md#2-what-the-prime-bounds-cannot-detect) with $t+1$ periods in the original indexing. Prescribe the starting denominator divisible by every prime outside $S$ up to $H$ and every prime of $\mathcal E\setminus S$ from [the first-entry test](Polynomial.md#3-when-the-new-primes-appear). These finitely many congruences are independent of the construction at $S$. Advance three steps to the first 13. Its denominator is $205\bmod286$ by the [anchor calculation](ProductRuns.md#2-computing-one-period), is still divisible by the listed primes and increases strictly with the original start. All three valuations eventually become negative.

At a prime $p\notin S$ all the rational updates still reduce modulo $p$. If $D_i=0$ in the field, then so is every later denominator. At such a position $q_i=b/a$ and $L_i=a^2/b$ in the field, both nonzero. This excludes the listed primes and every prime of $D_0$. For the rest, divisibility of $A_i$ marks entry into zero. Divisibility of $B_i$ marks first entry into a nonzero cycle fixed by the eight-step map. These are mutually exclusive, unrepeated events by the polynomial paper, whose proof only uses reduction in the field. The same distinctness of earlier phase-labelled states gives the [prime delay bounds](PrimeDelay.md).

In the eventual negative regime write $`D_i=N_i/M_i`$ in lowest terms. Since every $p\in S$ divides $M_i$, no cancellation occurs in the numerator update, and $`M_{i+8}=C_iM_i^{256}`$. Directly,
```math
A_i=N_i+bM_i,\qquad
A_i^2B_i=N_{i+8}+A_i M_{i+8}/M_i.
```
The latter right side is a unit at every prime of $S$. Dividing by $A_i^{256}$ and using the leading coefficient of the eight-step map gives the limit. This also follows from §§3–4 below. $\square$

This construction has both families for one fixed starting integer at a time. Its continuation subtracts non-unit fractions once the prescribed choices cease to be integral. It supplies no infinite odd greedy run.

## 3. A real estimate and three local factors

Write $`s_p=v_p(q_i)`$ and $`t_p=v_p(L_i)`$ at the current index. The exact identity
```math
R_i=G_i\prod_{p\in S}p^{\,t_p-254s_p},\qquad
G_i=\frac{(D_i+b)^{256}}{C_i(D_{i+8}+D_i+b)}
\qquad (1)
```
separates a real factor from the three local factors.

**Lemma 1.** For all indices,
```math
1\lt G_i<(1+16/D_i)^{256}.
```
In particular $G_i\to1$ and $`G_i<16/15`$ for $i\ge2$.

**Proof.** Since $`D_{i+1}>D_i^2/16`$ and $D_0\ge205$, the denominators increase without bound and $`D_2>65536`$. Iterating the lower bound with the actual divisors $a_i$ gives $`D_{i+8}>D_i^{256}/C_i`$, proving the upper estimate. For $i\ge2$, the binomial expansion is bounded above by the geometric series with ratio $`256\cdot16/D_i<1/16`$.

For the other direction observe that
```math
a_j(D_{j+1}+h)<(D_j+a_{j+1})^2
\qquad\text{whenever}\qquad h\lt a_{j+1}q_j.
```
Indeed the difference of the two sides, larger minus smaller, is $`a_j(a_{j+1}q_j-h)`$. In the first seven steps take $h=a_{j+2}$, which works because $`q_j>2`$. In the eighth take $`h=D_i+b=a_iq_i`$. This works because $`a_{i+8}=a_i`$ and $`16q_{i+7}>D_{i+7}\ge D_{i+1}=D_iq_i>16q_i`$. Iterating gives $`C_i(D_{i+8}+D_i+b)<(D_i+b)^{256}`$. $\square$

If the run is genuine forever, $s_p=0$ and $t_p\ge0$ for every $p\in S$. Equation (1) proves the first part of Theorem 1. Lean's **genuine_gap** proves the corresponding integer inequality directly for eight updates with letters between 8 and 16, $`a_{i+8}=a_i`$, $D_i\ge205$, $`q_i^2 L_i=D_{i+8}+a_iq_i`$ and any divisor $B_i$ of $L_i$. In this setting $`A_i=q_i`$ when $q_i$ is a unit at $S$.

## 4. All possible local failures

Fix a prime $p\in S$. Abbreviate $\alpha=v_p(a)$, $\beta=v_p(b)$ and $`c=v_p(C_i)`$. Let $f_p$ be the first index where $`v_p(D_i)\ne0`$, or $\infty$ if none exists.

**Lemma 2.** When $f_p$ is finite, one of the following two rows applies at every $`i\ge f_p+d_p`$, where $d_2=14$, $d_{11}=23$ and $d_{13}=47$. The row is fixed for that prime.

| Regime | $`t_p-254s_p`$ |
|---|---:|
| Negative valuation of $D_i$ | $256\alpha-c$ |
| Positive valuation of $D_i$ | $256\alpha-255\beta$ |

**Negative case.** If $`u=v_p(D_i)<0`$, adding $b$ leaves the valuation unchanged. The next valuation is $2u-\alpha$, strictly smaller. After eight steps it is $256u-c$, so $s_p=u-\alpha$ and $`v_p(D_{i+8}+D_i+b)=256u-c`$. Subtraction of $256s_p$ gives the row immediately.

**Positive case at an odd prime.** At a first positive valuation $`p\nmid a_{f_p}`$, because a step into a letter divisible by $p$ from a unit gives another unit. Put $`x_i=D_i/a_i`$. Then
```math
x_{i+1}=x_i+(a_i/a_{i+1})x_i^2.
```
Once $`v_p(x_i)\ge1`$, this persists since $\beta\le1$. If $`v_p(x_i)\ge2`$, then $`v_p(D_i+b)=v_p(D_{i+8}+D_i+b)=\beta`$ and $s_p=\beta-\alpha$, which gives the second row.

It remains to check the boundary at valuation one. Modulo $p$, $y=x_i/p$ stays unchanged except on entering the letter $p$, when it becomes $h_a(y)=y+ay^2$. Start just before an entrance from 16, within seven steps. The return on $y$ is $`h_8\circ h_{16}`$. At 13 its fifth iterate takes every residue to zero. At 11 its second iterate takes every residue into $`\{0,7,8\}`$, all fixed. For the two nonzero fixed values 7 and 8, the intermediate values are 10 and 9 respectively. On each entrance $1+ay$ and $1+2ay$ are nonzero modulo 11, using the value of $y$ just before that entrance. The first assertion follows because $h_a(y)$ stays nonzero. The second can be checked at the four displayed values. Since $y$ repeats after eight steps, these tests give exactly
```math
v_p(D_i+b)=v_p(D_{i+8}+D_i+b)=1
```
when $b=p$. Both valuations are zero elsewhere. This proves the formula within $7+5\cdot8=47$ steps at 13 and $7+2\cdot8=23$ steps at 11. The finite maps are checked in Lean by **at11** and **at13**.

**Positive case at 2.** At odd letters group the steps as $(a,e,d)$ with $e=2^\ell$ and $ad=143$. If the input is $X$, the intermediate and final values are
```math
Y=X(X+e)/a,\qquad Z=Y(Y+d)/e.
```
For $`u=v_2(X)>0`$, $Y$ is even and $`v_2(Z)=u+v_2(X+e)-\ell`$. Thus the output valuation is $2u-\ell$ for $`u<\ell`$, at least $u+1$ for $u=\ell$, and $u$ for $`u>\ell`$. The only return from positive to zero valuation is $u=2,\ell=4$. Then $X=4v$ with $v$ odd and
```math
Z=v(v+4)(Y+d)/a\equiv3\pmod8.
```
Track this odd residue separately. If $X\equiv3\bmod8$, then $v_2(X^2+143)=3$. Since $a(Y+d)=X^2+143+eX$, the output has negative valuation for $\ell=4$ and positive valuation for $\ell=3$.

Here is the finite check for one aligned period, with $\ell=4,3,3,4$ in order.

| Input at the first 13 | Possible output valuations within the bounds above |
|---|---|
| 1 or 3 | negative |
| 2 | negative or at least 5 |
| at least 4 | at least 5 |
| odd with residue 3 modulo 8 | negative |

The first three rows specify input valuations. An odd input gives odd $Y$, so a first failure occurs at an odd letter. Once a failure occurs, the pair rules allow only negative valuations, positive valuations, or the special odd residue. At the next aligned start, at most six steps later because the failure index is even, the table therefore applies unless the negative case already holds. One more period suffices. From valuation at least 5 at an odd letter, $`v_2(x_i)\ge5`$ persists since $\beta\le4$. This again gives both sum valuations equal to $\beta$. Lean's **binary_exit** checks the finite transitions and the table. This proves Lemma 2. $\square$

## 5. Preventing a large factor from hiding a failure

Consider eight consecutive indices. For each prime assume either its row in Lemma 2 applies throughout or the denominators remain units locally through the needed steps. In the latter case call it a good prime for the window. For a window starting at any $s$, units from the beginning through $s+18$ suffice. For the limiting argument good primes stay units forever.

**Lemma 3.** For a good odd prime, at most one of the eight indices has $`v_p(L_i)>2`$.

**Proof.** In each continuing row the factor $2D_i+b$ is a unit at the odd prime under consideration by the [local tables](ProductRuns.md#21-odd-primes), checked in [ProductRuns.lean](../../lean/OddGreedy/ProductRuns.lean). This is a separate calculation at each prime and allows denominators at the other primes. For each aligned period meeting the window, the required start and end residues at 13 follow from the next division by 13. At 11 they follow from the preceding step and the next division by 11, with the prescribed initial residue at index zero. The last such aligned period starts no later than $s+7$. Its final 11-test needs units through at most $s+7+11=s+18$.

Set $`E_i=D_{i+8}-D_i`$ and $`m_i=v_p(E_i)\ge0`$. Since $q_i$ is a unit here, the [factorization](Polynomial.md#2-two-squares-and-a-factorization) gives
```math
m_{i+1}=m_i+t_p-v_p(a_i),\qquad q_i^2L_i=E_i+2D_i+b.
```
Thus $`v_p(L_j)>0`$ implies $m_j=0$. For $`i\lt j`$ in the window, summing the first identity gives $`v_p(L_i)\le m_j+\sum_{k=i}^{j-1}v_p(a_k)\le m_j+2`$. If the later valuation is positive, the earlier one is at most two. $\square$

**Mixed case.** Suppose at least one prime is good and at least one has failed. Choose two positions in the window where $a$ is a power of a good prime and $b$ is a power of a failed one. If 2 is good, use the two positions entering a failed odd prime. If 2 has failed, use the two positions leaving a good odd prime.

The good prime dividing $a$ contributes exactly 1 to the product in (1), since $`D_{i+8}+a q_i`$ is a unit there. The failed prime dividing $b$ contributes at most $b^{-64}$, by either row of Lemma 2 and $c\ge64\beta$. If the third prime has failed, its contribution is at most 1. Otherwise it is odd and Lemma 3 bounds its contribution by $13^2$ at one of the two positions. At that position,
```math
R_i/G_i\le13^2/8^{64}<\kappa.
```
This is why a large power in a single reflected factor cannot invalidate the comparison.

**All three failed.** Mark the positive rows by bits of weights $1,2,4$ for $2,11,13$ respectively. For each mask, (1) and Lemma 2 give
```math
\frac{R_i}{G_i}=\frac{a_i^{256}}
 {\displaystyle\prod_{p\text{ negative}}p^{v_p(C_i)}
  \prod_{p\text{ positive}}p^{255v_p(a_{i+1})}}.
```
The following phase in each window gives a value at most $\kappa$.

| Mask | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Phase modulo 8 | 5 | 6 | 5 | 0 | 3 | 6 | 3 | 3 |

For mask zero the minimum is exactly $8^{256}/C_5=\kappa$. The eight upper bounds and this exact minimum are checked by integer cross multiplication in Lean and JavaScript. For $D_0=205$ all three valuations are negative at $D_8$, checked by **example205**. Since $G_i\to1$, the sliding minima for this start tend to $\kappa$.

**Finishing Theorem 1.** Eventually all finite failures have settled and all other primes are good forever. Every eight consecutive indices then contain a position with $`R_i/G_i\le\kappa`$. Lemma 1 proves the claimed limiting bound.

For the finite delay, take any $n\ge m$. Let $p$ be a prime failing first. Among the 121 possible window starts $s=n,\ldots,n+120$, at most $d_p$ are too early for that prime to have settled. Each of the two other primes $r$ with finite failure can interfere only when
```math
s-d_r < f_r\le s+18.
```
Equivalently $`f_r-18\le s < f_r+d_r`$, excluding at most $18+d_r$ starts. The total number excluded is at most $14+23+47+2\cdot18=120$. Hence a usable window exists and ends by $n+127$. At the selected position $`R_i<(16/15)\kappa<2^{-80}`$ by Lemma 1, since the first prime has already settled. This proves Theorem 1. $\square$

## 6. Verification, scope and next question

Run from the repository root with the project's Lean toolchain and Node.js.

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/PrimeGap.lean
Get-Content -Raw experiments/OddGreedy/primeGap.cjs | node -
~~~

- [Lean](../../lean/OddGreedy/PrimeGap.lean) proves the integer inequality in §3 and checks the odd-prime residue maps, the binary transition table, the two-visit inequality given its balance and regularity hypotheses, the 128-index covering argument, the constant comparisons and the example $D_0=205$. The covering lemma uses finite failure indices. A prime with no failure can be assigned a fictitious index beyond $n+138$ for that lemma. The valuation reductions, the real estimate over the rationals and the assembly of the theorem are written mathematics.
- [JavaScript](../../experiments/OddGreedy/primeGap.cjs) minimizes independently over all eight phases for every mask. For $`0\le z<12000`$ all 27 instantaneous sign triples of $`(v_2,v_{11},v_{13})`$ occur at $D_8$. A zero valuation at this checkpoint can still fail later.
- The script computes $`A_i,B_i`$ by exact reduced rational updates for six positions of the smallest [seventh-iterate survivor](Polynomial.md#5-an-exhaustive-interval-for-the-polynomial). All six ratios exceed 1. Starting at 205, exactly one of the indices 8 through 15 has ratio below $2^{-80}$, namely 13. Lean's separate calculation of $D_8$ for 205 uses an unreduced homogeneous lift.
- The [long witness](../../lean/OddGreedy/productStart.txt) starts at the original 8. Replaying 8,206 transitions with 160 spare digits at each prime gives 8,199 complete local comparisons. The maxima of $`v_p(L_i)`$ are $15,6,129$ respectively at $2,11,13$. The calculation checks the local multipliers in (1). It does not expand the full prime products on that run.
- A separate calculation carries $D_i$ locally as $n/p^e$, keeping the numerator modulo a shrinking power of $p$. It evaluates $`v_p(D_{i+8}+D_i+b)-256v_p(q_i)`$ directly from the sums, without Lemma 2's table. Combining one unit, one positive and one negative trace at each prime gives 27 triples realizable to the tested precision by the Chinese remainder theorem. The all-unit triple passes the lower bound. All 2,106 eight-step windows starting at indices 56 through 136 in the other 26 triples have a minimum of $`R_i/G_i`$ at most $\kappa$.

**Context and novelty.** [Pihko's 2001 paper](https://www.fq.math.ca/Scanned/39-3/pihko.pdf) studies initial numerator sequences for the greedy odd algorithm. The first-entry arguments and local tables used here are from the linked project notes. The separation and simultaneous avoidance arguments are deductions in this project. A targeted literature search gave no priority determination. The arguments have not been independently refereed or formalized end to end.

**What remains.** The two products encode more than the lists of admissible prime divisors. To disprove infinite repetition it now suffices to force
```math
C_i B_i > 2^{80} a_i^{256} A_i^{254}
```
at some index for **every** $z$. The proof forces this inequality only after assuming a local failure. Using that implication to deduce the first failure would be circular. A useful next target is a bound on the outside products that uses the same ordinary starting integer across many periods without assuming a valuation leaves zero. No such bound is proved here.
