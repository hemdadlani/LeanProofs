# Return ratios at every lag

[One-period gap](PrimeGap.md) · [Local rows](ProductRuns.md) · [Lean checks](../../lean/OddGreedy/ReturnRatios.lean)

## Result

Fix one nonnegative integer $z$ and use the [checkpoint convention](PrimeGap.md#1-what-is-being-measured).
Thus $D_0=205+286z$, the letters repeat $(13,16,11,8,13,8,11,16)$,
$`q_i=(D_i+a_{i+1})/a_i`$ and $`D_{i+1}=D_i q_i`$, continued over the rationals.
Write $`[x]_S=\prod_{p\in S}p^{v_p(x)}`$ for $`S=\{2,11,13\}`$.
The run is genuine forever exactly when every $D_i$ is a unit at all three primes.

For a lag of $s\ge1$ periods put $d=256^s$, $\lambda=(d-1)/255$,
$a=a_i$, $b=a_{i+1}$ and
```math
C_i=\prod_{k=0}^7 a_{i+k}^{2^{7-k}},\qquad
N_{i,s}=D_{i+8s}+D_i+b,\qquad
A_i=q_i/[q_i]_S,\qquad B_{i,s}=N_{i,s}/[N_{i,s}]_S.
```
The two outside parts are positive integers. Define
```math
R_{i,s}=\frac{(a A_i)^d}{C_i^\lambda B_{i,s}},\qquad
G_{i,s}=\frac{(D_i+b)^d}{C_i^\lambda N_{i,s}},\qquad
H_{i,s}=R_{i,s}^{1/\lambda}.
```
At lag one $`H_{i,1}=R_{i,1}`$ is exactly the earlier $R_i$,
since $`N_{i,1}=q_i^2 L_i`$ and its outside part includes $A_i^2$.

**Theorem, genuine case.** Suppose the run is genuine forever.
Then $`H_{i,s}>1`$ everywhere.
For every fixed $s\ge1$,
```math
\liminf_{i\to\infty}H_{i,s}
=\liminf_{j\to\infty}\min_{t\in\{3,7\}} H_{8j+t,s}=1.
```
For any sequence of positive integer lags $s_j\to\infty$,
```math
\lim_{j\to\infty}\min_{t\in\{3,7\}} H_{8j+t,s_j}=1.
```
**Failure case.** If even one prime fails, then for every sufficiently large $n$ and **all** $s\ge1$,
```math
\min_{0\le t<8}H_{n+t,s}
\le (1+16/D_n)^{256}\,\kappa\,8^{1/\lambda-1},
\qquad \kappa=\frac{2^{218}}{11^{68}13^{17}}<2^{-80}.
```
At $z=0$ the minimum divided by $`\kappa\,8^{1/\lambda-1}`$ tends to one
uniformly in $s$. Thus $`\liminf_{i\to\infty}H_{i,s}=1`$ over **all** steps
for any one fixed lag would suffice for infinite repetition. The growing-lag limit compares the same lag at
both phases of a period.

## The real factor

There is an exact identity
```math
\frac{R_{i,s}}{G_{i,s}}=\frac{[N_{i,s}]_S}{[q_i]_S^d},
\qquad 1\lt G_{i,s}^{1/\lambda}<(1+16/D_i)^{256}.
```
Indeed the full product of weighted divisors over $8s$ steps is $C_i^\lambda$
by the geometric sum. The lower estimate $`D_{i+8s}>D_i^d/C_i^\lambda`$
gives the upper bound since $d/\lambda\le256$.
For the reverse estimate use $`a_j(D_{j+1}+h)<(D_j+a_{j+1})^2`$
whenever $`h\lt a_{j+1}q_j`$. Take $h=a_{j+2}$ until the last step,
then $h=D_i+b$. Write $u=i+8s-1$. Since
$`q_u>D_u/16\ge D_iq_i/16>q_i`$, the last choice satisfies
$`a_{u+1}q_u=a_i q_u>a_i q_i=D_i+b`$.
Iterating proves the strict inequality on the left.

## Genuine runs

Now $`R_{i,s}/G_{i,s}=[N_{i,s}]_S`$ is an integer. In the four odd phases
$1,3,5,7$ the sum $N_{i,s}$ is odd. Use the [continuing rows](ProductRuns.md#21-odd-primes)
at the two odd primes. In order of these four phases, the denominator residues
in period $j$ take the forms

| Prime | Four residues | Choices |
| --- | --- | --- |
| 13 | $(U,1,V,11)$ | $`U\in\{6,9\}`$ and $`V\in\{4,11\}`$ |
| 11 | $(9,A,B,C)$ | $`(A,B)\in\{(3,9),(6,9),(1,2),(8,2)\}`$ and $`C\in\{4,5\}`$ |

Each tuple identifies one continuing row at that prime. Here a
continuing period includes the endpoint congruence $D_{8j+8}\equiv205\bmod286$
as well as the unit conditions throughout. For a comparison on a finite
run we require these conditions through the later of the two periods.
At phases 3 and 7 the next letter is 13, so 13 cannot divide either sum.
If 11 divides both sums, the row at $j+s$ has
$(A',B',C')=(9-A,B,9-C)$.
If this held for all sufficiently large $j$, applying the reflection twice
would make the 11-rows eventually $2s$-periodic.
By the [agreement law](ProductRuns.md#1-the-observations)
two tails agreeing in arbitrarily many rows have identical initial
denominators at a checkpoint, contrary to strict growth.
Thus for infinitely many $j$ at least one of the two phases has $`R_{i,s}=G_{i,s}`$.
This proves the fixed-lag assertion.

For all $s$ put $`m_i=v_{11}(D_{i+8s}-D_i)`$ and $`t_i=v_{11}(N_{i,s})`$.
Subtracting the two updates gives
```math
m_{i+1}=m_i+t_i-v_{11}(a_i).
```
At phase 7, $`t_i>0`$ implies $m_i=0$ by the row table.
Only one division by 11 occurs from phase 3 through phase 6.
Thus at least one of phases 3 and 7 has $t_i\le1$,
so the minimum in the growing-lag assertion is bounded above by
$11^{1/\lambda}(1+16/D_{8j})^{256}$, as required.

**Simultaneous equality in a bounded window.**
All four odd phases have $`R_{i,s}=G_{i,s}`$ exactly when the combined
11- and 13-rows coincide at $j$ and $j+s$.
At 13, phases 1 and 5 detect changes in $U,V$.
At 11, phases 5 and 7 detect changes in $B,C$.
With $B$ fixed, phase 3 detects a change in $A$.
Here detection means divisibility of $N_{i,s}$ at that prime.
Therefore any 33 consecutive continuing periods contain such a pair
with $1\le s\le32$. This window is sharp for finite genuine runs,
since all 32 distinct combined rows can be prescribed consecutively by
[free lifting](ProductRuns.md#23-joining-the-periods).

## Failure at a prime

Use the settled regimes from [the one-period proof](PrimeGap.md#4-all-possible-local-failures).
Let $\alpha=v_p(a)$, $\beta=v_p(b)$ and $`c=v_p(C_i)`$.
At a failed prime, for all sufficiently late $i$ independently of $s$,
```math
v_p(R_{i,s}/G_{i,s})=
\begin{cases}
d\alpha-\lambda c & \text{negative regime},\\
d\alpha-(d-1)\beta & \text{positive regime}.
\end{cases}
```
In the first case $`v_p(D_{i+8s})=d v_p(D_i)-\lambda c`$ is strictly
smaller than $`v_p(D_i)<0`$. In the second case both $D_i+b$ and
$N_{i,s}$ have valuation $\beta$. Indeed the settled valuations of the
denominators exceed $\beta$ except possibly at the boundary at 11
entering the letter 11. There $D_i/11\bmod11$ repeats every period
and neither $1+D_i/11$ nor $1+2D_i/11$ vanishes modulo 11
by the linked boundary calculation.

If every prime fails, it follows that
```math
R_{i,s}/G_{i,s}=a^{1-\lambda}(R_{i,1}/G_{i,1})^\lambda.
```
Use the [one-period bound](PrimeGap.md#5-preventing-a-large-factor-from-hiding-a-failure)
at one of the eight positions and $a\ge8$.
For $z=0$ all three regimes are negative. The scaled minimum is sharp
because $`a_i^{255}/C_i\ge\kappa/8`$ in every phase with equality at phase 5
where $a_i=8$. Indeed the local factor to the power $1/\lambda$ is
$`a_i^{1/\lambda} a_i^{255}/C_i`$.

In a mixed case choose the two positions going from a surviving prime
power $a$ to a failed prime power $b$, using 2 on the appropriate side.
The prime of $a$ contributes one since $D_{i+8s}$ is a unit there and
$a q_i$ is divisible by that prime. The prime of $b$ contributes at most
$b^{-64\lambda}$ since $c\ge64\beta$. If the third prime failed it
contributes at most one. Otherwise it is odd. For this prime use the same
difference identity as above, replacing 11 by that prime.
A positive valuation of $N_{i,s}$ forces zero valuation of the difference
since $2D_i+b$ is a unit on every continuing row at that prime.
Between the two positions at most two divisions by this prime occur.
Hence its contribution is at most $13^2$ at one of them.
There $`R_{i,s}/G_{i,s}\le13^2\,8^{-64\lambda}\le(\kappa/8)^\lambda`$
using $`\kappa>2^{-81}`$. This completes the proof. $\square$

## Checks and limits

[Lean](../../lean/OddGreedy/ReturnRatios.lean) recomputes the odd-phase
rows, checks the reflection and simultaneous equality tests on the rows,
derives the infinitely frequent alternative from nonperiodicity, and checks
the scaled minimum. Run `lean lean/OddGreedy/ReturnRatios.lean`.
The use of local rows, valuation analysis and limiting arguments are written proofs.
The theorem does not show whether even one fixed start attains the genuine
liminf. It gives a necessary pattern for such a start and a conditional
separation from all starts that fail.
