# Square divisibility and two kinds of primes in a periodic odd greedy run

[Main report](report.md) · [Polynomial and endpoint test](ProductRuns.md) · [Lean checks](../../lean/OddGreedy/PolynomialSteps.lean)

## Abstract

We study the degree-256 rational polynomial whose integer orbits encode infinite repetitions of $W$. Every integral jump from $z$ is divisible by $(205+286z)^2$. A second divisibility, by the square of an individual greedy choice, gives an integer of size comparable to the 254th power of the current denominator. Outside an explicit finite set, its prime divisors occur at only one step and never divide any greedy choice in the prescribed run. A result of Bugeaud, Evertse and Győry shows that these primes account for asymptotically all of this integer's logarithmic size, counting multiplicities. This statement is uniform over sufficiently long finite runs.

Two exhaustive searches find exactly five nonnegative $z\le5\cdot10^{32}$ whose seventh iterate is integral. None has an integral eighth iterate. This excludes infinite runs in this range of the polynomial coordinate. It does not settle the unrestricted question.

## 1. Coordinates and results

Throughout this note we rotate $W$ to start at its **first 13**, relabelling that position as zero. Let
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad a_{i+8}=a_i.
```
Write $D_i$ for the denominator of the reduced remainder and $q_i$ for the denominator of the unit fraction subtracted. On an uncancelled run
```math
a_iq_i=D_i+a_{i+1},\qquad
D_{i+1}=D_i q_i=F_i(D_i),\qquad
F_i(x)=x(x+a_{i+1})/a_i.
```
We start below $2/3$. The choices increase, and the prescribed transitions are greedy because $`a_{i+1}<2a_i`$. For each phase put
```math
P_i=F_{i+7}\circ\cdots\circ F_i,\qquad
T(z)=\frac{P_0(205+286z)-205}{286}.
```
Superscripts on $T$ count compositions. By [Theorem 3 of the preceding paper](ProductRuns.md#3-an-integer-test-using-only-the-endpoint), an infinite repetition exists if and only if some integer $z\ge0$ stays integral under $T$ forever. In particular, if $T^n(z)$ is integral, every preceding iterate is integral. The last period can conceal an even denominator, which prevents the next return.

**Theorem 1.** If $z,T(z)$ are nonnegative integers, then
```math
(205+286z)^2\mid T(z)-z.
```
On any reduced, uncancelled run, not necessarily periodic, for every $`j>i`$ within the run we have
```math
q_i^2\mid D_j+a_jq_i. \qquad (1)
```

**Theorem 2.** Whenever eight transitions starting at $i$ follow the prescribed uncancelled word, let
```math
L_i=\frac{D_{i+8}+a_iq_i}{q_i^2}.
```
There is an explicit finite set $\mathcal E$ of primes depending only on the word such that any prime outside $\mathcal E$ dividing $L_i$ divides no other $L_j$ and no $q_j$ in the run. If $U_i$ is the largest divisor of $L_i$ coprime to all primes in $\mathcal E$, then
```math
\log U_i=(254+o(1))\log D_i \quad (i\to\infty). \qquad (2)
```
The limit ranges over all runs with at least $i+8$ transitions. It does not assume the existence of an infinite run. This is a statement about the product of prime powers. It gives no comparable bound on the number of distinct primes.

## 2. Two squares and a factorization

The normalized variable $u=x/a_i$ evolves under one map to $`u+(a_i/a_{i+1})u^2`$. The coefficients of $u^2$ add under composition of maps tangent to the identity. Consequently
```math
P_i(x)=x+x^2 H_i(x),\qquad
H_i(0)=\frac{C}{a_i},\qquad
C=\sum_{j=0}^7\frac{a_j}{a_{j+1}}=\frac{2439}{286}.
```
Each $H_i$ has degree 254 and lies in $`\mathbb Z[1/286][x]`$. For $X=205+286z$ the jump is $X^2H_0(X)/286$. Its only possible denominator primes are 2, 11 and 13, all coprime to $X$. If the jump is integral it must therefore be a multiple of $X^2$. This reasoning also covers the exceptional final period.

For (1), $q_i$ divides every subsequent denominator. At $j=i+1$ the sum in (1) equals $`a_iq_i^2`$. To propagate, use
```math
a_j(D_{j+1}+a_{j+1}q_i)=D_j^2+a_{j+1}(D_j+a_jq_i).
```
The right side is divisible by $q_i^2$, and $q_i$ is coprime to $a_j$ because $`q_i\mid D_j`$ and the remainder is reduced. This proves Theorem 1 and the integrality of $L_i$.

**Reflection.** Write $a=a_i$, $b=a_{i+1}$. The two inputs $x$ and $-x-b$ give the same value under $F_i$, hence also under $P_i$. Thus
```math
P_i(x)+x+b=(x+b)^2H_i(-x-b).
```
In particular $`L_i=\ell_i(D_i)`$ for the polynomial $`\ell_i(x)=a^2H_i(-x-b)`$. It has degree 254 and positive leading coefficient. With $`E_i=D_{i+8}-D_i`$ we obtain
```math
a_i E_{i+1}=E_i q_i^2 L_i,\qquad
a_i H_{i+1}(F_i(x))=H_i(x)\ell_i(x). \qquad (3)
```
The first equality follows by subtracting the updates at $i$ and $i+8$. For the second use $`P_{i+1}\circ F_i=F_i\circ P_i`$ and cancel the squared input factors as a polynomial identity. The two factors $q_i^2$ and $L_i$ lead to different prime divisors.

## 3. When the new primes appear

Take $\mathcal E$ to consist of $2,11,13$, the prime divisors of $2439=3^2\cdot271$, and the prime divisors of the reduced numerators of the eight rational numbers
```math
P_i(-a_{i+1}/2)+a_{i+1}/2,\qquad 0\le i<8. \qquad (4)
```
They are all nonzero. To see why, track $y=-x/a_i$. Then $y\mapsto y-c_i y^2$ with $`c_i=a_i/a_{i+1}\in(1/2,2)`$. At the critical input $x=-a_{i+1}/2$ the next normalized value is $1/(4c_i)\in(0,1/2)$. It is positive and strictly decreases at every further step. Thus no critical point of any constituent quadratic can ever enter a periodic orbit of the phase-dependent maps over the rationals.

Fix $p\notin\mathcal E$ and work modulo $p$. A state at phase $i$ will be called fixed for one period if $P_i(x)=x$. This property persists after one step by the composition identity. We claim
```math
p\mid L_i
\quad\Longleftrightarrow\quad
P_i(D_i)\ne D_i,\quad
P_{i+1}(D_{i+1})=D_{i+1}\ne0
\quad\text{in }\mathbb F_p. \qquad (5)
```
Indeed let $r=-D_i-b$. If $`\ell_i(D_i)=0`$, then $H_i(r)=0$. We have $r\ne0$ by the constant term of $H_i$. Also $`P_i(D_i)=P_i(r)=r`$. The possibility $r=D_i$ would give the critical fixed point excluded by (4). Further, $D_i=0$ would imply $r=P_i(0)=0$. Thus $`D_{i+1}=F_i(D_i)`$ is nonzero and fixed for one period. Conversely a first entry as in (5) forces $`F_i(P_i(D_i))=F_i(D_i)`$ with distinct inputs. The other input is $r$, necessarily nonzero. This gives $P_i(r)=r$ and hence $p\mid L_i$.

There is only one first entry. The orbit could never have reached zero before it, since zero persists. It cannot reach zero afterwards because it is then on a nonzero cycle. Since $p\mid q_j$ would give $D_{j+1}=0$ in the field, this proves both disjointness claims. In fact the test separates primes entering the zero cycle from primes entering other cycles with period dividing one copy of the word.

A direct size restriction follows. The $i+1$ phase-labelled states through position $i$ are distinct and nonzero, since a previous repetition would put the orbit on a cycle before its first entry. The image bound in [§§2–3 of the prime paper](PrimeDelay.md) uses exactly this distinctness. It gives $i\le3p+2$ for every such $p$. This restriction also applies to the new factors, regardless of the primes dividing the actual greedy choices.

## 4. Size of the product outside the exceptional set

Write $`[N]_{\mathcal E}=\prod_{p\in\mathcal E}p^{v_p(N)}`$ for the part of a nonzero integer supported on the exceptional primes. We use [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3). For a fixed squarefree polynomial $`f\in\mathbb Z[x]`$ of degree $d\ge2$ and any $`\epsilon>0`$ it gives
```math
[f(y)]_{\mathcal E}\ll_{f,\mathcal E,\epsilon}|f(y)|^{1/d+\epsilon}
```
at integer arguments with $f(y)\ne0$. The constant is ineffective.

Fix an integer $m\ge1$ and pull the polynomial back $m$ individual steps. For $i\ge m$ set
```math
V=\ell_i\circ F_{i-1}\circ\cdots\circ F_{i-m},\qquad Y=D_{i-m}.
```
Then $V(Y)=L_i$. The degree is $254\cdot2^m$, but every root has multiplicity **at most 254**, independently of $m$. Indeed every complex zero $x$ of $\ell_i$ satisfies $P_i(x)=-x-b$, so $F_i(x)$ is fixed for one period. A critical point on any of the $m$ preceding maps would then have a periodic forward tail. This is impossible by the real calculation following (4), since each critical input is itself rational. Thus the composition up to $x$ has nonvanishing derivative at every preimage. This proves the multiplicity assertion even if $\ell_i$ has repeated roots.

Take $f$ to be the product of the distinct primitive irreducible integral factors of $V$, ignoring its constant multiplier. Its degree $d$ is at least $2^m$. By the multiplicity bound,
```math
[L_i]_{\mathcal E}\ll_{V,\mathcal E}[f(Y)]_{\mathcal E}^{254}.
```
Using the cited theorem with $\epsilon=1/d$ gives
```math
\log [L_i]_{\mathcal E}\le 508\log Y+O_m(1).
```
There are only eight phases for each fixed $m$. Since $`D_{j+1}\ge D_j^2/16`$, we have $\log Y\le2^{-m}\log D_i+\log16$. Also $D_i$ grows at least geometrically, uniformly over these runs. Divide by $\log D_i$, let $i$ tend to infinity, then let $m$ tend to infinity. This proves
$`\log[L_i]_{\mathcal E}=o(\log D_i)`$. Finally $`\log L_i=254\log D_i+O(1)`$ by the leading term of $\ell_i$, proving (2).

**Interpretation.** [Faber and Granville, Theorem 1](https://arxiv.org/pdf/0903.1344#page=2) gives primitive prime factors in differences of iterates for a broad class of fixed rational maps and nonperiodic orbits, with stated exceptions. Here (3) separates two sources of primes at the level of individual quadratic steps. The estimate concerns the product with multiplicities in the second source, uniformly over growing finite prefixes even as the initial integer varies. We make no claim of priority. No explicit threshold for (2) follows from this argument.

## 5. An exhaustive interval for the polynomial

**Computer-assisted result.** For $0\le z\le 5\cdot10^{32}$ the following are exactly the starts with $T^7(z)\in\mathbb Z$. In every case $T^8(z)\notin\mathbb Z$.

| $z$ | Genuine complete periods among the seven |
|---:|---:|
|64783979283151853364488527573539|7|
|71405136627408122614097070222010|6|
|148540241275643918594474820575458|6|
|224874656402047427787959093647418|7|
|466899923103713897120943193758059|7|

The two six-period entries have an even intermediate denominator during the last period, as allowed by the [endpoint theorem](ProductRuns.md#3-an-integer-test-using-only-the-endpoint). The table excludes an infinite repetition with a phase-3 denominator $X=205+286z$ in this range. In particular, a repetition that has already completed its preceding phase-zero steps must reach the first 13 with $`X>205+286\cdot5\cdot10^{32}`$. This bound concerns the denominator at 13. The [earlier search](PrimeTest.md#4-six-periods-and-the-first-failure) concerns the initial denominator at 8.

### 5.1. Coverage

Let $Z=5\cdot10^{32}$, $H=11^6$, $K=11^4$, $Q=13^{14}$, $L=HQ$. For the odd primes each complete period loses at most two digits, so $z\bmod p^{2n}$ suffices to test the endpoint after $n$ periods. The extra initial digit comes from the factor 286 in $X$. At the odd primes an integral checkpoint has no intervening nonunits, by the argument in §3 of the preceding paper. For a successful seventh iterate the first six periods must also have only odd denominators. We can therefore filter the first 20 or 22 **pairs** of transitions by the test in [§2.2](ProductRuns.md#22-the-prime-2), allowing the exceptional case only at the end of the full check.

The two implementations take different paths.

- [JavaScript](../../experiments/OddGreedy/polynomialSearch.cjs) lifts one digit at a time at 11 and 13, checking the next necessary residue and replaying the prescribed choices. The labels in this script use the earlier phase-zero indexing, starting its loop at 3. At 2 it lifts the two input classes for each pair, using the exact losses $3,2,2,3$ cyclically. Twenty pairs use $z\bmod 2^{50}$.
- [C](../../experiments/OddGreedy/polynomialAudit.c) starts at the first 13, evaluates $d(d+b)/a$ directly, exhausts all classes modulo $11^6$ and all their refinements modulo $11^{10}$ that could pass, and lifts by two digits at 13. At 2 it evaluates 22 pairs, using $z\bmod 2^{55}$. For the full seven periods it tests the rational endpoint using the whole product before division, permitting even intermediates in the final period.

Both obtain 512 possible residues modulo $H$, 32,768 modulo $HK$, and 16,384 modulo $Q$. For each allowed pair modulo $H,Q$ obtain its unique representative $w\in[0,L)$ by the Chinese remainder theorem. Both codes cover
```math
z=w+Lt,\qquad 0\le t\le\lfloor Z/L\rfloor.
```
The binary modulus $M$ is either $2^{50}$ or $2^{55}$. Since $L$ is odd and $`Z/L\lt M`$, each allowed residue $v\bmod M$ gives at most one possible shift, namely $t=(vL^{-1}-wL^{-1})\bmod M$. JavaScript sorts the transformed binary residues and scans a cyclic interval. C groups them into $2^{18}$ bins of width $2^{37}$, larger than the maximum shift, and examines the start bin and its successor. Both further test $\lfloor z/H\rfloor\bmod K$ against the higher digits for $w\bmod H$, and finally check the exact bound on $z$.

| Stage | JavaScript | C |
|---|---:|---:|
| Binary classes | 1,048,576 | 4,194,304 |
| Shifts within the coarse upper bound | 559,976,964 | 69,982,473 |
| Higher digits at 11 and $z\le Z$ | 2,448,847 | 306,547 |
| Integral seventh iterate | 5 | 5 |

In JavaScript the binary products modulo $2^{52}$ use two 26-bit limbs. The high-high term vanishes and the sum of the two cross terms is below $2^{53}$. A small addend can carry one operand just past $2^{52}$, in which case its low limb is at most 16 and the same bound holds. All stored shifts, wraparound sums and higher-digit computations are exact integers below $2^{53}$, with arbitrary-precision integers for the large products. C uses unsigned arithmetic. Wraparound is intentional for binary residues, where even the full seven periods lose at most 98 of 128 bits. The odd-prime tests start with at most $13^{15}$, so products of the reduced arguments fit in 128 bits. Initial $205+286z$ and the reconstructions fit as well.

### 5.2. Reproduction and trust

From the project root with the existing local Elan installation in PowerShell, run

~~~powershell
Get-Content -Raw experiments/OddGreedy/reflectedFactors.cjs | node -
Get-Content -Raw experiments/OddGreedy/polynomialSearch.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/PolynomialSteps.lean
.\.elan\bin\leanc -O3 -std=c11 -Wall experiments/OddGreedy/polynomialAudit.c -o .lake\polynomialAudit.exe
.\.lake\polynomialAudit.exe
~~~

The C audit needs a compiler supporting unsigned 128-bit integers and an existing build directory. On systems with such a C compiler, a stand-alone build also works, for example `cc -O3 -std=c11 experiments/OddGreedy/polynomialAudit.c -o polynomialAudit`. It prints the starts in traversal order, then the last three counts of its column.

- [PolynomialSteps.lean](../../lean/OddGreedy/PolynomialSteps.lean) proves (1) as `square` and the polynomial jump under the eight exact integer updates as `checkpoint_jump`. Its kernel checks the table entries with `results` by iterating the product recurrence modulo $286$ times the product of the remaining divisors. A negative valuation persists after a failed division. The no-return theorem justifies stopping at the first missed checkpoint. Only the individual outcomes are kernel-checked. Exhaustiveness uses both searches and the coverage proof.
- [reflectedFactors.cjs](../../experiments/OddGreedy/reflectedFactors.cjs) tests the factorization and (5) on 2,216,192 phase-residue combinations over the primes up to 2,000 outside $`\{2,11,13\}`$. The additional exceptions from (4) and $2439$ in that range are $3,17,19,31,43,269,271,907$. Removing the exception condition altogether would give 22 false positives in those tests. The script also verifies (1) by exact arithmetic for the first 14 transitions from the smallest start in the table.
- The finite-field argument and the asymptotic size estimate are written proofs. The latter relies on an external theorem. No end-to-end formalization or independent third-party replication is claimed.

## 6. Remaining obstacle

Every long genuine prefix supplies the two disjoint kinds of prime divisors above. The same results allow arbitrarily long finite prefixes. To exclude an integer orbit for all time one would need an additional constraint linking those primes or the successive congruence classes to the **fixed** starting integer. Neither a growing lower bound on prime factors nor the finite search supplies that constraint.
