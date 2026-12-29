# Fourier decay at 13 and a bound on starts that avoid a low ratio

[Main report](report.md) · [The two prime products](PrimeGap.md) · [Finite Lean checks](../../lean/OddGreedy/Fourier13.lean) · [Independent computations](../../experiments/OddGreedy/fourier13.cjs)

## Abstract

Does every ordinary starting integer in the polynomial parametrization of $W$ eventually yield $`R_i<1`$? We obtain an unconditional counting bound. Among $X$ consecutive starts, at most $6X^{0.26961}$ can avoid even the stronger inequality $`R_i<2^{-80}`$ through an explicit time of order $\log X$. The bound is uniform in the location of the interval and also holds in progressions of step prime to 13.

The main argument proves decay of finite Fourier coefficients for the binary tree of allowable residues at 13. It uses a calculation of derivatives modulo $13^3$ and a 64th moment estimate. Counting the tree alone gives exponent $\log_{13}2=0.270238\ldots$. The improvement is small, and the constants make the simpler estimate preferable at practical scales. The result does not exclude an individual infinite run.

## 1. The question and the result

Rotate $W=(8,11,16,13,16,11,8,13)$ to its first 13 and repeat the letters
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16).
```
Given an integer $z\ge0$, set $D_0=205+286z$. Use the prescribed rational recurrence for all time,
```math
q_i=(D_i+a_{i+1})/a_i,\qquad D_{i+1}=D_iq_i,\qquad
L_i=(D_{i+8}+D_i+a_{i+1})/q_i^2.
```
Let $`A_i,B_i`$ be the parts of $`q_i,L_i`$ outside $2,11,13$, retaining multiplicities. As in the [separation theorem](PrimeGap.md), set
```math
C_i=\prod_{j=0}^7 a_{i+j}^{2^{7-j}},\qquad
R_i=\frac{a_i^{256}A_i^{254}}{C_i B_i}.
```
For a genuine infinite repetition all the ratios exceed 1. By that theorem, if any $D_j$ has a nonzero valuation at a prime of $`\{2,11,13\}`$, some $R_i$ with $i\le j+127$ is less than $2^{-80}$.

**Theorem 1.** Let $X\ge2$ be an integer and let $\mathcal I$ be any progression of $X$ nonnegative integers with common difference prime to 13. Set
```math
n=\left\lceil\frac{1152}{1151}\log_{13} X\right\rceil,\qquad
\gamma=\frac{1152\log_{13}2-1}{1151}<0.26961.
```
Then
```math
\#\{z\in\mathcal I:R_i(z)\ge 2^{-80}\text{ for every }0\le i\le4n+128\}
\ \le\ 6X^\gamma.
\qquad (1)
```

In particular, the starting integers that never give $`R_i<1`$ have upper density zero, uniformly over translated intervals. The new content is the smaller exponent in (1). The earlier [sparsity argument](Sparsity.md) already gives zero density. The theorem concerns the checkpoint coordinate $z$ for $W$, not arbitrary initial numerators.

The proof puts **all** starting integers into the count. No failure is assumed for an individual integer. Instead we show directly that few integers can pass a necessary congruence condition, then apply the previous separation theorem to the complement.

**Finite corollary using the earlier exhaustive search.** For every integer $0\le z\le5\cdot10^{32}$ there is an $i\le186$ with $`R_i<2^{-80}`$.

Indeed, suppose $`D_0,\ldots,D_{59}`$ are units at $2,11,13$. Since their only possible denominator primes are these three, they are integers. The [anchor calculation](ProductRuns.md#2-computing-one-period) at the first 13 in period eight forces $D_{56}\equiv205\bmod286$. Specifically, the division at 56 gives the residue at 13, the preceding step at 55 and division at 58 give the residue at 11, and oddness gives the residue at 2. Hence the seventh polynomial iterate $(D_{56}-205)/286$ is integral.

The [interval search](Polynomial.md#5-an-exhaustive-interval-for-the-polynomial) leaves only five such candidates. In table order their first nonunit indices are $57,54,54,58,58$, contradicting the assumption. Thus the first nonunit index is at most 59, and §1's separation result gives $i\le59+127=186$. This is a consequence of the previous computer-assisted interval coverage, not an extension of its range. Lean's **misses** checks the five individual computations by retaining the product of nine periods of divisors and dividing the modulus by each successive letter. Until the first failure the current denominator is a unit, so failed exact division of $`D_i+a_{i+1}`$ makes $D_{i+1}$ a nonunit.

## 2. Inverse branches over the 13-adic integers

Write $p=13$, $v=v_p$, and $`e_0=16,e_1=8`$. At index $4k$, put $j=k\bmod2$, $e=e_j$, $f=e_{1-j}$ and
```math
x_k=(D_{4k}+e)/13,\qquad x_0=17+22z.
```
For $F_{a,b}(u)=u(u+b)/a$ let
```math
H_j(x)=F_{f,13}\big(F_{11,f}(F_{e,11}(x(13x-e)))\big)+f.
```
Thus $`H_j(x_k)=13x_{k+1}`$. All coefficients are in $\mathbb Z_{13}$, the 13-adic integers. Congruences in this ring can be read at any finite precision.

If $`D_0,\ldots,D_{4n+1}`$ are all 13-adic units, then $`x_0,\ldots,x_n`$ are integral at 13 since $`x_k=D_{4k+1}/D_{4k}`$. The two simple roots of $H_j$ modulo 13 are as follows.

| $j$ | Root 0 | Root 1 | Derivatives in that order |
|---|---:|---:|---|
| 0 | 10 | 11 | 9, 4 |
| 1 | 6 | 10 | 6, 7 |

For $`b\in\{0,1\}`$ let $g_{j,b}(t)$ be the unique solution of $H_j(x)=pt$ reducing to root $b$. Existence and uniqueness follow by lifting one digit at a time, since $H'_j$ is a unit. Each branch satisfies
```math
v(g_{j,b}(x)-g_{j,b}(y))=1+v(x-y),\qquad
g'_{j,b}(x)/p=1/H'_j(g_{j,b}(x)).
\qquad (2)
```
The first formula follows by factoring the difference of the polynomial values. We use derivatives in the ordinary power series sense. Around any $x$, the branch at $x+h$ is a power series in $ph$ with integral coefficients. Indeed, expand $H_j$ around the known solution and solve for successive inverse coefficients by dividing by its unit linear coefficient. These series converge for $h\in\mathbb Z_{13}$.

For a word $U$ of $r$ bits, $g_U$ denotes the composition of the $r$ chosen branches in alternating phases. The **first** bit is outermost. Starting phases are determined by position in a longer word. Define
```math
D_U(x)=p^{-r}g'_U(x).
```
Here the subscript $U$ distinguishes a normalized derivative from the denominators $D_i$. This derivative is a unit and is a power series in $px$ over $\mathbb Z_{13}$, by (2) and the chain rule. It follows also that
```math
g_U(x+h)=g_U(x)+p^rD_U(x)h+p^rh^2 E,\qquad E\in\mathbb Z_{13}.
\qquad (3)
```
To see the stated divisibility without dividing by factorials, compose the single-branch expansions inductively. Every existing error term gains a factor $p$ under the next outer branch.

For a fixed starting phase let $\mathcal C_n$ be the residues $g_U(0)\bmod p^n$ over all words of length $n$. These form a binary tree with exactly $2^n$ distinct residues, each equally likely under independent fair bits. In fact two words agreeing for $k$ outermost bits before differing yield values whose difference has valuation exactly $k$ by (2). In particular, any specified residue modulo $p^k$ has probability at most $2^{-k}$ for $k\le n$. A start in the set on the left of (1) must have $17+22z\bmod p^n\in\mathcal C_n$ with starting phase zero.

## 3. Why the derivatives separate

**Lemma 1.** Suppose $U,U'$ have the same length $r$ and phase, and agree for exactly $s$ innermost bits, where $s\le r-2$. Then for distinct $x,y\in\mathbb Z_{13}$,
```math
v\left(\frac{D_U(x)}{D_{U'}(x)}-\frac{D_U(y)}{D_{U'}(y)}\right)
=s+2+v(x-y).
\qquad (4)
```

**Proof.** First take two-bit words with inner bits 0 and 1 respectively. Write $b,d$ for the two outer bits. For the quotient $J$ of normalized derivatives the following table gives $J(t)\equiv u+169wt\bmod2197$ at $t=0,1,2$.

| Starting phase | $(b,d)=(0,0)$ | $(0,1)$ | $(1,0)$ | $(1,1)$ |
|---|---|---|---|---|
| 0, entries $(u,w)$ | (1845,12) | (963,1) | (79,1) | (1338,12) |
| 1, entries $(u,w)$ | (1078,9) | (430,4) | (1808,4) | (1247,9) |

These computations only require solving the two successive inverse equations modulo $13^3$ and multiplying the reciprocal derivatives in (2). The [Lean certificate](../../lean/OddGreedy/Fourier13.lean) verifies the table by substituting explicit preimages into the forward equations. Crucially all the slopes $w$ are units.

As the denominator is a unit, $`J(t)=\sum_{k\ge0}c_k p^k t^k`$ with $`c_k\in\mathbb Z_{13}`$. The second difference at $0,1,2$ gives $2p^2 c_2\equiv0\bmod p^3$, hence $p\mid c_2$. The first difference then gives $v(pc_1)=2$. All coefficients of degree at least two are divisible by $p^3$. Factoring $x-y$ proves (4) when $r=2,s=0$. Taking the reciprocal preserves the valuation.

Adding any further outer branches multiplies $J(t)$ by a unit-valued function $K(t)$ satisfying $v(K(x)-K(y))\ge3+v(x-y)$. Indeed each extra normalized derivative is a series in $p$ times its argument, and the argument has already passed through at least two contractions. Thus this multiplication preserves the exact valuation of differences. Finally a common inner composition of length $s$ cancels from the derivative quotient and changes the input distance by $s$ digits. This proves (4). $\square$

**Lemma 2.** Choose $U$ uniformly of length $m\ge1$ and independently choose $V$ uniformly of length $\ell\ge m$ starting at the next phase after $U$. Put $x=g_V(0)$. Let $\rho_x$ be the probability distribution of $D_U(x)\bmod p^m$ with $x$ fixed. Then
```math
\mathbb E_x\sum_\xi \rho_x(\xi)^2\le 2m\,2^{-m}.
\qquad (5)
```

**Proof.** The sum is the conditional probability that two independent words $U,U'$ give the same derivative residue. If they share exactly $s\le m-3$ inner bits, (4) implies that all inputs giving equality lie in at most one residue class modulo $p^{m-s-2}$. Its probability is at most $2^{-(m-s-2)}$. The chance of that exact common suffix length is $2^{-s-1}$. For $m\ge2$, sum these products and add the probability $2^{-(m-2)}$ of sharing at least $m-2$ bits. The result is $`2m\,2^{-m}`$. At $m=1$ the trivial bound suffices. $\square$

## 4. A moment estimate on a binary tree

For $q=p^m$ write $e_q(t)=\exp(2\pi \mathrm i t/q)$, using any integer representative. For a probability measure $\nu$ on residues modulo $q$ write $`\widehat\nu(h)=\mathbb E_{Y\sim\nu}e_q(hY)`$.

**Lemma 3.** Suppose the digits of $Y$ are chosen from low to high, each uniformly from two distinct possibilities given the already chosen digits. The possibilities can depend on the entire past. Then
```math
\sum_{h\bmod p^m}|\widehat\nu(h)|^{64}\le C^m,\qquad
C=\sum_{j=0}^{12}\left|\cos\frac{\pi j}{13}\right|^{64}
=\frac{24050830665469201230}{2^{64}}.
\qquad (6)
```

**Proof.** Take 64 independent samples. By character orthogonality the left side is $p^m$ times the probability that the sum of the first 32 agrees with the sum of the other 32 modulo $p^m$. Condition on all earlier digits of every sample. If agreement has survived, the carry is fixed. The next equation is a prescribed sum modulo $p$ of 64 independent fair two-point variables with signs. For a two-point variable with nonzero digit difference $d$ the character of frequency $j$ has expectation of modulus $|\cos(\pi jd/p)|$. Thus the probability of that sum is at most
```math
\frac1p\sum_{j\bmod p}\prod_{k=1}^{64}|\cos(\pi j d_k/p)|\ \le\ C/p
```
by Hölder's inequality, since multiplication by each $d_k$ permutes the residues. Iterating proves (6). Expanding the 64th power and summing the roots of unity gives $C=13\cdot 2^{-64}\sum_{k\equiv32\bmod13}\binom{64}{k}$, where $0\le k\le64$. $\square$

## 5. Decay of the Fourier coefficients

**Theorem 2.** For either phase let $\mu_n$ be uniform on $\mathcal C_n$. For $p\nmid h$,
```math
|\widehat\mu_n(h)|\le\frac76\, p^{-n/1152}.
\qquad (7)
```
If $`v(h)=a\lt n`$, the same bound holds with $n-a$ in the exponent.

**Proof.** Write $m=\lfloor n/3\rfloor$ and $\ell=n-2m$. For $m\ge1$ split the random word into three independent words $U,V,T$ of lengths $m,\ell,m$ in that order. Put
```math
x=g_V(0),\qquad Y=\frac{g_V(g_T(0))-x}{p^\ell}\bmod p^m.
```
With $V$ fixed, (2) shows that the map $t\mapsto(g_V(t)-x)/p^\ell$ preserves the valuation of differences. Thus $Y$ still has the fair two-choice digit structure required by Lemma 3. Denote its conditional law by $\nu_V$.

By (3), since $m+2\ell\ge n$,
```math
g_U(g_V(g_T(0)))\equiv g_U(x)+p^{m+\ell} D_U(x)Y\pmod {p^n}.
```
Taking the expectation in $T$ first, then using the triangle inequality and convexity,
```math
|\widehat\mu_n(h)|^{32}
\le \mathbb E_V \sum_{\xi\bmod p^m}\rho_x(\xi)
            |\widehat\nu_V(h\xi)|^{32}.
```
Cauchy–Schwarz on the joint sum over $V,\xi$ gives
```math
|\widehat\mu_n(h)|^{64}
\le\left(\mathbb E_V\sum_\xi\rho_x(\xi)^2\right)
   \left(\mathbb E_V\sum_\xi|\widehat\nu_V(h\xi)|^{64}\right)
\le 2m(C/2)^m.
\qquad (8)
```
Here $h$ must be a unit, and both factors use the same middle word. No statistical independence of the derivative distribution and $\nu_V$ is needed.

For the explicit constant put $\lambda=13^{1/6}C/2$. Exact integer comparison gives $`\lambda^6<499/500`$. With $r=\lfloor m/6\rfloor$ we have
```math
2m\lambda^m\le12(r+1)(499/500)^r\le6000
```
by comparison with the sum of the geometric series. Consequently (8) gives
```math
|\widehat\mu_n(h)|\le 6000^{1/64}13^{-m/384}
\le 6000^{1/64}13^{2/1152}13^{-n/1152}
<\tfrac76\,13^{-n/1152}.
```
This bound also holds trivially for $n=1,2$. For $`v(h)=a\lt n`$ the character factors through the smaller modulus $p^{n-a}$. The projected distribution is exactly $\mu_{n-a}$ because the outermost $n-a$ letters already determine the residue. This proves the second assertion. $\square$

## 6. Counting ordinary integers

**Proof of Theorem 1.** Write $Q=13^n$, $\delta=1/1152$, $d=\log_{13}2$. Parameterize the progression by $j=0,\ldots,X-1$. Then $17+22z$ is an affine function of $j$ with unit slope modulo $Q$. Pull back $\mu_n$ by this bijection. The resulting probability measure $\mu$ has the same bounds (7), since translation only changes a phase and the slope preserves frequency valuations. Also $Q\ge X$, so the indices in the progression are distinct modulo $Q$.

For an integer interval $I$ write $`S_I(h)=\sum_{j\in I} e_Q(hj)`$. Let $`I=[0,X-1]`$ and $`J=[0,2X-2]`$ be integer intervals. Majorize membership in $I$ by the distribution of differences $j-i$ with $j\in J,i\in I$, counted modulo $Q$ and divided by $X$. Indeed for each $k\in I$ the $X$ pairs $(k+i,i)$ contribute. Multiplicities are kept even if $J$ wraps around the modulus. Orthogonality gives
```math
\mu(I)\le\frac{2X-1}{Q}
+\frac1{QX}\sum_{0\lt h\lt Q}|\widehat\mu(h) S_I(h) S_J(h)|.
\qquad (9)
```

For any interval $K$ of length $L$ and $`0\le a\lt n`$,
```math
\frac1Q \sum_{\substack{0\lt h\lt Q\\p^a\mid h}} |S_K(h)|^2\le L/p^a.
```
In fact, writing $L=bM+r$, $M=Q/p^a$ and $`0\le r\lt M`$, the $b$ complete periods cancel at every nonzero frequency in that sum. Orthogonality on the remainder gives exactly $(r-r^2/M)/p^a$.

Group (9) by **exact** valuation $a$, and apply Cauchy–Schwarz and the last bound to the larger sum over multiples of $p^a$. This yields
```math
\mu(I)\le \frac{2X}Q+
\frac76\sqrt{2}\,Q^{-\delta}\sum_{a\ge0}13^{-(1-\delta)a}
\le \frac{2X}Q+2Q^{-\delta}.
```
The last comparison follows from $`13^\delta<2`$ and $`(7/6)\sqrt 2\,(13/11)<2`$.

There are $2^n=Q^d$ atoms of equal mass. By §2 every start avoiding the low ratio through $4n+128$ corresponds to one of these atoms. Since $`X^{1/(1-\delta)}\le Q<13 X^{1/(1-\delta)}`$, their count is at most
```math
2X Q^{d-1}+2 Q^{d-\delta}
\le 6 X^{(d-\delta)/(1-\delta)}.
```
Finally $`2^{877}<13^{237}`$ gives $`d<237/877`$ and $`\gamma<0.26961`$. This proves (1). $\square$

## 7. Verification and limitations

From the repository root run

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Fourier13.lean
Get-Content -Raw experiments/OddGreedy/fourier13.cjs | node -
~~~

- [Lean](../../lean/OddGreedy/Fourier13.lean) verifies the roots and their simplicity, both inverse equations at all tabulated inputs, the normalized derivative quotients by cross multiplication, the five-term binomial sum and the integer comparisons for the constants. The Fourier estimates and the proof that these finite tests suffice for arbitrary lengths are written arguments.
- [JavaScript](../../experiments/OddGreedy/fourier13.cjs) finds the inverses again by Newton lifting. It independently generates the allowed classes by running the original denominator equations modulo powers of 13, checking each successive digit. All 8,190 residues over depths 1 through 12 agree with the inverse tree. The last test there requires divisibility at the next 13 and permits a nonunit output.
- It tests (4) in both phases at lengths 3, 6 and 8 with four distances between the inputs. All 276,160 comparisons passed. For depths 3 through 19 it checks (5) by counting ordered collisions and tests 21,836 linearizations in §5. It also computes the moment numerator by cyclic convolution. The printed floating-point Fourier samples are exploratory and play no role in the proof.

**Relation to earlier work.** The [project's earlier count](Sparsity.md) exploits the number of branches at each prime. The present calculation uses how the derivatives change between branches. For broader context, [Baker and Banaji](https://arxiv.org/abs/2401.01241) study Fourier decay under nonlinear maps in Euclidean space, and [Fraser and Hambrook](https://arxiv.org/abs/1708.05770) construct measures with Fourier decay over the $p$-adics. Neither result is invoked to deduce (7). The argument here is proposed for this specific tree. The literature search establishes no claim of priority, and there has been no independent referee review.

**Why this does not prove the universal statement.** For fixed $X$, increasing the depth far past the chosen $n$ eventually makes the Fourier error term $2Q^{d-\delta}$ larger, since $`d>\delta`$. There is also an obstruction to replacing (7) by a pointwise bound with exponent greater than $d$. Parseval gives $`\sum_h|\widehat\mu_n(h)|^2=Q/2^n`$. The frequencies divisible by 13 contribute $(Q/13)/2^{n-1}$ by projection. Thus the mean square at the remaining frequencies is $(11/12)2^{-n}$. A uniform bound on their moduli cannot have exponent greater than $d/2$.

The single-prime Fourier argument therefore has a definite limit. A next target is cancellation in the **signed** Fourier sum for a specified ordinary start, or a bound exploiting simultaneous compatibility at 2, 11 and 13. Neither follows from (7). The existence of even one exceptional integer remains open here.
