# How long can a passing representative stay unchanged?

[Return gcd](ReturnGcd.md) · [Fourier decay](Fourier13.md) · [Lean checks](../../lean/OddGreedy/FixedStarts.lean)

## Abstract

A fixed ordinary integer surviving the word $W$ must eventually take the zero lift forever. We show that **every passing prefix admits arbitrarily long finite runs of zero lifts ending in failure**, even with length proportional to the number of digits already chosen. The proof gives conditional equidistribution of distant digit blocks. A probabilistic corollary distinguishes zero lifts available at a node from those actually taken along a path. Whether even one ordinary integer passes forever remains open here.

## 1. The question for a fixed integer

Repeat $`(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16)`$, the rotation of $W$ to its first 13. Starting at $z\in\mathbb Z_{\ge0}$ set
```math
D_0=205+286z,\quad D_{j+1}=D_j(D_j+a_{j+1})/a_j,\quad
G_s(z)=\gcd\big(2288,\mathrm{num}((D_{8s}+224)^2+143)\big),
```
using rational arithmetic and reduced numerators. Call $z$ passing at depth $s$ if $G_s(z)=2288$. The [return gcd results](ReturnGcd.md#31-a-single-quadratic-at-the-checkpoint) give $`G_{s+1}\mid G_s`$ and identify infinite repetition with passing at all depths.

Write
```math
M=2^{10}11^2 13^2=20939776,\qquad B=512,\qquad R=M/B=40898,\qquad L_s=4M^s.
```
Passing depends on $z\bmod L_s$. The least passing representatives at depth zero are 2 and 3. At depth $s$ each least passing representative $u_s$ has exactly $B$ passing children
```math
u_{s+1}=u_s+L_s d_s,\qquad 0\le d_s\lt M.
```
This uses the [three local lifting laws](ReturnGcd.md#32-exact-distribution-of-the-first-decrease) with 16, 8 and 4 choices at 2, 11 and 13 respectively. Take a random infinite path by choosing the root uniformly, then choosing uniformly among the passing children at each node.

For any $z\ge0$ define the height and first deficit by
```math
h(z)=\min\{s\ge0:z\lt L_s\},\qquad \tau(z)=\inf\{s\ge0:G_s(z)<2288\}
```
with $\inf\varnothing=\infty$. At depth $i$ two different lengths arise.

* $`Z_i=\tau(u_i)-i-1`$ is the number of further periods available while retaining this same representative. It depends only on $u_i$.
* $`C_i=\inf\{t\ge0:d_{i+t}\ne0\}`$ is the length of the run of zero digits actually taken from there.

An ordinary surviving integer exists if and only if some node has $Z_i=\infty$. Equivalently there must exist a path with $C_i=\infty$ at some depth.

**Theorem 1.** Fix any passing prefix $u_r$ and let $k\ge1$. At every depth
```math
i\ge r+2999(k+1)+1153
```
the number of distinct descendants $u_i$ satisfying
```math
h(u_i)=i,\qquad \tau(u_i)=i+k+1
```
is between $\tfrac12 B^{i-r}R^{-k}$ and $\tfrac43 B^{i-r}R^{-k}$.

Choosing the least $i$ in this theorem and sending $k$ to infinity produces ordinary integers $z$ in any fixed passing class with
```math
\frac{\tau(z)-h(z)}{h(z)}\longrightarrow \frac1{2999}.
```
Thus even on starts with finite $\tau$, a universal upper bound $\tau(z)\le h(z)+o(h(z))$ is impossible. The constants are conservative.

## 2. Fourier decay survives conditioning

Fix $u_r$ and write
```math
N=M^n,\qquad y=(u_{r+n}-u_r)/L_r\in[0,N).
```
Let $\mu$ be the conditional law of $y$ on $\mathbb Z/N$. The three prime coordinates remain independent. Indeed, local continuation at each prime selects a regular tree and the Chinese remainder theorem combines all choices bijectively. Let $\nu$ be the law of the contribution from 11 alone, meaning the element equal to $y$ modulo $121^n$ and zero modulo $N/121^n$. Write $\widehat\mu(h)=\mathbb E\exp(2\pi\mathrm i hy/N)$, and likewise for $\nu$.

**Lemma 1.** For $p=13$, $\delta=1/1152$ and $`0\lt h\lt N`$,
```math
|\widehat\mu(h)|\le \tfrac76\,13^{-n/576}13^{\delta \min(v_{13}(h),2n)}
|\widehat\nu(h)|. \qquad (1)
```

**Proof.** The binary contribution to the Fourier product has modulus at most one. We check the 13-adic estimate with the prefix held fixed. Use the [inverse branches and phases](Fourier13.md#2-inverse-branches-over-the-13-adic-integers) $g_U$ for the coordinate $x_0=17+22z$. At depth $s$ the $4^s$ passing residues at 13 correspond precisely to the $2^{2s}$ values $g_U(0)\bmod p^{2s}$. Indeed passing forces all the half-period coordinates $`x_j=(D_{4j}+a_{4j+1})/13`$ through $j=2s$ integral at 13, including the endpoint by its residue $10\bmod13$. This gives inclusion in the inverse tree, and the sizes agree.

Thus $u_r$ fixes the outer $2r$ bits $P$. For a fair word $F$ of $2n$ new bits, the 13-coordinate of $y$ is distributed as
```math
\left(\frac{22 L_r}{p^{2r}}\right)^{-1}
\frac{g_{PF}(0)-(17+22u_r)}{p^{2r}}\pmod {p^{2n}}.
```
The inverse here is a unit. Passing to the corresponding factor of the character introduces one further unit from the Chinese remainder theorem. If $j=2n-\min(v_p(h),2n)$ is zero the factor is trivial. Otherwise only the first $j$ fresh bits matter, by contraction. We detail why the [Fourier decay proof](Fourier13.md#5-decay-of-the-fourier-coefficients) still applies after rescaling.

Split those $j$ bits as $UVT$ of lengths $m,t,m$ with $m=\lfloor j/3\rfloor$ and $t\ge m$. For $m\ge1$ put $x=g_V(0)$ and $`Y=(g_V(g_T(0))-x)/p^t\bmod p^m`$. The expansion there gives
```math
\frac{g_{PUVT}(0)-g_{PU}(x)}{p^{2r}}
\equiv p^{m+t}D_{PU}(x)Y\pmod {p^j},\qquad
D_{PU}(x)=p^{-2r-m}g'_{PU}(x).
```
The error has valuation at least $m+2t\ge j$. Given $V$, the digits of $Y$ still have two equally likely choices each. For independent $U,U'$ sharing exactly $s\le m-3$ inner bits, $PU,PU'$ share exactly the same number. By [derivative separation](Fourier13.md#3-why-the-derivatives-separate) the congruence $`D_{PU}(x)=D_{PU'}(x)\bmod p^m`$ can hold on at most one class modulo $p^{m-s-2}$. Its probability over $V$ is at most $2^{-(m-s-2)}$. Summing with weights $2^{-s-1}$ and counting suffix lengths at least $m-2$ trivially bounds the mean collision probability by $`2m\,2^{-m}`$ for $m\ge2$, also valid for $m=1$.

Let $\rho_x$ be the law of $D_{PU}(x)\bmod p^m$ at fixed $V$, and $\sigma_V$ the conditional law of $Y$. With $\xi$ the resulting unit frequency, taking the expectation in $T$ first and applying convexity bounds the 32nd power of the character average in modulus by
```math
\mathbb E_V\sum_b\rho_x(b)|\widehat\sigma_V(\xi b)|^{32}.
```
Cauchy–Schwarz, the collision estimate and [the binary tree moment bound](Fourier13.md#4-a-moment-estimate-on-a-binary-tree) now give the same 64th power bound $2m(C/2)^m$, $C=24050830665469201230/2^{64}$, as in equation (8) of that note. Its explicit comparison gives $\tfrac76 p^{-j/1152}$ for the modulus, valid trivially when $m=0$. This proves (1). $\square$

## 3. Distant blocks of digits

**Theorem 2.** Given any passing prefix of depth $r$, fix $k\ge1$ and $n\ge3000k+1152$. Put $H=M^k$ and $\Delta=13^{-n/576}H^{19/24}$. For every cyclic interval $I$ of $N/H$ integers modulo $N$,
```math
|H\mu(I)-1|\le9\Delta^{2/3}<1/3. \qquad (2)
```
In particular, each prescribed block of the last $k$ digits $`d_{r+n-k},\ldots,d_{r+n-1}`$ occurs with conditional probability $(1+E)/H$, $|E|\le9\Delta^{2/3}$. These are the highest $k$ digits of $y$ in base $M$.

**Proof.** Write $L=N/H$. For every interval $K$ of at most $2L$ integers,
```math
\nu(K)\le16 H^{-5/12}. \qquad (3)
```
To see this, write the contribution from 11 as $(N/121^n)b$ where $b$ is the 11-coordinate multiplied by a unit modulo $121^n$. The base-121 digits of $b$ have eight equiprobable choices at each stage from low to high, since the unit permutes the lifts of every residue. Put $a=\lfloor\log_{121}(H/2)\rfloor\le n$, using $`M<121^4`$. Given the lowest $n-a$ digits, the remaining $8^a$ possibilities are spaced at least $N/121^a\ge2L$ apart on the circle. At most one lies in $K$. Now $8^{-a}\le 8(2/H)^{5/12}$ by $`8^{12}>121^5`$, proving (3).

We have $\Delta\le13^{-2}$ since $`M^{19}<13^{125}`$. Put $\eta=\Delta^{2/3}$, $b=\lceil\eta L\rceil$, $A=[0,b)$. For $I=[0,L)$ use $J_+=[0,L+b-1)$ and $J_-=[b-1,L)$, translating both $J$ intervals for other $I$. The number of representations as $j-a$ with $j\in J_\pm$, $a\in A$, divided by $b$, respectively majorizes and minorizes $\mathbf1_I$. Indeed the larger interval contains $I+A$ and $J_- - A$ lies inside $I$.

Write $`S_K(h)=\sum_{x\in K}\exp(2\pi\mathrm i hx/N)`$. For either $J$ the zero frequency gives $|J|/N$, within $\eta L/N$ of $L/N$. For the other frequencies use (1) and Cauchy–Schwarz. The two sums needed are
```math
\begin{aligned}
\frac1N\sum_{0\lt h\lt N}13^{2\delta\min(v_{13}(h),2n)}|S_A(h)|^2
&\le b\sum_{j=0}^{2n}13^{(2\delta-1)j}\le \tfrac{13}{11} b,\\
\frac1N\sum_{0\le h\lt N}|\widehat\nu(h)S_J(h)|^2
&\le |J|\sup_x\nu(x+J)\le32 LH^{-5/12}.
\end{aligned}
```
In the first sum group by capped valuation $j$ and enlarge each group to all nonzero multiples of $13^j$. With $T=N/13^j$ and $s=b\bmod T$, complete periods cancel and orthogonality gives $(s-s^2/T)/13^j\le b/13^j$ for the unweighted contribution. Also $`13^{2\delta}<2`$. The second sum is the squared $\ell^2$ norm of $`\nu*\mathbf1_J`$, bounded by its maximum times its sum, using (3).

The nonzero contribution is bounded by the square root of the product of these sums times $\tfrac76 13^{-n/576}/b$. Thus
```math
|H\mu(I)-1|\le\eta+\tfrac76\sqrt{32\cdot13/11}\,\eta^{-1/2}\Delta
\le9\Delta^{2/3}<1/3,
```
using $`13^4>27^3`$. $\square$

## 4. Returning to an ordinary integer

**Proof of Theorem 1.** Throughout condition on $u_r$. For $i-r\ge2999k+1152$ take $n=i+k-r$ in (2) and prescribe the all-zero block. Then
```math
\Pr(C_i\ge k)=(1+E)M^{-k},\qquad
\Pr(Z_i\ge k)=(1+E)R^{-k},\qquad |E|\le 1/3. \qquad (4)
```
Indeed, conditional on $u_i$, the probability of actually taking $k$ zero digits is $`B^{-k}\mathbf1_{Z_i\ge k}`$, since each such next digit is unique if available.

To count exact lengths and heights, remove the nodes with $Z_i\ge k+1$ and those with $Z_i\ge k$ but $d_{i-1}=0$. Their probabilities are bounded respectively by
```math
\tfrac43 R^{-k-1},\qquad B^k\Pr(C_{i-1}\ge k+1)\le \tfrac43 M^{-1}R^{-k}.
```
The stronger gap in Theorem 1 covers both applications of (4). The remaining probability is at least $\tfrac12 R^{-k}$, and $d_{i-1}\ne0$ is exactly $h(u_i)=i$. Multiply by $B^{i-r}$ for the count. $\square$

**An infinite path with repeated long finite runs.** Apply Theorem 1 at the least permitted $i$ choosing $k$ much larger than $r$. Take all $k$ zero digits there. The next passing child must change the representative. Using this child as the new prefix and repeating with $k/(r+1)\to\infty$ gives an infinite path along which $`C_i=Z_i=k`$ with $k/i\to1/2999$ on the selected subsequence. Its representatives change infinitely often, so it gives no ordinary survivor.

**Typical paths.** Almost surely,
```math
\lim_{m\to\infty}\frac{\max_{m\le i<2m}Z_i}{\log_R m}
=\lim_{m\to\infty}\frac{\max_{m\le i<2m}C_i}{\log_M m}=1.
```

**Proof.** Take either variable and put $q=R$ or $M$ respectively. Fix $`0<\varepsilon<1`$. In $[2^j,2^{j+2})$ the chance of reaching $\lceil(1+\varepsilon)\log_q 2^j\rceil$ anywhere is $O(2^{-j\varepsilon})$ by (4) at $r=0$ and a union bound for all large $j$.

For the lower bound split the same interval into six consecutive parts of length $2^{j-1}$. In each part test the threshold $k=\lfloor(1-\varepsilon)\log_q 2^j\rfloor$ at indices spaced $3000k+1152$ apart. Earlier tests are decided by the preceding test index plus $k$. Even conditional on the whole prefix up to that depth, (4) gives success probability at least $\tfrac23 q^{-k}$. There are at least $`c\,2^j/j`$ trials per part for some $`c>0`$ and large $j$. The chance of missing a part is bounded by $\exp(-c'2^{j\varepsilon}/j)$ for some $`c'>0`$. Both error series converge. By Borel–Cantelli, eventually every part succeeds and the upper threshold is never reached. For $`2^j\le m<2^{j+1}`$ the interval $[m,2m)$ contains a whole part and lies within the larger interval. Let $\varepsilon$ decrease to zero through a countable sequence. $\square$

These late windows matter. A single exceptional node with $Z_i=\infty$ would occur on a positive-probability set of paths at that fixed depth. The logarithm law allows such finite initial exceptions. The proof of (2) also needs the gap to grow with $k$, precluding the limit $k\to\infty$ at one fixed depth.

## 5. Verification and scope

The [Lean file](../../lean/OddGreedy/FixedStarts.lean) checks the numerical inequalities and the deduction of the exact-count lower bound from the three counting inequalities. The conditional Fourier and probability arguments are written proofs. From the repository root run

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/FixedStarts.lean
~~~

The estimates here are proposed deductions from the linked project results. No claim of priority is intended. A possible next step is a pointwise estimate controlling exceptionally large $Z_i$ in terms of the actual representative. Theorem 1 shows how large such a bound must sometimes be.
