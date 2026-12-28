# Delay in prescribed arithmetic progressions

[Fixed starts](FixedStarts.md) · [Branch checks](../../experiments/OddGreedy/fourier11.cjs) · [Lean arithmetic](../../lean/OddGreedy/Fourier11.lean)

**Abstract.** We obtain conditional Fourier decay at 11 for the repeating odd greedy word $W$. Combining this with decay at 13 and spacing at 2 reduces the sufficient gap for a block of $k$ prescribed digits from $3000k+1152$ to $322k+192$. We can prescribe an additional residue class coprime in modulus to the three local primes. This gives ordinary starts with long, exactly specified delays after every passing prefix in every such progression.

## 1. A theorem about ordinary starts

Use [the checkpoint and tree definitions](FixedStarts.md#1-the-question-for-a-fixed-integer). Thus $D_0=205+286z$ for an ordinary integer $z\ge0$ and $`D_{i+1}=D_i(D_i+a_{i+1})/a_i`$ for the repeating word
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16).
```
Put $`G_s(z)=\gcd(2288,\mathrm{num}((D_{8s}+224)^2+143))`$, using reduced numerators. Passing means $G_s=2288$. Write
```math
M=20939776=2^{10}11^2 13^2,\quad B=512,\quad R=M/B=40898,\quad L_s=4M^s.
```
Let $h(z)$ be the least $s$ with $`z\lt L_s`$, and $\tau(z)$ the first failing depth, possibly infinite.

**Theorem.** Fix a passing representative $`0\le u_r\lt L_r`$ at depth $r$, integers $k\ge1$, $a\ge0$, $1\le q\le M^a$ with $\gcd(q,M)=1$, and any residue $c\bmod q$. For
```math
i\ge r+321(k+1)+322a+193
```
the number of ordinary starts satisfying
```math
z\equiv u_r\pmod{L_r},\qquad z\equiv c\pmod q,\qquad
h(z)=i,\qquad \tau(z)=i+k+1
```
is between $\frac12 B^{i-r}R^{-k}/q$ and $\frac43 B^{i-r}R^{-k}/q$.

In particular, taking the least allowed $i$ as $k$ increases gives starts with $(\tau-h)/h\to1/321$ in every fixed compatible progression. Thus even a bound $\tau\le(1+\lambda)h+O(1)$ on finite first failures with $`\lambda<1/321`$ cannot hold there. The estimates give no upper bound for the first failure of a specified start.

### A finite test for any modulus

**Corollary.** For any modulus $m\ge1$, write $m=dq$ where $d$ contains exactly the prime powers of $m$ supported on $2,11,13$. Let $s$ be the least nonnegative index with $d\mid L_s$, and $a$ the least nonnegative integer with $q\le M^a$. For a residue $c\bmod m$ count
```math
J=\#\{0\le u\lt L_s:G_s(u)=2288,\ u\equiv c\pmod d\}.
```
If $J=0$, every nonnegative start in the class fails by depth $s$. Otherwise, for each $k\ge1$ and $i\ge s+321(k+1)+322a+193$, the number of starts in the class with $h(z)=i$ and $\tau(z)=i+k+1$ lies between
```math
\frac{J}{2q} B^{i-s}R^{-k}\quad\text{and}\quad
\frac{4J}{3q} B^{i-s}R^{-k}.
```
Thus arbitrarily late finite failures in a progression are decidable by a single finite level of the tree.

**Proof.** Any start in the class passing depth $s$ reduces modulo $L_s$ to one of the $J$ representatives by [periodicity of the test](FixedStarts.md#1-the-question-for-a-fixed-integer). This proves the first case. In the second case all starts counted must pass depth $s$ since $`i+k+1>s`$. For each representative, the congruence modulo $d$ is automatic, so only the condition modulo $q$ remains. Apply the theorem at $r=s$ and add the bounds over the disjoint classes modulo $L_s$. The lower bound is positive. $\square$

For example, modulo 12 we have $d=4$, $q=3$ and $s=0$. Exactly the six classes reducing to 2 or 3 modulo 4 admit arbitrarily late finite failures.

### Counting classes at unequal local depths

**Corollary.** Let $`m=q\,2^e11^u13^v`$ with nonnegative integer exponents and $\gcd(q,M)=1$. Put
```math
s=\max(0,\lceil(e-2)/10\rceil,\lceil u/2\rceil,\lceil v/2\rceil),
```
```math
b(e)=\#\{1\le i\le e:i\bmod10\in\{1,4,6,8\}\},\qquad
C=2^{b(e)}4^{\lceil u/2\rceil}2^{\lfloor u/2\rfloor}2^v.
```
Exactly $qC$ residue classes modulo $m$ admit arbitrarily late finite failures. Every such class has the same $J=2B^s/C$ in the preceding bounds.

**Proof.** Project the passing residues at depth $s$ onto the three local factors. At 2 the two roots $2,3$ modulo four separate at the first bit of $z$, numbering bits from one at the least significant end. Each further period has four free signs by the [binary lifting law](ReturnGcd.md#32-exact-distribution-of-the-first-decrease). We locate the first bit distinguishing each sign.

The four pairs of steps in a period lose $3,2,2,3$ binary digits of agreement on fixed branches by the [pair calculation](ProductRuns.md#22-the-prime-2). The first branch is fixed by the incoming sign modulo eight. The other three signs select the inputs to pairs two, three and four, and the last sign selects the output modulo eight. Each sign distinguishes two odd classes differing modulo four, hence at their first differing sign two paths have difference of valuation one in that pair input or final output. The preceding pairs have lost $3,5,7,10$ digits respectively. In period $j$ counted from zero add $10j$ for previous periods and subtract one in passing from $D_0$ to $z$, since $D_0=205+286z$. Thus the first differing **bit positions** in $z$ are
```math
10j+4,\quad 10j+6,\quad 10j+8,\quad 10j+11.
```
Together with the initial bit these give exactly the positions counted by $b(e)$ through bit $e$. Each sign sequence extends freely, so every projected class has the same number of extensions. This includes $e=0$, with a single class.

At 11 the [branches below](#2-branches-at-11) give alternately four and two choices per digit, starting with four. At 13 the [binary inverse tree](Fourier13.md#2-inverse-branches-over-the-13-adic-integers) gives two per digit. The isometric coordinate changes preserve the lengths of common digit prefixes. The Chinese remainder theorem therefore gives $C$ local classes, each with equally many extensions among the $2B^s$ passing residues since each branching count depends only on the level. All $q$ choices at the remaining factor are allowed by the preceding corollary. $\square$

The [binary depth check](../../experiments/OddGreedy/binaryDepths.cjs) iterates the denominator recurrence directly for one and two periods. It verifies the counts and equal extension multiplicities at every binary precision through 12 and 22 bits respectively.

## 2. Branches at 11

Here $p=11$ and $v=v_p$. At indices $4l+2$ write $j=l\bmod2$, $e=e_j$ with $`(e_0,e_1)=(8,16)`$, and $`x_l=(D_{4l+2}+e)/p`$. For $F_{a,b}(u)=u(u+b)/a$ put
```math
H_j(x)=F_{e,11}\big(F_{13,e}(F_{e,13}(x(11x-e)))\big)+24-e.
```
Then $`H_j(x_l)=p x_{l+1}`$. The simple roots modulo 11 in the two phases are respectively
```math
A_0=\{1,2,4,10\},\qquad A_1=\{8,10\}.
```
There is also a singular root 7 in phase zero. For $x\equiv7\bmod11$, Taylor expansion gives $`H_0(x)\equiv H_0(7)\equiv33\bmod121`$. Thus $H_0(x)/11$ reduces to 3, which is not a root in phase one. For $b\in A_j$ let $g_{j,b}(t)$ be the unique solution of $H_j(x)=pt$ with residue $b$. As in [the 13-adic construction](Fourier13.md#2-inverse-branches-over-the-13-adic-integers), digit lifting and implicit expansion give
```math
v(g(x)-g(y))=1+v(x-y),\qquad g'(t)/p=1/H'_j(g(t)).
```
Each branch is an integral power series in $pt$, obtained by inversion at $g(0)$ with unit derivative of $H_j$. Use $g_U$ for composition in alternating phases with the first letter outermost.

The initial change of coordinates is
```math
x_0=\phi(z)=\big(F_{16,11}(F_{13,16}(205+286z))+8\big)/11.
```
This is integral over $\mathbb Z_{11}$ since $`D_0,D_1,D_2`$ reduce to $7,9,3$. The linear coefficient is a unit since $286/11$, $2\cdot7+16$ and $2\cdot9+11$ are units. Coefficients of degree $d\ge2$ are divisible by $11^{d-1}$. Thus $\phi$ has an isometric inverse $E$ on $\mathbb Z_{11}$. Indeed solve $z=b^{-1}(x-c-11P(z))$ by contraction for $\phi(z)=c+bz+11P(z)$. Iterating from zero gives polynomials stabilizing coefficientwise uniformly modulo every power of 11, hence a convergent restricted series, affine modulo 11. In particular
```math
v(E'(x)-E'(y))\ge1+v(x-y).
```

The $8^s$ residues $E(g_U(0))\bmod 11^{2s}$ of length $2s$ from phase zero are distinct by the isometry and contraction laws. They exhaust the passing 11-coordinate at depth $s$. Indeed, numbering the steps relative to the start of each period and using $x_1$ for its second half-period coordinate, $D_7$ equals $`x_1(11x_1-16)`$, giving residue 4 or 5. Hence $`D_8=D_7(D_7+13)/16`$ has residue 7. This gives the passing condition at 11, including at the endpoint. The [local lifting count](ReturnGcd.md#32-exact-distribution-of-the-first-decrease) is exactly $8^s$, so no further branch is needed.

## 3. Conditional Fourier decay

Fix $u_r$. Select each passing child uniformly. The [three independent local coordinates](FixedStarts.md#2-fourier-decay-survives-conditioning) of
```math
y=(u_{r+n}-u_r)/L_r\pmod N,\qquad N=M^n
```
combine by the Chinese remainder theorem. Write $\widehat\mu(h)=\mathbb E\exp(2\pi\mathrm i hy/N)$ and similarly for component measures, each component zero at the other primes.

**Lemma.** For $j=2n-\min(v_{11}(h),2n)$ the 11-component has Fourier modulus at most $4\cdot11^{-j/128}$.

**Proof.** Let $P$ be the fixed first $2r$ symbols. Up to a unit multiplier and translation, the character acts modulo $p^j$ on
```math
\frac{E(g_{PF}(0))-u_r}{p^{2r}},
```
where $F$ consists of $j$ fresh independent symbols uniform in their respective alphabets. This follows by dividing by the remaining unit $L_r/p^{2r}$ and discarding deeper symbols by contraction. Write $m=\lfloor j/6\rfloor$. The claim is trivial for $m=0$. Otherwise split $F=UVT$ into lengths $2m,t,2m$ with $t\ge2m$. Put
```math
x=g_V(0),\quad Y=(g_V(g_T(0))-x)/p^t,\quad
D_U(x)=p^{-2r-2m}(E\circ g_{PU})'(x).
```
Expanding at $x$ shows that the part of the displayed variable depending on $T$ is $p^{2m+t}D_U(x)Y$ modulo $p^j$. Each outer branch gains one factor $p$ in its linear and higher terms, so the error after rescaling is divisible by $p^{2m+2t}$. The outer $E$ has integral expansion and loses no precision.

### Derivative collisions

Consider two independent $U,U'$ sharing exactly $s\le 2m-3$ innermost letters. For distinct $x,y$ we have
```math
v\left(\frac{D_U(x)}{D_{U'}(x)}-\frac{D_U(y)}{D_{U'}(y)}\right)
=s+d+v(x-y),\quad d\in\{1,2\}.
```
To check this, strip off the common inner letters and consider the next two letters in each word. Let $J$ be the quotient of the normalized derivatives for these two-letter maps. The [finite calculation](../../experiments/OddGreedy/fourier11.cjs) evaluates $J(0),J(1),J(2)$ modulo $11^3$ by solving the branch equations there. The inner letters are ordered increasingly since a reciprocal preserves valuations of differences. The two outer letters vary independently.

| Starting phase | $d=v(J(1)-J(0))=1$ | $d=2$ |
|---|---:|---:|
| 0 | 0 | 16 |
| 1 | 16 | 8 |

Whenever $d=2$ the second difference is zero modulo $11^3$. Indeed the script checks this for each pair. As $J$ is an integral series in $11x$, this forces its quadratic coefficient to be divisible by $11^3$ in that case. Thus the linear coefficient has valuation $d$ and all higher ones have larger valuation. Each remaining outer normalized derivative, including $E'$, varies by a multiple of $11^{3+v(x-y)}$ after the two contractions, so these unit factors preserve the estimate. Reinstating the common inner letters cancels their derivatives and adds $s$ to the valuation of the input difference.

Write $\rho_x$ for the distribution of $D_U(x)$ modulo $p^{2m}$ at fixed $V$. The preceding estimate restricts a collision to one class modulo $p^{2m-s-2}$. A block of $b$ letters has probability at most $8^{-\lfloor b/2\rfloor}$ in either phase, and these first letters are determined by the corresponding residue. Thus the mean collision probability is bounded by
```math
\mathbb E_V\sum_z\rho_x(z)^2
\le\sum_{s=0}^{2m-3}8^{-\lfloor s/2\rfloor-\lfloor(2m-s-2)/2\rfloor}+8^{1-m}
\le128m\,8^{-m}.
```
The final term allows agreement in at least $2m-2$ letters.

### Eighth moment

Condition on $V$ and let $\sigma$ denote the law of $Y\bmod p^{2m}$. At each digit, given all lower digits, the choices are a uniform affine image with nonzero slope of the corresponding $A_j$ (the phase here follows $T$). Indeed after a fixed prefix of $T$ of length $b$, the remaining input is passed through $g_V$ composed with those $b$ branches. On dividing out $p^{t+b}$ from output differences, the map modulo $p$ is affine with unit slope, by composing the one-branch linear expansions modulo $p^2$. The prefix is determined by the lower digits.

Use Fourier transforms on the indicated finite cyclic group. For the uniform laws on $`A_0,A_1`$ the sums of eighth powers of Fourier moduli modulo 11 are respectively
```math
C_0=69916/4^8,\qquad C_1=770/2^8.
```
The script counts equal ordered four-term sums modulo 11 and multiplies by 11 before normalizing. The same moments hold for affine images. By [the digit moment argument](Fourier13.md#4-a-moment-estimate-on-a-binary-tree),
```math
\sum_{h\bmod p^{2m}}|\widehat\sigma(h)|^8\le(C_0 C_1)^m.
```
Indeed for eight independent draws, given the lower digits the next equation for equality of two four-term sums has fixed carry. Character orthogonality followed by Hölder on the eight factors bounds its probability by $C_j/11$ at each digit. Multiply and use orthogonality again.

If $A$ is the original character average at 11, taking expectation over $T$ first and applying convexity gives
```math
|A|^4\le\mathbb E_V\sum_z\rho_x(z)|\widehat\sigma(\xi z)|^4
```
with $\xi$ a unit. Cauchy–Schwarz and the collision estimate now give
```math
|A|^8\le128m(C_0 C_1/8)^m
\le12800\cdot11^{-6m/16}.
```
Here $`(C_0 C_1/8)11^{3/8}<99/100`$ and $m(99/100)^m\le100$ by geometric summation. Since $j\le6m+5$ and $`12800\cdot11^{5/16}<4^8`$, this proves the lemma. $\square$

## 4. Simultaneous use of three primes

**Interval estimate.** Suppose $n\ge322b+192$, $b\ge1$. The probability of any progression of $L$ terms modulo $N$ with invertible step, where $2\le H=N/L\le2M^b$, is within relative error $1/4$ of $L/N$.

Multiply by the inverse step to work with intervals. This unit does not affect any valuation or local branching count. Write $\nu$ for the contribution from 2 alone after multiplication. By the lemma and [conditional decay at 13](FixedStarts.md#2-fourier-decay-survives-conditioning), at $`0\lt h\lt N`$ we have
```math
|\widehat\mu(h)|\le\frac{28}6\,D\,11^{j_{11}/128}13^{j_{13}/1152}|\widehat\nu(h)|,
\quad D=(11^9\cdot13)^{-n/576},\quad j_p=\min(v_p(h),2n).
```
On any interval $K$ of at most $2L$ terms we have $\nu(K)\le32H^{-2/5}$. Fix the low $n-l$ base-1024 digits of the binary contribution divided by $N/1024^n$, where $l=\lfloor\log_{1024}(H/2)\rfloor\le n$. The remaining $16^l$ equiprobable choices are spaced at least $N/1024^l\ge2L$ apart. Thus $\nu(K)\le16^{-l}\le16(2/H)^{2/5}$.

Apply the [interval smoothing proof](FixedStarts.md#3-distant-blocks-of-digits) with $\eta=1/16$, $s=\lceil\eta L\rceil$, $A=[0,s)$ and $J=[0,L+s-1)$ or $[s-1,L)$, translating $J$ as needed. The normalized count of representations $j-a$ with $j\in J,a\in A$ bounds the interval indicator above or below. The zero frequency differs from $L/N$ by at most $\eta L/N$. With $S_K$ the unnormalized character sum over $K$, the two estimates for the other frequencies are
```math
\begin{aligned}
N^{-1}\sum_{0\lt h\lt N}11^{j_{11}/64}13^{j_{13}/576}|S_A(h)|^2
&\le (11/9)(13/11)s,\\
N^{-1}\sum_{0\le h\lt N}|\widehat\nu(h) S_J(h)|^2
&\le64 L H^{-2/5}.
\end{aligned}
```
Indeed enlarge each group of valuations to all nonzero multiples of $`d=11^{j_{11}}13^{j_{13}}`$. The unweighted sum divided by $N$ over such multiples is $(u-u^2/(N/d))/d\le s/d$ by orthogonality with $u=s\bmod (N/d)$. Sum the two geometric series using $`11^{1/64},13^{1/576}<2`$. The second bound is Parseval and the interval estimate on $\nu$, bounding the squared norm of $`\nu*\mathbf1_J`$ by its maximum times its sum.

Cauchy–Schwarz gives relative error at most
```math
\eta+45\eta^{-1/2} D H^{4/5}<1/4.
```
In fact $`(11^9\cdot13)^{805}>M^{1152}`$ and $`11^9\cdot13>2^{33}`$ imply $`D H^{4/5}\le 2^{4/5-11}<1/1024`$. This proves the estimate.

## 5. Counting exact delays

Take $n\ge322(k+a)+192$. Prescribing the highest $k$ digits of $y$ restricts it to an interval of $M^{n-k}$ integers. Requiring $u_{r+n}\equiv c\bmod q$ in addition selects a progression of length within one of $M^{n-k}/q$, since $L_r$ is a unit modulo $q$. This expected length exceeds 16, so $N/L\le2M^{k+a}$. By the interval estimate its probability lies between
```math
\frac{2}{3qM^k}\quad\text{and}\quad\frac{4}{3qM^k},
```
using $`(3/4)(15/16)>2/3`$ and $`(5/4)(17/16)<4/3`$.

Take $n=i+k-r$ and prescribe zeros. For a representative $u_i$ with $`\tau(u_i)>i+k`$, the chance of actually taking these zero lifts is exactly $B^{-k}$, and the final representative equals $u_i$. Otherwise the chance is zero. Thus the probability at depth $i$ of $u_i\equiv c\bmod q$ with $`\tau(u_i)>i+k`$ lies between $\frac23 R^{-k}/q$ and $\frac43 R^{-k}/q$.

Remove those passing one more depth, of probability at most $\frac43 R^{-k-1}/q$ by the same argument with $k+1$. Also remove those with height below $i$. For these the preceding digit was zero as well, so prescribing $k+1$ zeros at the original depth $i+k$ and multiplying by $B^k$ bounds their probability by $\frac43 R^{-k}/(qM)$. The depth in the theorem suffices for both applications. The remaining probability is at least $\frac12 R^{-k}/q$. Multiply by the number $B^{i-r}$ of equiprobable descendants. By $h(z)=i$ each qualifying start is exactly its own representative at depth $i$. $\square$

## Verification and limits

From the repository root run

~~~sh
node experiments/OddGreedy/fourier11.cjs
node experiments/OddGreedy/fourier11Audit.cjs
lean lean/OddGreedy/Fourier11.lean
~~~

The first script checks the roots, derivative comparisons and eighth moments. The [independent audit](../../experiments/OddGreedy/fourier11Audit.cjs) starts from the denominator recurrence and tests all 121 lifts of each passing 11-coordinate through four periods. It finds $8,64,512,4096$ distinct passing words respectively, with eight children per parent. This tests the local encoding at finite depth.

Lean checks the large integer comparisons and depth inequalities. The analytic and counting arguments are written proofs using the linked earlier results. No priority or optimality claim is made. The required depth grows with the prescribed block length, so one cannot take an infinite zero block at a fixed depth in this argument.
