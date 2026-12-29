# A real power approximation test for a fixed start

[Return gcd](ReturnGcd.md#31-a-single-quadratic-at-the-checkpoint) · [Lean checks](../../lean/OddGreedy/PowerTargets.lean)

Use the checkpoint convention for $W$. Repeat the letters
$`a_i=(13,16,11,8,13,8,11,16)_{i\bmod 8}`$, put $`b_i=a_{i+1}`$ and
continue over the rationals, including after failure,
```math
D_0=205+286z,\quad z\in\mathbb Z_{\ge0},\qquad
D_{i+1}=D_i(D_i+b_i)/a_i.
```
For any real $`\beta>1`$ define
```math
c_i=\left(\prod_{k=0}^7 a_{i+k}^{2^{7-k}}\right)^{1/255},\qquad
U_i(\beta)=c_i\beta^{2^i},\qquad
K_i=2a_i a_{i+2}-b_i^2.
```
Thus $8\le c_i\le16$, $`c_i^2=a_i c_{i+1}`$ and $`U_i^2=a_iU_{i+1}`$.

## A gap at each checkpoint

For each fixed start the limit
$`\alpha=\lim_{i\to\infty}D_i^{1/2^i}`$ exists and exceeds one.
Write $U=U_{8s}(\alpha)$, let $d$ be its distance from the two
residue classes $785,1071\pmod{1144}$, and use
$`G_s=\gcd(2288,\mathrm{num}((D_{8s}+224)^2+143))`$
with reduced numerator.

**Theorem 1.** At every checkpoint $s\ge1$,
```math
\begin{aligned}
G_s=2288 &\quad\Longrightarrow\quad 3/U < d < 4/U,\\
G_s<2288 &\quad\Longrightarrow\quad d>U^{-1/6}.
\end{aligned}
```
In particular the fixed start produces an infinite repetition exactly
when $d\lt U^{-1/6}$ at infinitely many checkpoints. In that case
$Ud\to15/4$. There is no requirement on the gaps between the
checkpoints being tested. This uses the [monotone gcd and its
equivalence](ReturnGcd.md#31-a-single-quadratic-at-the-checkpoint)
with passage.

### Real estimate

Write $`Y_i=D_i+b_i/2`$. We prove the estimate also for a perturbed
recurrence $`a_iD_{i+1}=D_i(D_i+b_i)+r_i`$ with $|r_i|\le48$
and $D_0\ge205$. Thus
```math
a_i Y_{i+1}=Y_i^2+K_i/4+r_i.
```
Since $`D_{i+1}\ge D_i^2/16`$, these numbers grow without bound.
Also $`D_i^2\lt a_iD_{i+1}`$ and
$`a_i(D_{i+1}+b_{i+1})<(D_i+b_i)^2`$ since
$`b_i(D_i+b_i)>48+16^2`$. Thus
$`(D_i/c_i)^{1/2^i}`$ increases and
$`((D_i+b_i)/c_i)^{1/2^i}`$ decreases, with ratio tending to one.
Their common limit is $\alpha$ and
$`D_i\lt U_i(\alpha)\lt D_i+b_i`$.

For $`E_i=U_i(\alpha)-Y_i`$ this gives $|E_i|\le8$ and
```math
E_i(U_i(\alpha)+Y_i)=K_i/4+r_i+a_iE_{i+1}.
\qquad (1)
```
Since $|K_i|\le343$, we get $`|E_i|<131/D_i`$.
For the original recurrence $r_i=0$. At $i=8s$, $K_i=30$ and
$D_{i+1}\ge3485$ give $`7\lt U^2-Y_i^2<8`$ because
$`13\cdot131/3485<1/2`$. In fact
$U^2-Y_i^2\to15/2$. As $Y_i\ge205$, the identity
$`U E_i=(U^2-Y_i^2+E_i^2)/2`$ and $`0\lt E_i<8/(2\cdot205)`$ give
```math
7 < 2U E_i < 15/2+13\cdot131/3485+(4/205)^2 < 8.
```
Thus $`3\lt U E_i<4`$ and $U E_i\to15/4$.

### A denominator estimate including failed starts

Still take $r_i=0$. We have $D_1=(205+286z)(17+22z)\ge3485$,
with residues 5 modulo 8 and 9 modulo 11. Hence
$`n=2D_2=D_1(D_1+11)/8`$ is integral and equals 6 modulo 11.
Thus $4D_3=n(n+16)/11$ is integral. The lower bounds
$n\ge1520000$ and $4D_3\ge209200000000$ follow directly.

Write $`D_i=N_i/M_i`$ starting with $M_3=4$, without requiring lowest terms.
Continue with $`M_{i+1}=a_i M_i^2`$ and $`N_{i+1}=N_i(N_i+b_i M_i)`$.
The integer comparisons
```math
M_7=1448858008095350885187584,\qquad
(16M_7)^7\le209200000000^{16}\le N_7
```
start an induction. Indeed $`16M_{i+1}\le(16M_i)^2`$ and
$`N_{i+1}\ge N_i^2`$, so for every $i\ge7$,
```math
D_i\ge16(16M_i)^6.
```

By the gcd equivalence, $G_s=2288$ exactly when $`Y_{8s}=D_{8s}+8`$
is an integer in one of the target classes. In that case the real estimate
gives the first bound and the limit along such checkpoints. Otherwise
$Y_{8s}$ is at distance at least $1/M_{8s}$ from the target.
That distance exceeds $16U^{-1/6}$, so subtracting $4/U$
proves the second bound. $\square$

## Which real bases could work?

The [finite classification at error two](ThresholdTwo.md) treats the boundary case of the next criterion.

The next criterion does not require constructing $\alpha$ from a
rational orbit first. Take $`\beta>1`$. At each $i$ choose a positive integer
$m_i$ coprime to 286 and put
```math
Y_i=m_i+b_i/2,\qquad
e_i=U_i(\beta)^2-Y_i^2-K_i/4.
```

**Theorem 2.** If $\limsup |e_i|$ is finite, it is a nonnegative even
integer. In particular, if it is below two, then eventually
```math
a_i m_{i+1}=m_i(m_i+b_i).
```
There exists an infinite repetition of $W$ from some checkpoint if
and only if there is a choice of $\beta$ and $(m_i)$ with
$`\limsup |e_i|<2`$.

**Proof.** As $U_i(\beta)\to\infty$, bounded $e_i$ gives
$`U_i(\beta)-Y_i=O(1/U_i(\beta))`$. Hence
```math
e_i=a_i m_{i+1}-m_i(m_i+b_i)+o(1).
```
The integer on the right is even since both denominators are odd and
consecutive letters have opposite parity. This proves the first two
claims. In the resulting exact tail, $a_i$ is coprime to $m_i$,
so $`(m_i+b_i)/a_i`$ is an integer dividing $m_{i+1}$ and is odd.
For all sufficiently large $i$ these choices are greedy and strictly
increasing, since $`0\lt b_i<2a_i`$ and $m_i\to\infty$.
The remainders are reduced since $m_{i+1}$ is coprime to $b_i$.
Advance to a later first 13 to obtain the
[required checkpoint](ProductRuns.md#2-computing-one-period).
Conversely use $`m_i=D_i`$ on an infinite run and $\beta=\alpha$.
Equation (1) gives $`e_i=a_iE_{i+1}\to0`$. $\square$

**Why an estimate of order $1/U_i$ alone falls short.**
Uncountably many bases allow $`U_i(\beta)-Y_i=O(1/U_i(\beta))`$
at every sufficiently late step with $2\le\limsup|e_i|\le48$.

To see this, begin with any fixed $m_0\ge1000$ coprime to 286.
Choose $m_{i+1}$ coprime to 286 within three of
$`m_i(m_i+b_i)/a_i`$. A closed interval of length six contains at
least three consecutive odd numbers, at most one divisible by 11
and at most one divisible by 13 among the three. When $a_i=8$,
instead allow distance six. Among six consecutive odd numbers
at least four are available. Exclude the exact quotient and always
leave at least two choices in these steps.

All paths have $|r_i|\le48$ for the perturbed recurrence in (1)
and infinitely many nonzero defects. Use each path's real limit
as $\beta$. Then $`|U_i(\beta)-Y_i|<131/m_i<1/2`$, so the chosen
$m_i$ are uniquely recoverable from the base by rounding.
The infinitely many binary choices therefore give uncountably
many bases. Equation (1) gives the bounds on the limsup.
No such base can satisfy the exact-tail criterion by a different
eventual choice of integers, since rounding is unique there too.

## Algebraic bases are excluded even at sparse times

For **every algebraic** $`\beta>1`$ and every $`0<\theta<1`$,
only finitely many positive integers $n$ satisfy
```math
|c_0\beta^n-h|<\theta^n
\quad\text{for some odd integer }h.
```
This also excludes the checkpoint targets with $n=256^s$, since
both residues are odd. In particular no algebraic base can work
in Theorem 2, where $h=m_{8s}+8$ and the error is
$O(\beta^{-256^s})$. Choose $`\beta^{-1}<\theta<1`$.

Indeed suppose there are infinitely many such $n$.
Apply [Kulkarni, Mavraki and Nguyen, Theorem 1.4](https://arxiv.org/pdf/1511.08525#page=3)
with one base $\beta$, constant coefficient $c_0$, number field
$\mathbb Q(\beta,c_0)$ and constant height bound $`1+h_{\rm Weil}(c_0)`$.
Non-degeneracy is automatic for one base. The theorem gives integrality
of $\beta$ over $\mathbb Z$ and, outside finitely many of the selected
indices, the pseudo-Pisot property for $c_0\beta^n$. In particular its
trace over $\mathbb Q$ in its own field is integral. Every distinct
conjugate other than itself has modulus below one, hence tends to zero
uniformly along these indices. Indeed the conjugates have form
$\sigma(c_0)\sigma(\beta)^n$ with $`|\sigma(c_0)|=c_0>1`$, so only
$`|\sigma(\beta)|<1`$ can occur among the other values.
Thus the trace is eventually the nearest integer.

In a common normal extension, reduce the trace modulo a prime above 2.
All conjugates of $\beta$ are integral, and all conjugates of $c_0$
vanish there since their 255th powers equal the same even integer.
Hence the trace is even, a contradiction. $\square$

## Scope and checks

The algebraic exclusion alone gives no failure for an ordinary start.
In fact the real limit $\alpha$ is already transcendental for **all**
these starts, by [Nguyen, Theorem 1.4](https://arxiv.org/pdf/2112.14937#page=3).
To apply it, let $P$ be the eight-step polynomial. It is non-integrable
in that theorem's sense. The critical point $-8$ of its first quadratic
has a strictly nonperiodic forward tail by the
[critical point calculation](Polynomial.md#3-when-the-new-primes-appear),
whereas power and signed Chebyshev maps have finite critical orbits.
The Böttcher coordinate $\phi$ normalized at infinity by
$\phi(x)\sim x/c_0$ is real and positive for sufficiently large real
$x$ and satisfies $\phi(P(x))=\phi(x)^{256}$.
Indeed the positive choice of leading coefficient fixes the series
uniquely, so conjugation preserves it. Take a sufficiently late
$D_{8s}$ in a forward invariant neighborhood of infinity on which
the series converges. Taking positive $256^j$-th roots of
$\phi(D_{8(s+j)})$ and passing to the limit gives
$`\phi(D_{8s})=\alpha^{256^s}>1`$. If this were algebraic, the theorem
would make it a root of unity.

[Lean](../../lean/OddGreedy/PowerTargets.lean) checks the letter
constants, the first cancellations, the integer growth estimate
$`(16M_i)^7\le N_i`$ and the final parity step. Run
`lean lean/OddGreedy/PowerTargets.lean` from the root.
The real estimates, correspondence with greedy steps, use of
external results and construction of perturbed orbits are written
arguments. No conclusion on priority is intended. The unresolved
question is whether a transcendental base meets the strict bound
of Theorem 2.
