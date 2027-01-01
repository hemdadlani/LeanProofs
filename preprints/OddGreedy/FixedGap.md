# The least start for two matches at a fixed gap

Use the [exact recurrence](BinaryAgreement.md#binary-agreement) with
all defects zero, including between observations. Its letters, in
order from phase zero, are

```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad
m_{i+1}=m_i(m_i+a_{i+1})/a_i
```

with periodic subscripts on the letters. Require positive integer
states coprime to 286. At block $j\ge1$ observe the triple

```math
(m_{8j-3}\bmod169,\ m_{8j-1}\bmod11^5,\ m_{8j}\bmod512).
```

Fix integers $h,s\ge1$. Let $U_{h,s}(t)$ be the least initial
$m_0$ for which the words of length $t$ starting at blocks $h$ and
$h+s$ agree. Blocks start at zero. Require
$N=h+s+t+2$ complete blocks, including the
[usual padding](Matching.md). Overlap is allowed.

**Theorem.** With $R=2^{10}11^2 13^2=20939776$,

```math
\lim_{t\to\infty}\frac{\log U_{h,s}(t)}{t}=\log R.
```

The spacing bound in [ExactMatching](ExactMatching.md) concerns
the later value. Here we bound the integer **before** both words.
The rate is unchanged if the segment of $s+t$ observed triples
must have least period $s$.
The proof uses the $p$-adic Subspace Theorem. The lower estimate
has no explicit cutoff and fixes both the offset and the gap.

## A polynomial that is small at three primes

Let $P$ be the eight-step polynomial from phase zero to phase zero.
Superscripts on maps denote iteration. Set

```math
Q=P^h,\qquad F=(P^s-\mathrm{id})\circ Q,\qquad u=m_0,\qquad X=Q(u).
```

Write $z,z'$ for the two phase-7 values immediately preceding
the observed words. For $t\ge2$ the exact spacing result gives
$M_t\mid z'-z$, where $M_t=2^{10t+5}11^{2t+3}13^{2t}$. Since

```math
16F(u)=(z'-z)(z'+z+13),
```

we have $R^t\mid F(u)$ in the integers. Also $F(u)>0$ since
the normalized states $m_i/a_i$ increase strictly.
Thus starts for unbounded lengths must tend to infinity.

## Why the limiting roots are simple

Take any sequence of such matches with $t\to\infty$.
By compactness pass to a subsequence with $u\to\alpha_p$ in
$\mathbb Z_p$ simultaneously for $p=2,11,13$. Each $\alpha_p$
is algebraic since $F(\alpha_p)=0$ and $F$ is a nonzero
polynomial over $\mathbb Q$.

For every block from $h$ through $h+s-1$, the phase-zero value
is in a [continuing row](ProductRuns.md#21-odd-primes). Indeed
the preceding transition and the first three steps force residue
7 at 11, and the first step forces residue 10 at 13. The same
holds at the next block. In particular every numerator
$2m_i+a_{i+1}$ of a step derivative is a unit at 11 and 13.
At 2 exactly the four even phases contribute one digit each
to the numerator, against fourteen in the denominators.
Consequently

```math
v_p((P^s)'(X))=-s\lambda_p,\qquad
(\lambda_2,\lambda_{11},\lambda_{13})=(10,2,2).
```

The valuations persist at $Q(\alpha_p)$ by continuity, so
$(P^s)'(Q(\alpha_p))\ne1$.

We also need $Q'(\alpha_p)\ne0$, including for an initial block
without a predecessor. In normalized coordinates each step is
$x\mapsto x+c_i x^2$ with $c_i=a_i/a_{i+1}\in(1/2,2)$.
A vanishing derivative would send the state at that step to
the rational critical value $-1/(4c_i)$. From there all states
are rational. In the real ordering they stay in $(-1/2,0)$
and increase strictly, so they cannot return to the same
normalized value after $s$ blocks. This contradicts
$P^s(Q(\alpha_p))=Q(\alpha_p)$. The chain rule now gives
$F'(\alpha_p)\ne0$.

## Lower bound

Fix $\varepsilon>0$. Suppose there are matches of unbounded
length with $R^t>u^{1+\varepsilon}$ and take the subsequence above.
Factoring off the simple root at each prime yields

```math
\prod_{p=2,11,13}|u-\alpha_p|_p
\ \ll\ \prod_{p=2,11,13}|F(u)|_p\ \le R^{-t}.
```

Apply the $p$-adic Subspace Theorem
([J.-H. Evertse, Notes on Diophantine Approximation, Theorem 11.1.2](https://pub.math.leidenuniv.nl/~evertsejh/Padicsubspace.pdf#page=2)).
Use the independent forms $X_1,X_2$ at infinity and
$X_1-\alpha_p X_2,X_2$ at each finite place. At $(u,1)$
the product over the four places is at most a constant times
$u R^{-t}$, hence at most $u^{-\varepsilon/2}$ for large $u$.
The theorem confines the vectors to finitely many proper
rational subspaces of $\mathbb Q^2$. Each contains at most
one vector $(u,1)$, a contradiction. Thus eventually
$U_{h,s}(t)\ge R^{t/(1+\varepsilon)}$.

## Matching construction

At each prime take one continuing branch of the
[local period maps](ProductRuns.md#2-computing-one-period).
For example take rows 73 modulo 2048, 29 modulo 1331 and 114
modulo 2197 at 2, 11 and 13 respectively. On each row $P$ maps
bijectively onto the full starting ball of residue 1, 7 or 10
modulo the corresponding prime. The finite lifting counts give
this bijection by passage to compatible residues. Its inverse
maps that ball into itself and gains $\lambda_p$ digits.
It therefore has a fixed point $\beta_p$ there. We can also
prescribe an $s$-periodic list of rows at each prime. In that
case take the fixed point of the composition of the $s$ inverse
branches, with the branch for block zero outermost. Under $P$
it follows those rows in order and returns after $s$ blocks.

Use the Chinese remainder theorem to choose $1\le u\le286R^N$
agreeing with each $\beta_p$ to $1+\lambda_p N$ digits.
At the start of block $j$ there remain at least
$1+\lambda_p(N-j)$ digits of agreement. This follows by the
exact loss on the branch. For $j\lt N$ there are enough digits
to stay in the specified row, so every intermediate state
is locally integral and a unit at all three primes. Since
these primes account for all denominators, the run consists
of positive integers coprime to 286.

The last observed block has index $N-3$. Its phase-zero
entry still has at least 31 matching binary digits. At the
start of each preceding block used for a phase-5 or phase-7
observation there are at least nine digits at each odd prime.
At most two are lost inside the block. Thus each of the
three residues follows the local orbit with period $s$.

For least period $s$, at 2 prescribe row 73 at indices congruent
to $h$ modulo $s$ and row 265 at all other indices. Their residues
modulo 512 differ, so the first observation cannot agree with any
of its next $s-1$ successors. Use constant rows at 11 and 13.
This gives $U_{h,s}(t)\le286R^{h+s+2}R^t$, proving the limit
as $\varepsilon$ tends to zero. $\square$

## Checking the construction

Run `node experiments/OddGreedy/fixedGap.cjs`. The
[script](../../experiments/OddGreedy/fixedGap.cjs) lifts each
cycle one digit at a time and combines the local starts. It then
replays the original recurrence with enough precision to divide by
every letter, checking the units and the observed period directly.
The 21 examples use $(h,s)=(1,1),(1,2),(3,5)$ and
$t=2,3,4,8,16,32,64$. They verify witnesses for the upper bound.
They do not compute the least starts.

## Consequence and scope

In a hypothetical infinite exact run let $t_j$ be the length
of agreement between blocks $j$ and $j+s$ for a fixed $s$.
Each length is finite since the positive integer $F(u)$ for a
fixed start cannot be divisible by arbitrarily high powers of $R$.
In fact $t_j=o(\log m_{8j})$. For each fixed $h\ge1$,
restart the run at block $j-h$. Along any subsequence with
$t_j\to\infty$ the theorem gives

```math
\limsup\frac{t_j}{\log m_{8j}}\le\frac{256^{-h}}{\log R},
```

since $P^h$ has degree $256^h$ and positive leading coefficient.
The entries grow without bound by the normalized recurrence.
Bounded lengths give zero in the limit, and $h$ is arbitrary.
This written result leaves unbounded gaps and infinite
continuation open. It has no Lean formalization.
The [varying-gap estimate](MovingGap.md) counts exceptional
returns from one position across all later gaps.
