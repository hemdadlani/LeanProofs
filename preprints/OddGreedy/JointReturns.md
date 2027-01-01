# Simultaneous returns with different gaps at the three primes

Use [exact runs](FixedGap.md) with start $u=m_0$ and
$X_j=m_{8j}$. Fix $N\ge2$ and require $N+3$ complete blocks
starting at block zero. For each $p=2,11,13$ fix a nonempty list
of pairs $1\le i\lt j\le N$. Prescribe nonnegative integer bounds

```math
v_p(X_j-X_i)\ge t_{p,i,j},\qquad
T_p=\max_{i,j}t_{p,i,j},\qquad Q=\prod_p p^{T_p}.
```

The pairs need not be the same at different primes. Let $U$ be
the least start satisfying the bounds.

**Theorem.** As $Q$ tends to infinity,

```math
\log U=(1+o(1))\log Q.
```

The admissible starts occupy at most a bounded number of residue
classes modulo $Q$ and contain a complete progression of positive
integers of modulus at most $CQ$. Thus their count up to $Z$ is
$\asymp Z/Q$ for $Z\ge CQ$, increasing $C$ if necessary. All
constants and the error term may depend on the fixed lists and $N$.

The cost therefore adds across primes but uses only the largest
requirement at each prime. This concerns divisibility at fixed
positions. It requires no further integer blocks to witness the
individual local agreements.

## A bounded number of classes

Let $P$ be the block map and $F=P^j-P^i$ for a listed pair,
using iteration. Then $F(u)=X_j-X_i>0$. Each limit $\alpha$
in $\mathbb Z_p$ of starts along which $v_p(F(u))$ tends to
infinity is a simple algebraic root of $F$. Indeed, the
[simple-root argument](FixedGap.md#why-the-limiting-roots-are-simple)
applies separately at $p$ with offset $i$ and gap $j-i$.
The continuing rows through block $j$ give negative valuation
for the derivative of $P^{j-i}$ at $P^i(\alpha)$. A critical
point before block $i$ would give a rational strictly increasing
negative tail in normalized coordinates, incompatible with a return.

Near each such root, factoring off the simple zero gives

```math
v_p(u-\alpha)\ge v_p(F(u))-c
```

with a fixed nonnegative integer $c$. These finitely many
neighborhoods cover every admissible start with sufficiently
large valuation, by compactness. Thus $v_p(F(u))\ge T_p$
restricts $u$ to a bounded number of classes modulo $p^{T_p}$,
also for bounded $T_p$. Use a maximizing pair at each prime and
combine the classes by the Chinese remainder theorem.

## The least start

Suppose $Q>u^{1+\varepsilon}$ along a sequence with $Q$ unbounded,
for fixed $\varepsilon>0$. Pass to a subsequence with $Q$ tending
to infinity, fixed maximizing pairs and each $T_p$ either constant
or tending to infinity. Necessarily $u$ tends to infinity since
each fixed start gives only finitely many nonzero differences.
Pass to convergent subsequences at the primes with growing bounds,
whose set we denote by $S$. The preceding factorization gives

```math
u\prod_{p\in S}|u-\alpha_p|_p\ll u/Q\le u^{-\varepsilon}.
```

Apply the [Subspace Theorem, Theorem 11.1.2 in Evertse's notes](https://www.math.leidenuniv.nl/~evertse/Padicsubspace.pdf#page=2)
to $(u,1)$ with coordinate forms at infinity and
$x-\alpha_p y,y$ at each $p\in S$, with exponent $\varepsilon/2$.
Finitely many proper rational subspaces cannot contain infinitely
many such vectors. This proves the lower estimate.

For the upper estimate choose a [periodic local orbit](FixedGap.md#matching-construction)
at each prime whose period divides every listed gap there.
Constant rows suffice. Write $\beta_p$ for its block-zero entry and
$\lambda_p=10,2,2$ respectively. Prescribe

```math
u\equiv\beta_p\pmod{p^{T_p+1+\lambda_p(N+3)}}.
```

Each block consumes $\lambda_p$ digits, so the run remains on
the chosen rows throughout the required blocks. Integrality and
the unit conditions follow at all three primes as in the linked
construction. At both positions of each listed pair the entries
agree with the same local value to at least $T_p$ digits.
These congruences give a progression of modulus $CQ$ with
$C=\prod_p p^{1+\lambda_p(N+3)}$. Its first positive member
gives the upper estimate. Counting the progression and the
bounded number of classes proves the count. $\square$

## Which local periods can occur together?

Suppose all bounds tend to infinity. At a single prime use the
[local label word](ReturnPairs.md#applying-the-count), extended
locally as there. A bound $t=t_{p,i,j}\ge1$ gives a segment
starting at $i$ of length $j-i+\lfloor(t-1)/\lambda_p\rfloor$
with period $j-i$.

For fixed prescribed least periods on these segments, the same
estimates hold exactly when, at each prime, all prescriptions
coincide with a single divisor of the gcd of its listed gaps.
Otherwise the conditions are eventually impossible.

Indeed extend each segment in both directions by repeating its
period. Every two segments at this prime eventually overlap for
at least the least common multiple of their gaps, since the starts
are fixed. Their periodic extensions therefore agree everywhere.
The common least period divides every gap by division with
remainder. A shorter period on a segment of at least twice its gap
would give that shorter period on the extension by comparison over
a whole gap. Conversely, for any such divisor $d$, prescribe one
continuing row at multiples of $d$ and a distinct row elsewhere.
The resulting word has least period $d$, including $d=1$. The
progression above supplies enough digits to follow these labels
through the entire specified local segments, independently at each
prime.

[Lean](../../lean/OddGreedy/ReturnPairs.lean) checks that agreement
over a common period propagates along the forward tail. The other
period arguments, the construction and the asymptotic estimates
are written. The lower bound has no effective cutoff. Neither the
class count nor the least-start estimate is uniform for growing
lists or positions. Infinite continuation remains open.
