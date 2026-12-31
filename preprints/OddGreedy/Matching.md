# How often can a triple word recur below a height bound?

Use the [three observations](BinaryAgreement.md#three-observations-of-one-integer)
on aligned runs of blocks $A,B,C$. A word consists of $t\ge2$ successive
triples of residues at phases 5, 7 and 0 modulo $169,11^5,512$
respectively, with phases 5 and 7 taken from the preceding block.
Require a complete preceding block and two complete blocks after
the observed blocks.

**Bound.** For a fixed word, its initial phase-5 values $w$ occupy
at most four residue classes modulo

```math
H_t=2^{10t+7}11^{t+4}13^{2t}.
```

Thus on a strictly increasing tail of a single run, a word occurs at
most $4\lceil X/H_t\rceil$ times with $w\le X$, for $X\gt0$.
In particular five occurrences, even overlapping, force the last
phase-5 value to exceed $H_t$. The [growth argument](ThresholdTwo.md#what-a-fixed-start-determines)
applies on an infinite run.

**Proof.** Write $u,z$ for the next two values after $w$. The zero
defects give $8u=w(w+11)$ and $11z=u(u+16)$. In particular
$u\equiv-16\pmod{11}$ since $u$ is a unit there. Hence
$w^2\equiv-128\pmod{11}$, leaving at most two choices modulo 11.
Split occurrences by this choice and by $u\bmod4$, also with two
choices since $u$ is odd.

Compare any two occurrences in one part, using primes for the second.
The simultaneous agreement theorem gives
$2^{10t+5}11^{t+3}\mid z-z'$. Now

```math
11(z-z')=(u-u')(u+u'+16),\qquad
8(u-u')=(w-w')(w+w'+11).
```

The first rightmost factor is $2\bmod4$ and $-16\bmod11$.
The second is odd and congruent to $2w\not\equiv0\pmod{11}$.
Consequently $u-u'$ is divisible by $2^{10t+4}11^{t+4}$,
and $w-w'$ by $2^{10t+7}11^{t+4}$. The
[phase-5 agreement lemma](ThresholdTwo.md#what-a-fixed-start-determines)
supplies $13^{2t}\mid w-w'$ directly. This proves the class bound.
Each class contains at most $\lceil X/H_t\rceil$ positive integers
up to $X$. Strict growth makes these values distinct. $\square$

## All four classes can occur

For every $t\ge2$ and every prescribed finite number of further
blocks (at least two), four integer runs can realize the same word
in four distinct classes. Use only $A$ blocks.

At 11 fix a common continuation from the preceding phase 7 using the
[simple-root construction](ThresholdTwo.md#simple-roots-at-13-and-11).
The preceding phases 3 through 6 admit both
$(m_3,m_4,w,u)=(1,10,2,6)$ and $(3,6,9,6)$ modulo 11.
In each case $u(u+16)$ vanishes modulo 11 and all four factors
$2m_i+a_{i+1}$ are units. Thus each choice lifts to the prescribed
$z$ by solving $u(u+16)=11z$. The first window for $A$ lifts
back to the start of the preceding block for either $m_3$.

At 2 fix a common continuation from the first observed phase 0.
By [backward lifting](BinaryAgreement.md#reading-a-pair), either
$u\equiv7$ or $9\pmod{16}$ in the preceding block reaches that
target, and both choices lift through the earlier pairs. They
give distinct $w$ modulo 32 since $8u=w(w+11)$.
At 13 use one common lift for the entire run.

Combine the two independent choices at each of 11 and 2 by the
[integer construction](ThresholdTwo.md#returning-to-positive-integers),
retaining enough digits for all observations and both distinctions.
All triples agree, while the four pairs $(w\bmod11,w\bmod32)$
are distinct and $11\cdot32\mid H_t$. This proves sharpness across
finite runs. It leaves open whether one run can visit all four
classes or continue forever. $\square$
