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

This written argument gives a spacing restriction at phase 5, two
steps earlier than the simultaneous bound at phase 7. It does not
exclude an infinite run or establish sharpness of the four classes.
