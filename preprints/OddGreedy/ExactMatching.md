# Spacing of exact matches in a single run

Use the [triple words and padding](Matching.md) with every block of
type $A$, including all intervening blocks. Suppose the same word
of length $t\ge2$ occurs twice, $s>0$ blocks apart, with preceding
phase-7 values $z,z'$ in that order.
Put

```math
M_t=2^{10t+5}11^{2t+3}13^{2t}.
```

Then for some **positive integer** $k$,

```math
z'=z+M_t z^2 k,\qquad
4576 M_t k\equiv2439s\pmod z.
```

In particular, even two occurrences in different phase-5 classes
force $z'>M_t$. If $r$ occurrences have phase-7 values at most
$X$, the first value $z_1$ satisfies
$(M_t z_1)^{2^{r-1}}\le M_t X$. This follows by iterating
$M_t z'>(M_t z)^2$.

## Proof

The [simultaneous agreement argument](BinaryAgreement.md#three-observations-of-one-integer)
gives the displayed exponents at 2 and 13. At 11 every one of
the first $t-1$ windows is regular, since a singular $A$ forces
a following $B$ by the [window table](ElevenAgreement.md#which-digits-can-be-gained).
Thus each window loses exactly two digits. Starting with five
matching digits at the last observation and working backwards
gives $5+2(t-1)$ digits at the first. This proves $M_t\mid z'-z$
even across different runs. The [four-class argument](Matching.md)
therefore also works with phase-5 modulus $44M_t$.

For the additional single-run restriction, start at $m_0=z$ and
rotate the letters to $a_0=16$ at phase 7. Set $x_i=m_i/a_i$.
In the ring of rationals with denominators supported on $2,11,13$,

```math
x_{i+1}=x_i+(a_i/a_{i+1})x_i^2.
```

Consequently $x_i\equiv x_0\pmod{z^2}$ by induction, so
$x_i^2\equiv x_0^2\pmod{z^3}$. Summing over $8s$ steps yields

```math
z'-z\equiv \frac{s z^2}{16}
\left(\frac92+\frac{24}{11}+\frac{24}{13}\right)
=\frac{2439s}{4576}z^2\pmod{z^3}.
```

Clearing denominators gives an ordinary integer congruence since
$z$ is coprime to 286. In particular $z^2\mid z'-z$, and
$\gcd(z,M_t)=1$. Strict increase of $x_i$ gives positivity.
Dividing the cleared congruence by $z^2$ proves the formula.
$\square$

## Verification and limits

Run `node experiments/OddGreedy/exactMatching.cjs` for the
[modular check](../../experiments/OddGreedy/exactMatching.cjs).
It iterates the original recurrence modulo $z^3$ for all
$3\le z\lt500$ coprime to 286 and gaps from 1 through 20.
All 4,180 tests check the cleared congruence. Modular division
does not require the states to be integers along an actual run.
The spacing theorem is a written proof and leaves infinite
continuation open.
