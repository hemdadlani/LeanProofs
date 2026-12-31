# Nine binary digits and a simultaneous agreement bound

[Defect patterns](ThresholdTwo.md) · [Agreement at 11](ElevenAgreement.md) · [Exact case](ProductRuns.md#22-the-prime-2) · [Binary check](../../experiments/OddGreedy/binaryAgreement.cjs)

Use the [checkpoint rotation](ThresholdTwo.md#statement). The states
are positive integers coprime to 286, with

```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad
a_i m_{i+1}=m_i(m_i+a_{i+1})+d_i,\qquad |d_i|\le2.
```

The letters repeat modulo eight. We compare runs made of complete
aligned blocks. In each block the four pairs of consecutive defects
are constant within each pair. The four common values are
$(0,0,0,0)$ for $A$, $(-2,2,0,0)$ for $B$ and $(0,2,0,0)$ for $C$.

## Binary agreement

**Theorem.** Compare $t\ge1$ consecutive blocks of two runs. Denote
their phase-0 entries by $x_j,x'_j$ for $0\le j\lt t$. Then

```math
\bigl(x_j\equiv x'_j\pmod{512}\text{ for }0\le j\lt t\bigr)
\quad\Longleftrightarrow\quad
x_0\equiv x'_0\pmod{2^{10t+1}}.
```

The defects need not be fixed in advance. Both the exponent and
the observation width are sharp. With eight observed bits instead,
arbitrarily many matches are possible with just eight initial bits
of agreement, even if all defects are zero.

Consequently the phase-0 residues modulo 512 cannot be eventually
periodic on an infinite run. Two entries one period apart in such a
tail would be equal as integers by the theorem for all $t$. The
[phase-5 bound](ThresholdTwo.md#what-a-fixed-start-determines)
ensures strict growth on the tail.

### Reading a pair

At even phase $i$, put $a=a_i$, $b=a_{i+1}=2^k$, $c=a_{i+2}$.
For input $u$, intermediate value $v$, output $y$ and common defect
$d$, the equations are

```math
av=u(u+b)+d,\qquad by=v(v+c)+d.
```

To test for an odd output at 2, try the odd residues $u$ modulo $b$.
The first numerator is determined modulo $2b$ since changing $u$ by
$b$ changes it by a multiple of $2b$. Divide by the odd $a$ in that
modulus and require $v(v+c)+d\equiv b\pmod{2b}$. This gives

| Phase | Defect | Allowed inputs modulo the indicated divisor |
| --- | --- | --- |
| 0 or 6 | 0 | 7, 9 modulo 16 |
| 0 | $-2$ | 1, 15 modulo 16 |
| 2 or 4 | 0 | 1, 7 modulo 8 |
| 2 | 2 | 3, 5 modulo 8 |

For two inputs in the same row agreeing modulo 4, their residues
modulo $b$ agree by the table. In the difference identities

```math
a(v-v')=(u-u')(u+u'+b),\qquad
b(y-y')=(v-v')(v+v'+c),
```

the last factors have 2-adic valuations one and zero, respectively.
The pair therefore loses exactly $k-1$ digits of agreement. We count
an identical pair of inputs as agreeing to infinite precision.

Each allowed input class maps onto all odd outputs at 2. Indeed,
for $h\ge1$ its $2^{h-1}$ refinements modulo $2^{h+k-1}$ map to
distinct odd residues modulo $2^h$ by the difference calculation.
This accounts for every odd target and allows arbitrary backward
lifting through specified classes, at any finite precision.

### Reading a block

The losses at phases $0,2,4,6$ are $3,2,2,3$. Nine matching input
bits force the same first defect by the table at phase 0, leaving
six matching bits at phase 2. These force the second defect and
therefore the whole block. Four matching bits remain at phase 4,
then two at phase 6. These last two suffice because the defect there
is zero and the two allowed classes are distinct modulo 4. Thus the
inputs actually match modulo 16 at phase 6. The full block loses
exactly ten bits and the outputs are odd. In particular the original
inputs agreed in at least eleven bits. Induction over the blocks
gives both directions of the theorem.

Each block permits $2^4=16$ choices of its four input classes.
For any fixed word of $t$ blocks, each sequence of these choices
gives precisely one initial class modulo $2^{10t+1}$ by backward
lifting and exact loss. Every odd final output is possible locally.
In particular, prescribing final outputs differing modulo 4 gives
initial difference of valuation exactly $10t+1$.

To see why eight bits fail, use only $A$ blocks. At phase 6 of the
first block replace an allowed input $u$ by $-16-u$ locally at 2.
The two inputs differ by twice an odd number and give the same
phase-7 value. Lift them backwards through the same first three
classes. Their phase-0 difference has valuation $1+3+2+2=8$.
All later blocks agree locally, for any desired finite length.
The [integer construction](ThresholdTwo.md#returning-to-positive-integers)
transfers both sharpness examples to arbitrarily large positive
integer starts. Use only $A$ blocks for both, choose the binary
data just described and impose the independent conditions at 11
and 13, retaining enough precision to preserve the first differing bit.
No two distinct integer trajectories are claimed to coalesce.

## Three observations of one integer

For each of $t\ge2$ consecutive blocks, observe

* the preceding phase-5 entry modulo 169,
* the preceding phase-7 entry modulo $11^5$,
* the current phase-0 entry modulo 512.

Assume a preceding block and at least two further complete blocks
after the observed ones. Write $z,z'$ for the first preceding
phase-7 entries. If all $t$ triples match, then

```math
z\equiv z'\pmod{2^{10t+5}\,11^{t+3}\,13^{2t}}.
```

**Proof.** From phase 7 to phase 0 the defect is zero and the
difference is multiplied by $(z+z'+13)/16$. The numerator is odd,
giving four more binary digits at phase 7. At 11 apply the
[sharp agreement theorem](ElevenAgreement.md#statement) with
$n=t-1$. At 13 the [phase-5 agreement lemma](ThresholdTwo.md#what-a-fixed-start-determines)
gives $2t$ digits. The steps at phases 5 and 6 preserve exactly
this precision since both divisors and both difference factors are
units at 13 by that same table. Multiplying the three prime powers
proves the congruence.

**Simultaneous sharpness.** All three valuations can equal the
displayed exponents on the same pair of finite integer runs, with
arbitrarily long continuations. Start with the
[sharp examples at 11](ElevenAgreement.md#sharpness-on-finite-runs)
for $n=t-1$. These use identical defect words in the two runs,
including a preceding $A$, and give valuation $t+3$ at phase 7.
Choose the continuations to use regular $A$ blocks.

At 2 prescribe the same four classes per observed block in the two
runs. For the next block choose opposite input classes modulo 4 at
phase 0, with the same defect. Lift backwards through the observed
blocks and the preceding $A$. The first phase-0 difference now has
valuation $10t+1$, giving $10t+5$ at phase 7.

At 13 each block has four phase-5 entry classes modulo 169,
representing two distinct residues modulo 13. Each class reaches
every prescribed unit output at finite precision. Indeed all eight
derivative factors are units, so the two-digit loss on differences
maps the $13^h$ lifts modulo $13^{h+2}$ bijectively to all outputs
modulo $13^h$. Here the eight input unit tests are unchanged on the
class and the last output is allowed to be zero in this count.
Choose the same class for the first $t$ windows and different residues
modulo 13 for the next window. Lift backwards, including the
preceding $A$ by the [simple-root construction](ThresholdTwo.md#simple-roots-at-13-and-11).
The first phase-5 difference has valuation $2t$, preserved up to
phase 7.

Finally combine the three local starts separately for each run by the
Chinese remainder theorem. Retain one more digit than each required
valuation, plus the total number of digits lost to divisions in the
whole finite construction. This preserves the observations, the first
differing digits and all unit conditions. Large positive representatives
give actual integer runs. The starts may depend on the length. $\square$

## Checks and scope

Run `node experiments/OddGreedy/binaryAgreement.cjs` for the
[finite check](../../experiments/OddGreedy/binaryAgreement.cjs).
It enumerates the pair table, the 48 distinct nine-bit entries,
the 24 eight-bit entries and all eight refinements per class for
four output bits. It also replays four pairs of explicit integer runs
for $t=2,3,4,5$, one for each value of $t-1$ modulo four. Keeping
286 times the product of the remaining divisors at each step checks
every division and unit condition, all observed triples and the three
exact initial valuations. These are finite examples.

[Lean](../../lean/OddGreedy/BinaryAgreement.lean) checks the pair
table by finite reduction and the agreement induction for finite
valuations, given the ten-bit loss on matching blocks. The derivation
of the loss, backward lifting and simultaneous sharpness are written
arguments. Identical inputs already satisfy the congruences.
Only block $A$ describes exact repetition of the original word. The
congruences leave open whether one starting integer can continue forever.
