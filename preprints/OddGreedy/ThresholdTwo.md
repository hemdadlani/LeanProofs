# Three error patterns at the first nonzero threshold

[Real power targets](PowerTargets.md) · [Lean obstruction](../../lean/OddGreedy/ThresholdTwo.lean) · [Finite checks](../../experiments/OddGreedy/thresholdTwo.cjs)

The [power approximation criterion](PowerTargets.md#which-real-bases-could-work)
forces the exact odd greedy recurrence when the limiting upper error
is strictly below two. At two we can describe exactly the possible
**finite** sequences of integer defects. The starting integer may
depend on the sequence.

## Statement

Use the checkpoint rotation of the repeating word. With indices
taken modulo eight for the letters, define

```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad b_i=a_{i+1},
\qquad d_i=a_i m_{i+1}-m_i(m_i+b_i).
```

For $n\ge1$, take positive integers $m_0,\ldots,m_{8n}$ coprime to
286 with $|d_i|\le2$. Each $d_i$ is even by the alternating parity of
the letters. Group the defects into aligned blocks of length eight.

**Theorem.** The possible blocks are

```math
\begin{aligned}
A&=(0,0,0,0,0,0,0,0),\\
B&=(-2,-2,2,2,0,0,0,0),\\
C&=(0,0,2,2,0,0,0,0).
\end{aligned}
```

A nonempty finite word over these three blocks is realizable if and
only if there is no consecutive $CC$ with at least one whole block
before it and at least one whole block after it. Each realizable word
has arbitrarily large starting integers. For instance, there are
$3,9,27,72,198$ words of lengths one through five.

In particular, any prescribed finite word without $CC$ can be
surrounded by exact blocks $A$ on both sides and realized from an
ordinary checkpoint $m_0=205+286z$ with $z\ge0$. Only $A$ describes
the exact recurrence. The other blocks belong to a perturbed problem.

## Why just three blocks?

Write $u=m_i$, $v=m_{i+1}$ at an even phase $i$. Since $8\mid b_i$
and $a_i a_{i+2}=143\equiv-1\pmod8$, the two steps give

```math
a_i v\equiv 1+d_i,\qquad
0\equiv 1+a_{i+2}v+d_{i+1}\equiv -d_i+d_{i+1}\pmod8.
```

Thus $d_i=d_{i+1}$. Write $e_0,e_2,e_4,e_6$ for the four paired
defects in a block. At phase 4 the value $e_4=-2$ would require a
root of $u(u+8)-2$ modulo 13. Its discriminant is $72\equiv7$,
a nonsquare.

For clarity, here is the whole odd-prime test used below. In a window
ending with the first division by $p$, try each nonzero starting value
modulo $p$. For each step before the last, replace $u$ by
$(u(u+b_i)+d_i)/a_i$ in the field and reject zero. At the last step
require the numerator to vanish. This is necessary even though it
does not specify the next quotient.

* Modulo 11 at phases 3 through 6, the pairs $(e_4,e_6)$ passing this
  test are $(-2,-2)$ and $(0,0)$ for each choice of $e_2$. Hence
  $e_4=e_6=0$.
* Modulo 11 at phases 0 through 2, the first two columns below list
  every possibility. If the preceding phase 7 exists, its defect is
  zero. Including that step gives the last column.

| Paired defects $(e_0,e_2)$ | Entry at phase 0 modulo 11 | Previous phase 7 modulo 11 |
| --- | --- | --- |
| $(0,0)$ | 7, 10 | 4, 5 |
| $(-2,2)$ | 6 | 2, 7 |
| $(0,2)$ | 2, 4 | 10 |

The [enumeration](../../experiments/OddGreedy/thresholdTwo.cjs)
uses at most ten starting residues for each of these 11-tests.

## The obstruction between blocks

Consider a $C$ with a preceding phase 7. Its incoming phase-7 value
must be $x=10+11j$. Let $F(j)$ be the outgoing phase-7 value, using
the eight steps at phases $7,0,1,2,3,4,5,6$.

We need the reduction of this polynomial at 11. All coefficients below
are taken in the 11-adic integers. The first step gives

```math
m_0=(10+11j)(23+11j)/16=(230+121(3j+j^2))/16,
```

where indices now denote phases in this block. The next two divisions
are by units. After the division at phase 2 we have
$m_3=2+11P(j)$ for an integral polynomial $P$ of degree at most two
modulo 11. Indeed the first three outputs are constant modulo 121,
their terms beyond degree two vanish modulo $11^3$, and the phase-2
numerator at $j=0$ is 22 modulo 121. The next three divisions are by
units. The numerator at phase 6 vanishes modulo 11 for $m_3=2$.
Thus $F$ is integral with degree at most two modulo 11. This follows
by expanding the numerator at 2 and dividing by 11.

Evaluation at $j=0,1,2$ gives $1,7,5$ modulo 11. Hence

```math
F(j)\equiv 1-j+7j^2\pmod{11}.
```

The only way to enter another $C$ is $j\equiv4\pmod{11}$. Here
$F'(4)\equiv0\pmod{11}$, so $F(j)\equiv F(4)\equiv43\pmod{121}$.
The latter value can be computed starting at $x=54$ modulo $11^4$,
dropping one digit at each division by 11. Thus the next input has
second digit 3 and its output is $F(3)\equiv6\pmod{11}$. This
residue starts none of the three blocks in the last column above.
This proves the necessity of the restriction.

## Constructing every permitted finite word

Construct the trajectory backwards separately at 2, 11 and 13.
Only finite precision is needed. We use the elementary lifting rule
that a simple root of a polynomial modulo $p$ lifts to a root in
the $p$-adic integers. Given a root modulo $p^k$, adding $t p^k$
changes the next digit by $t$ times the derivative modulo $p$, so
one can choose that digit successively.

### At 2

In one pair of steps let the common defect be $d$ and prescribe any
odd output $y$ after both steps. Solve

```math
v(v+a_{i+2})+d=b_i y,\qquad u(u+b_i)=a_i v-d.
```

The first equation has a simple odd root modulo 2 and hence an odd
2-adic root. Reduction modulo 8 gives $a_i v-d\equiv1\pmod8$ by
the same calculation as above. Completing the square in the second
equation requires a square root of
$a_i v-d+b_i^2/4\equiv1\pmod8$. Such an odd root exists. Starting
modulo 8, one can toggle the next digit of the square modulo $2^{k+1}$
by adding $2^{k-1}$ to its root for $k\ge3$. Thus every pair permits
any odd output.

### Simple roots at 13 and 11

For a window ending at a division by $p$, let $G$ be the final
numerator as a polynomial in the entry value. The other divisions are
by units. If the entry residue passes the test above and every factor
$2m_i+b_i$ in the window is nonzero modulo $p$, the derivative of $G$
is a unit. For any prescribed unit output $y$, lift the simple root
of $G(u)-py$. All intermediate values are units by the residue test.

The tables give entry residues with these properties. The first window
in each pair starts in the preceding block. Its steps there have defect
zero for every allowed block.

| Block | Modulo 13, phases 5 through 0 | Modulo 13, phases 1 through 4 | Modulo 11, phases 7 through 2 | Modulo 11, phases 3 through 6 |
| --- | ---: | ---: | ---: | ---: |
| $A$ | 4 | 9 | 5 | 3 |
| $B$ | 3 | 7 | 7 | 2 |
| $C$ | 4 | 11 | See below | See below |

At 13 start the backwards construction with phase 5 of the last
block equal to 4. The remaining exact steps 5 through 7 then give
units. Use the two windows in reverse order for each block, discarding
the extra initial phases before phase 0.

### The branch for C at 11

At 11 the two windows together run from the preceding phase 7 to
the current phase 7. For $A$ and $B$ the table lets us prescribe
any unit output, with entry residue 5 and 7 respectively.

For $C$ the polynomial $F$ has $F(2)\equiv5$ and $F(1)\equiv7$
modulo 11. Both derivatives are units. Hence if the next block is
$A$ or $B$, we can lift to its prescribed entry by solving
$F(j)=y$. The intermediate values are units. Through phase 2 this
follows from the entrance test and $m_3\equiv2$. Through phase 6 it
follows from the same window test at entry 2 and the prescribed unit
output.

There are two endpoint details.

* For a terminal single block one may use phase-7 output 5, which
  gives a unit after the final step. For a terminal pair $CC$ with
  a preceding phase 7, use entry 54 for the pair. The successive
  outputs are 43 modulo 121 and 6 modulo 11, and the final step
  at 6 gives 3 modulo 11. Any preceding block must be $A$ or $B$
  unless it is the very first $C$ of the word.
* If the word begins with $C$, there is no required preceding phase
  7. Use entry 2 at phase 0 for the shorter window through phase 2,
  and entry 2 at phase 3 for the window through phase 6. Both roots
  are simple. Thus this first $C$ can supply any unit output, including
  the input for another $C$.

Equivalently, first set aside a leading $C$ if present. In the
remaining word only a terminal $CC$ is possible. Treat that pair
together if present, then proceed backwards one block at a time and
finally restore any leading $C$. For a leading $A$ or $B$ discard
the auxiliary initial phase 7 as at 13.

### Returning to positive integers

For each prime $p$ the constructed starting residue need only be
retained modulo

```math
p^{1+\sum_{i=0}^{8n-1}v_p(a_i)}.
```

Indeed taking the numerator preserves congruence, and each division
loses at most $v_p(a_i)$ digits. Combine these three congruences by
the Chinese remainder theorem. At each step divisibility holds at all
prime factors of the divisor, and the new integer retains its unit
residues. Taking the start arbitrarily large ensures positivity since
$m_i\ge 16$ implies $m_{i+1}\ge m_i$ here. This proves sufficiency.

If the initial block is $A$, the auxiliary phase 7 at 11 can be chosen
with residue 5 as in the table, giving $m_0\equiv7\pmod{11}$. The
phase-0 division by 13 forces $m_0\equiv10\pmod{13}$. With oddness
these give $m_0\equiv205\pmod{286}$, as claimed. $\square$

## What a fixed start determines

At a fixed input and phase there is at most one admissible next
integer. Two possible defects differ by a multiple of $a_i\ge8$
and by at most four in absolute value.

Start a window at phase 5 of the preceding block, and take steps
$5,6,7,0,1,2,3,4$. The first three defects are zero for every
block. The entry residue modulo 169 determines which block can follow.

| Following block | Phase-5 entries modulo 169 passing the test at 13 |
| --- | --- |
| $A$ | 17, 56, 102, 141 |
| $B$ | 51, 55, 103, 107 |
| $C$ | 76, 82, 160, 167 |

To reproduce the table, start with each residue modulo 169. Require
all eight inputs to be nonzero modulo 13. Divide by units in the
current modulus. At phase 0 require divisibility by 13 and continue
modulo 13. At phase 4 require divisibility again. The
[enumeration](../../experiments/OddGreedy/thresholdTwo.cjs) also
checks that every surviving input at every step has
$2m_i+b_i\not\equiv0\pmod{13}$. Each listed residue has 13 lifts
modulo $13^3$ giving all 13 output residues once each, of which 12
are units. This is a local test and omits the restrictions at 2 and 11.

**Agreement lemma.** Compare two runs with $t\ge1$ such windows
available, spaced eight steps apart. Write $x_j,y_j$ for their
respective phase-5 entries, indexed from zero. Then

```math
\bigl(x_j\equiv y_j\pmod{169}\text{ for }0\le j\lt t\bigr)
\quad\Longleftrightarrow\quad
x_0\equiv y_0\pmod{169^t}.
```

**Proof.** Equal entry residues select the same row and hence the
same defects. The inputs agree modulo 13 before each step because
only one digit is lost before the last division. For corresponding
states $u,v$ and successors $u',v'$ we have

```math
a_i(u'-v')=(u-v)(u+v+b_i).
```

The second factor on the right is a unit at 13 by the table check.
Thus for every $j$ with equal entry residues and every $k\ge0$,
divisibility of $x_j-y_j$ by $13^{k+2}$ is equivalent to divisibility
of $x_{j+1}-y_{j+1}$ by $13^k$. This proves the claim by induction
and includes coincident inputs. It extends the
[exact agreement argument](ProductRuns.md#21-odd-primes) to runs
whose defects need not be fixed in advance. $\square$

Consequently the phase-5 residues modulo 169 of an infinite run
cannot be eventually periodic. Two positions one period apart in
such a tail would have equal integer entries by the lemma for all
$t$. Yet every listed positive entry is at least 17, and from there
$m_i(m_i+b_i)-2>a_i m_i$ ensures strict growth. A periodic sequence
of defect letters, including the exact sequence of $A$ blocks, is
still possible as far as this test is concerned.

## Checks and scope

The two endpoints really differ from an interior pair. The
[exact modular replay](../../experiments/OddGreedy/thresholdTwo.cjs)
checks these examples using the product of the remaining divisors
times 286 as the working modulus.

| Defects | Starting integer | Final residue modulo 286 |
| --- | ---: | ---: |
| $ACC$ | 3619173059637306172095202313 | 69 |
| $CCA$ | 4530774634295467266413691945 | 61 |

Run `node experiments/OddGreedy/thresholdTwo.cjs` for the tables, simple
roots and examples. Run `lean lean/OddGreedy/ThresholdTwo.lean` for the
[formal obstruction](../../lean/OddGreedy/ThresholdTwo.lean).
The theorem `noCC` starts from the actual equations for two $C$ returns
and the start of a following allowed block. It includes the incoming
phase 7. The alphabet reduction and proof of finite realization are
written arguments.

For the real error $e_i$ in [Theorem 2](PowerTargets.md#which-real-bases-could-work),
bounded error gives $e_i=d_i+o(1)$. Hence $\limsup |e_i|\le2$ forces
the displayed defect bounds eventually. On such a tail only the
three blocks can occur, with no consecutive $C$ after the initial
boundary. This does not construct an infinite integer trajectory.
In particular the exact word consisting entirely of $A$ survives
every finite test here, with potentially different starts.
