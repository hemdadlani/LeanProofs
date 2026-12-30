# Sharp agreement at 11 with defects of size two

[Three error patterns](ThresholdTwo.md) · [Exact recurrence](ProductRuns.md) · [Finite check](../../experiments/OddGreedy/elevenAgreement.cjs)

For the exact recurrence, [regular windows](ProductRuns.md#21-odd-primes)
lose two digits of agreement at 11 per period. Allowing defects of
absolute value at most two introduces a new phenomenon. Two inputs
can **gain** a digit over a period. We show that subsequent periods
compensate for every such gain.

## Statement

Use the [checkpoint rotation and blocks](ThresholdTwo.md#statement)
$A,B,C$. Thus the states are positive integers coprime to 286,

```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad
a_i m_{i+1}=m_i(m_i+a_{i+1})+d_i,\qquad |d_i|\le2,
```

with periodic letters. A window takes the steps $7,0,1,2,3,4,5,6$
and is named for the block containing its phase 0. It starts at phase
7 of the preceding block, whose last defect is always zero.

**Theorem.** Let $n\ge1$. Compare two runs made of complete aligned
blocks with at least $n+3$ consecutive windows each, writing
$x_j,y_j$ for the successive
phase-7 entries starting at $j=0$. If

```math
x_j\equiv y_j\pmod{11^5}\qquad(0\le j\le n),
```

then $x_0\equiv y_0\pmod{11^{n+4}}$. The exponent is sharp for every
$n$ on arbitrarily long finite runs. If only four digits are observed,
arbitrarily many matches can occur with just four digits of initial
agreement.

In particular, the phase-7 residues modulo $11^5$ in an infinite run
cannot be eventually periodic. Otherwise two positions one period
apart in the periodic tail have equal integer entries by the theorem
for all $n$. The [phase-5 table](ThresholdTwo.md#what-a-fixed-start-determines)
gives strict growth on this tail. This conclusion concerns residues,
and leaves open a periodic sequence of defects.

## Which digits can be gained?

Write $v=v_{11}$. The [finite check](../../experiments/OddGreedy/elevenAgreement.cjs)
tests each entry modulo 121, requiring eight unit inputs and divisibility
at phases 2 and 6. At each division by 11 it drops a digit. The output
unit condition is still to be imposed. A singular phase is one where
$2m_i+a_{i+1}$ vanishes modulo 11.

| Block | Entry modulo 121 | Singular phase |
| --- | --- | --- |
| $A$ | 16, 27, 37, 48, 60, 71, 81, 92 | None |
| $A$ | 4, 104 | 3 |
| $B$ | 2, 18, 24, 84, 90, 106, 112, 117 | None |
| $C$ | $10+11j$ for $0\le j\le10$ | 7 |

Thus even the first digit identifies the block. For $C$ the
singular factor has valuation one unless $j=4$. That exception
forces another $C$ with no possible following window by the
[consecutive-block obstruction](ThresholdTwo.md#the-obstruction-between-blocks).
It is therefore absent from the windows compared in the theorem.

Write $A_r$ for a window of type $A$ with $r=v(2m_3+13)$, using
phases within that block. For $r\ge1$ the next value satisfies

```math
m_4=\frac{(2m_3+13)^2-169}{32}
\equiv-\frac{169}{32}\pmod{11^{2r}}.
```

Starting at this fixed residue and dropping a digit at each division
by 11 gives the following implications. Each next block is determined
by its first digit using the table.

* For $r\ge1$ the next phase-7 entry is 7 modulo 11, forcing $B$.
* For $r\ge3$ the entry after that $B$ is 367 modulo $11^3$,
  forcing $A$. In this second $A$ the factor $2m_3+13$ is 66
  modulo 121. Thus it is $A_1$ and is followed by $B$.
* For $r\ge4$ the output of the fourth window is zero modulo 11,
  impossible for a unit run. The eight digits at phase 4 suffice
  because only seven divisions by 11 remain through that output.

This explains the three extra windows in the theorem. For each of
the first $n$ windows, all three potential successors are available.

## Exact rule for agreement

Let $\ell$ equal two minus the sum of valuations of the eight
factors $2m_i+a_{i+1}$ in a window. The possibilities are

```math
\begin{array}{c|rrrrrr}
 &A_0&B&C&A_1&A_2&A_3\\ \hline
\ell &2&2&1&1&0&-1
\end{array}
```

When the inputs agree to five digits they choose the same defects.
For corresponding states $u,w$ and successors $u',w'$,

```math
a_i(u'-w')=(u-w)(u+w+a_{i+1}).
```

Before either singular phase the inputs still agree to at least
four digits, since at most one division by 11 has occurred. Thus
$v(u+w+a_{i+1})=v(2u+a_{i+1})$ there, as the latter is at most
three. At every other phase the factor is a unit since the inputs
still agree modulo 11. Consequently

```math
v(x_{j+1}-y_{j+1})=v(x_j-y_j)-\ell_j
```

for $0\le j\lt n$ whenever $v(x_j-y_j)\ge5$, including equal inputs
with $v(0)=\infty$.

Define $S_0=0$, $S_j=\sum_{i=0}^{j-1}\ell_i$ from the first run.
Induction gives the exact equivalence

```math
\bigl(x_j\equiv y_j\pmod{11^5}\text{ for }0\le j\le n\bigr)
\quad\Longleftrightarrow\quad
v(x_0-y_0)\ge5+\max_{0\le j\le n} S_j.
```

Group the windows from the left. Take each $A_0,B,C$ alone and
group each remaining $A$ with its forced successors. The possible
groups of losses are

```math
(2),\qquad (1),\qquad (1,2),\qquad (0,2),\qquad (-1,2,1,2).
```

Each complete group contributes at least its length. On an incomplete
last group of length $k$, the maximum partial sum, including the
empty sum, is at least $k-1$. Hence $\max_{0\le j\le n} S_j\ge n-1$,
proving the stated implication.

## Sharpness on finite runs

We first work locally at 11. In a regular $A_0$ entry class modulo
121, any prescribed unit output is attainable. Indeed the two
four-step windows have simple roots as in the
[lifting argument](ThresholdTwo.md#simple-roots-at-13-and-11).
Differences of inputs in one such class lose exactly two digits,
by the difference identity above. Two digits initially suffice here
because all factors are units.

Consider the four windows $A_3 B A_1 B$ with initial entry
$137318\bmod11^5$. For the representative 137318, the first
$2m_3+13$ is $5\cdot11^3$ modulo $11^4$. The four output residues
modulo 11 are $7,4,7,5$, and the initial residue is 5. The
[checker](../../experiments/OddGreedy/elevenAgreement.cjs) verifies
these data. For every entry in this class the four windows are
valid locally. In fact the successive guaranteed precisions relative
to the representative are $5,6,4,3,1$ digits. The third window is
$A_1$, where four input digits leave three at phase 3, enough to
preserve its singular valuation one. The fourth is regular. At
each step the agreement guarantees divisibility and unit outputs.

It follows that the four-window map takes this class onto the whole
class $5\bmod11$ and loses exactly four digits on differences. For
each $h\ge1$, its $11^{h-1}$ inputs modulo $11^{h+4}$ have distinct
outputs modulo $11^h$ by that exact loss. This realizes every target
to every finite precision, or equivalently every 11-adic target by
compatible lifting. Since both ends have residue 5, the four windows
can be repeated arbitrarily often.

Write $n=4k+r$, $1\le r\le4$. Use $k+1$ copies of these four windows.
For $r=4$ prepend one $C$ with entry $10+11j$, $j\equiv2\pmod{11}$.
This branch [lifts to any target congruent to 5](ThresholdTwo.md#the-branch-for-c-at-11)
and loses exactly one digit. The displayed losses give
$\max_{0\le j\le n}S_j=n-1$ in each case.

Choose two outputs of the last group, both 5 modulo 11, with
difference of valuation $\min(r,3)$. They may have arbitrarily long
continuations. For valuation one use the regular entries 16 and 27
modulo 121. For valuation two use entry 16 on both sides, prescribing
next entries 4 and 5 modulo 11 via the regular classes 37 and 16.
For valuation three use entry 16 on both sides, prescribing next
entries 16 and 27 modulo 121. All these regular classes allow further
$A_0$ windows. Lifting backwards gives initial difference valuation
$4(k+1)+\min(r,3)$ plus one if $r=4$, exactly $n+4$. Thus the
required observations match and no extra initial digit is forced.

Finally, start in the class 137318 modulo $11^5$ with a long
continuation as above. Replace its first phase-3 state $u$ by
$-13-u$. This changes it by a quantity of valuation three and leaves
phase 4 unchanged. The first four steps, through phase 2, are regular
and drop one digit. Their simple-root lift gives a second initial
entry differing by exactly four digits in valuation, with the same
first residue modulo 11. The two continuations agree exactly from
phase 4 onwards locally. Thus four-digit observations can agree
indefinitely at 11 without forcing a fifth initial digit.

To transfer each finite construction to positive integers, prepend
one $A$ to supply the initial phase-7 entry, using its regular
windows. End the continuation at a phase-7 value 5 modulo 11, whose
last step gives a unit. Use the [construction at 2 and 13 and the
Chinese remainder theorem](ThresholdTwo.md#constructing-every-permitted-finite-word)
for the same defect words. Retain enough extra starting digits at 11
to preserve all required observations and the first differing digit.
This proves both sharpness statements for arbitrarily long finite
integer runs. The starts may depend on the length. $\square$

## Verification

Run `node experiments/OddGreedy/elevenAgreement.cjs` to reproduce the
entry table, singular restrictions and four-window example.
[Lean](../../lean/OddGreedy/ElevenAgreement.lean) proves the
$n+4$ bound by induction for finite valuations satisfying the stated
loss rules, including incomplete final groups. Equal initial entries
already satisfy the conclusion. The derivation of the rules, lifting
and sharpness constructions are written arguments.
