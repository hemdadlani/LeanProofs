# Can prime factors rule out an infinite odd greedy word?

Research note · 17 December 2026 · [Main report](report.md) · [Prime delay bounds](PrimeDelay.md)

## Abstract

Let $W=(8,11,16,13,16,11,8,13)$. We investigate whether a single input can repeat this word forever in the odd greedy algorithm. The prime-divisor bounds proved previously continue to hold for a broader recurrence over the rationals. After any prescribed number of complete periods, one can lose integrality while preserving all those prime bounds and pairwise coprimality of the numerators of the rational choices. We give a reciprocal-series criterion that detects this difference. Separately, two exhaustive computations find exactly one starting denominator up to $10^{29}$ giving six complete uncancelled periods from phase zero. It then reaches a unit fraction. This excludes an infinite repetition from any such start. The unrestricted problem remains open.

## 1. Two questions about the same recurrence

Write $`a_i=W_{i\bmod 8}`$, indexing from zero. Start at $8/d$ with $`d>12`$ odd. To obtain the prescribed numerators without cancellation we must have
```math
D_0=d,\qquad Q_i=\frac{D_i+a_{i+1}}{a_i},\qquad
D_{i+1}=D_i Q_i. \qquad (1)
```
If all $Q_i$ are odd integers and all $D_i$ are coprime to $a_i$, the recurrence gives genuine odd greedy steps. Indeed $`0\lt a_{i+1}<2a_i`$ makes the odd choice minimal and reduction is exact. The initial fraction is below $2/3$, so choices strictly increase as in [§2 of the report](report.md).

There are two distinct questions.

1. Do the restrictions on prime factors prevent (1) from continuing indefinitely?
2. Does (1) continue with the required **integral, reduced fractions** for any one starting denominator?

We answer the first question in a precise, limited sense by showing that the restrictions survive even when integrality fails. The second is still unresolved. The finite bound below concerns phase zero. Every infinite cyclic repetition has such a phase, but the denominator upon reaching that phase could be much larger than the original input denominator.

## 2. What the prime bounds cannot detect

Continue (1) in the positive rationals regardless of divisibility. Use lowest terms
```math
D_i=N_i/M_i,\qquad Q_i=U_i/V_i.
```
Let $`S=\{2,11,13\}`$. All denominators $`M_i,V_i`$ are supported on $S$ by (1). For any $p\notin S$ put $`y_i=-D_i/a_i\bmod p`$. This is always defined. Exactly as in [the prime factor paper](PrimeDelay.md),
```math
y_{i+1}=y_i-\frac{a_i}{a_{i+1}}y_i^2,\qquad
p\mid U_i \ \Longleftrightarrow\ (y_i\ne0\ \text{and}\ y_{i+1}=0).
```
Zero is absorbing. Thus **every** prime outside $S$ dividing $U_j$ obeys the full first-visit bound for its phase, including $j\le3p+2$ and the sublinear bound on $j$ in terms of $p$ from that paper. This argument needs no global integrality. For a genuine uncancelled run $`U_i=Q_i=q_i`$.

**Theorem 1.** For every $t\ge1$ there are infinitely many odd $`d>12`$ with all the following properties.

- The first $8t+1$ steps are genuine uncancelled greedy transitions following $W$.
- At step $8t+1$, counting from zero, the prescribed choice is nonintegral. Every subsequent prescribed choice is also nonintegral.
- The integers $`d,U_0,U_1,\ldots`$ are pairwise coprime and each is coprime to 286. Hence every prime dividing any $U_i$ satisfies the prime bounds, with no exceptional prime in these numerators.
- The exact identity $`\sum_{i\ge0} V_i/U_i=8/d`$ holds.

These are infinite rational continuations of finite genuine prefixes. Once $`V_i>1`$, the subtraction $`V_i/U_i`$ is no longer a unit fraction. The construction therefore refutes an inference from the prime bounds and coprimality alone to integrality. It does not disprove the odd greedy conjecture.

### 2.1. Choosing the last local digits

Set $n=8t$. We prescribe $n$ uncancelled transitions, with the additional conditions
```math
D_n\equiv45\bmod128,\qquad
D_{n-2}\equiv2\bmod11,\qquad
D_n\equiv1\bmod13. \qquad (2)
```
The following details show that these terminal conditions are compatible with arbitrary depth. We work at the three primes separately. Each assertion about a local solution may be read as asking for a compatible solution to every required finite precision.

**At 2.** Start at the end with $D_n=45$ locally. For an even–odd–even triple of numerators $a,b,c$, write $D$ for the desired denominator at $c$. First solve $y(y+c)=bD$, then $x(x+b)=ay$. The starting condition for the backward pair is $bD\equiv1\bmod8$, true at the last pair since $b=13$. Substituting $y=1+4z$ and dividing the first equation by 8 after moving its right side to the left gives a polynomial whose linear coefficient $1+c/2$ is odd and whose quadratic coefficient is 2. Its unique root modulo 2 lifts uniquely at each digit. The second equation has a simple odd root modulo 2. Its lift has $`v_2(x+b)=v_2(a)`$, giving the required odd quotient. The preceding odd letter $b'$ has $b'b=143$, so $b'x\equiv-b'b\equiv1\bmod8$ and the construction continues.

**At 11 and 13.** Start just after the last division by the prime $p$ of interest. At 11 prescribe $D_{n-2}=2$ and at 13 prescribe $D_n=1$. Given the output $y$ at such a division, solve $x(x+b)=py$ with $x\equiv-b\bmod p$ for the input. The derivative is a unit. The three maps since the preceding division by $p$ have composite $G$ with denominators prime to $p$. Solve $G(z)=x$ by lifting one of the following simple roots. The phase is that of $z$.

|$p$|Phase|$x\bmod p$|$z\bmod p$|$G'(z)\bmod p$|
|---:|---:|---:|---:|---:|
|11|2|3|4|9|
|11|6|6|1|9|
|13|4|5|6|3|
|13|0|10|4|10|

The values and derivatives are checked in [Segments.lean](../../lean/OddGreedy/Segments.lean). At all these steps a simple root lifts because changing its next digit changes the next output digit by the unit derivative times that change. The three intermediate inputs are units, since zero would persist to the nonzero target. Continue backwards through the start, discarding any extra transitions before phase zero. At 11 the two remaining forward steps after $D_{n-2}$ give residues $1,10$. This completes the construction at all three primes.

**Combining the conditions.** Keep the three local starting values modulo $2^{14t+7}$, $11^{2t+1}$ and $13^{2t+1}$ respectively. A difference of two inputs to $x(x+b)/a$ loses at most $v_p(a)$ digits on integral arguments. Summing over the $n$ steps shows that the stated precisions preserve (2) and all the unit and integrality tests. The Chinese remainder theorem gives infinitely many positive integer starts. All fractions in the prefix are reduced because both the initial denominator and the quotients are units at the three primes. No other prime divides a prescribed numerator or a divisor in (1).

### 2.2. What happens on leaving the integers

At phase zero $D_n$ is $45,10,1$ modulo $128,11,13$ respectively. The next choice $Q_n$ is an odd integer coprime to 286. The next denominator satisfies
```math
D_{n+1}\equiv 11\bmod16,\qquad D_{n+1}\equiv7\bmod11,\qquad D_{n+1}\equiv8\bmod13.
```
In particular $D_{n+1}+16\equiv1\bmod11$, so $V_{n+1}=11$. At 2, $`D_{n+2}=D_{n+1}(D_{n+1}+16)/11\equiv11\bmod16`$. Hence $D_{n+2}+13$ has valuation three and $Q_{n+2}$ has valuation $-1$ at 2. At 13, the next two denominator residues after $D_{n+1}$ are 8 and 4. Thus $D_{n+3}+16$ is a unit at 13. Each of the three primes has now entered the denominator of $D_{n+4}$. In order, the first four $V_i$ from $i=n$ are
```math
1,\quad11,\quad22,\quad3146.
```
At each prime the quantities $`D_i,Q_i`$ stay units until the indicated first negative valuation. Once $`v_p(D_i)<0`$, adding a positive integer $b$ leaves this valuation unchanged. Consequently
```math
v_p(Q_i)=v_p(D_i)-v_p(a_i)<0,\qquad
v_p(D_{i+1})=2v_p(D_i)-v_p(a_i).
```
This proves that the reduced numerators stay coprime to 286 at every step. Outside $S$, zero is absorbing and no prime can divide two different $U_i$, or both $d$ and some $U_i$. Finally
```math
\frac{a_i}{D_i}-\frac{a_{i+1}}{D_{i+1}}=\frac1{Q_i}.
```
Writing $`x_i=D_i/a_i`$ gives $`x_{i+1}=x_i+(a_i/a_{i+1})x_i^2`$. Since $`x_0>3/2`$ and $`a_i/a_{i+1}>1/2`$, the $x_i$ diverge at least doubly exponentially after a finite initial segment. Telescoping proves the sum identity and completes Theorem 1.

**Avoiding any fixed list of primes.** Given any finite set of primes outside $S$, impose the extra congruence $d\equiv0$ modulo their product. This is compatible with the three starting residues by the Chinese remainder theorem. No listed prime can divide any $U_i$, since it already divides $d$. In particular, given any cutoff $B$ and any desired prefix length, there are genuine prefixes at least that long with every prime factor of every choice larger than $B$. The starting denominator is allowed to depend on both parameters.

For example $d=509697255773$ gives nine genuine steps before the prescribed choice fails. [rationalContinuation.cjs](../../experiments/OddGreedy/rationalContinuation.cjs) builds examples for $t=1,2,6,12,50$ and checks the congruences without storing the exploding denominators. The last example has 401 genuine transitions. These are tests of the construction. The proof for all lengths is above.


## 3. Detecting integrality with a reciprocal series

The telescoping identity in Theorem 1 uses the full fractions $`V_i/U_i`$. What if we retain only $1/U_i$? The following criterion applies to **any** odd $`d>12`$ in (1), including starts that fail at the very first step.

**Theorem 2.** For any bounded sequence of integers $`(c_i)_{i\ge0}`$,
```math
\sum_{i=0}^\infty \frac{c_i}{U_i}\in\mathbb Q
\quad\Longleftrightarrow\quad
\frac{c_i}{V_i}\text{ is eventually constant}. \qquad (3)
```

The method of clearing denominators in a rapidly decreasing tail is related to that of Erdős and Straus in [*On the irrationality of certain Ahmes series*](https://www.renyi.hu/~p_erdos/1964-19.pdf). We give the proof because cancellation changes the multiplier that clears the tail here.

**Proof.** In calculations at step $i$ write $b=a_{i+1}$. Define
```math
s_i=\gcd(N_i+bM_i,a_i),\qquad
h_i=\gcd(N_i,a_i/s_i).
```
Both $N_i$ and $`N_i+bM_i`$ are coprime to $M_i$. Reducing $Q_i$ and then $`D_iQ_i`$ therefore gives
```math
U_i=\frac{N_i+bM_i}{s_i},\quad V_i=\frac{a_i M_i}{s_i},\quad
N_{i+1}=\frac{N_i U_i}{h_i},\quad
M_{i+1}=\frac{a_i M_i^2}{s_i h_i}. \qquad (4)
```
In particular $`M_{i+1}\ge M_i^2`$, $`U_i\ge N_i/16`$, and
$`N_{i+1}\ge N_i^2/16`$ since $`s_i h_i\mid a_i`$. Put
```math
H_i=\prod_{j\lt i}h_j\le16^i,\qquad P_i=N_iH_i=d\prod_{j\lt i}U_j.
```
As $`N_i\ge D_i`$ and $D_i$ grows doubly exponentially, eventually $N_i\ge32$ and then $`N_{i+1}\ge2N_i`$. If $|c_i|\le C$, the series converges absolutely and its tail from $i$ has absolute value at most $32C/N_i$ for all sufficiently large $i$.

Suppose the sum is rational with positive denominator $B$. Clearing the sum and its finite prefix gives integers
```math
Z_i=B P_i\sum_{j\ge i} c_j/U_j,\qquad |Z_i|\le32BC H_i
```
with the bound holding eventually. Because $`P_{i+1}=U_iP_i`$ we have
```math
U_i Z_i=B H_i N_i c_i+ Z_{i+1}.
```
Using $`s_i U_i=N_i+bM_i`$ now gives
```math
U_i(B H_i s_i c_i-Z_i)=B H_i bM_i c_i-Z_{i+1}. \qquad (5)
```
The absolute value of the right side is at most $`528BC H_iM_i`$, since $b,h_i\le16$. Dividing this estimate by $U_i$ gives at most $`8448 BC\,16^i/D_i`$, which tends to zero. The left side is an integer multiple of $U_i$, so both sides vanish for all sufficiently large $i$. Thus
```math
Z_i=B H_i s_i c_i,\qquad Z_{i+1}=B H_i bM_i c_i.
```
Comparing at successive indices gives $`h_i s_{i+1}c_{i+1}=bM_i c_i`$. By (4) this is precisely $`c_{i+1}/V_{i+1}=c_i/V_i`$. Conversely, if this ratio is eventually constant, its constant value is rational and the remaining tail is a rational multiple of the telescoping tail $`\sum_{j\ge i}V_j/U_j=a_i/D_i`$. This proves (3).

**Two consequences.**

1. If any $`M_i>1`$, the inequalities $`V_i\ge M_i`$ and $`M_{i+1}\ge M_i^2`$ show that every bounded integer sequence for which $`c_i/V_i`$ is eventually constant must be eventually zero. In particular, for each start constructed in Theorem 1 the nine numbers
   ```math
   1,\qquad \sum_{j\equiv k\bmod 8,\ j\ge0}\frac1{U_j}
   \quad (0\le k<8)
   ```
   are linearly independent over $\mathbb Q$. Indeed a rational relation would give periodic integer weights after clearing denominators, and eventually zero periodic weights vanish identically.
2. Put $`F(d)=\sum_{i\ge0}1/U_i`$. Then $F(d)$ is rational exactly when the forced recurrence eventually gives genuine uncancelled $W$ steps. To see this, take $c_i=1$. Eventual constancy of $V_i$ forces $M_i=1$ throughout. Now $`V_i\mid a_i`$, and consecutive $a_i$ are coprime, so the eventual constant must be one. For all sufficiently large $i$, integrality of $Q_i$ implies $`\gcd(D_i,a_i)=\gcd(a_{i+1},a_i)=1`$. An even $D_i$ would stay even through the next even letter, contradicting that coprimality. Thus the $D_i$ and hence the $Q_i$ are eventually odd. The converse follows immediately from (3).

If $d$ and all $U_i$ are coprime to 286, (4) gives $h_i=1$ by induction. Then $`M_{i+1}=M_iV_i`$, so rationality forces $V_i=1$ from the start. In general we can restart an eventual genuine run at a later phase zero. Consequently the existence of an infinite uncancelled repetition of $W$ is equivalent to **rationality of $F(d)$ for at least one odd $`d>12`$**. The next section shows why allowing cancellation on an infinite repetition does not change this equivalence.

The remaining challenge is to prove irrationality uniformly in $d$ or find a rational case. Applying (3) back to the same unknown $V_i$ would be circular. Its independent use here is to distinguish the continuations in Theorem 1 from a genuine infinite repetition, despite the identical restrictions on prime factors.


## 4. Six periods and the first failure

**Theorem 3 (computer-assisted).** Among odd $`12\lt d\le10^{29}`$ exactly one start $8/d$ follows the first 48 transitions of $W$ without cancellation, including the return to 8. Its denominator is
```math
d_* = 28884359134893534944640755037.
```
It then goes from 8 to 1 and terminates on subtraction 50. No start in this range follows 49 transitions of $W$, even allowing cancellations.

**Why cancellation cannot evade the test.** A step $a\to b$ with reduction factor $g$ has $g$ odd and $`gb<2a`$. On the edges of $W$ this forces $g=1$ except possibly $13\to8$ with $g=3$. If followed by $8\to11$, the next factor must be one. Writing the two choices as $q,s$, elimination of the intermediate denominator as in [§11.1 of the report](report.md) would give
```math
13q^2+33=24(q+s).
```
Modulo 8 the left side is 6 for odd $q$, a contradiction. Every $13\to8$ within the first 48 transitions has its required successor if 49 transitions occur. The same argument holds everywhere on an infinite repetition.

**Why the survivor exits.** The residue of its denominator after 48 steps is $D_{48}\equiv21\bmod48$. Write $D_{48}=48k+21$. The least odd integer at least $D_{48}/8$ is $6k+3$. The raw numerator is 3, which cancels against the choice, giving the unit fraction $1/(D_{48}(2k+1))$. Its odd denominator is larger than the last choice, so the next subtraction ends the expansion.

### 4.1. Exhausting a large interval

Both implementations enumerate necessary local congruences, combine them, then check the actual steps. Here is why the filters cover the interval.

**At 2.** At each even letter $a=a_{2j}$ followed by $b=a_{2j+1}$, the condition is $D_{2j}\equiv a-b\bmod 2a$. Initially $d\equiv13\bmod16$. For the map $f(x)=x(x+b)/a$,
```math
f(x)-f(y)=(x-y)(x+y+b)/a.
```
The even letter costs at most $v_2(a)$ digits. On the following odd letter the inputs are odd and the next letter even, so the factor in parentheses is even and we regain at least one digit. The number of starting bits sufficient through test $j$ is thus
```math
e_0=4,\qquad e_{j+1}=e_j+v_2(a_{2j+2})-1.
```
At each refinement try every lift of every passing residue. This gives 18 tests with 47 bits in Lean and 20 tests with 52 bits in JavaScript. All 24 tests require at most 62 bits.

**At 11 and 13.** At each visit to $a_i=p$ test $`D_i+a_{i+1}\equiv0\bmod p`$. Such a step costs at most one digit and the intervening steps cost none. To add another visit, try every lift modulo the next power of $p$ and replay the tests. The two codes use different representations. JavaScript inverts the unit part of each divisor. Lean tracks $x/y$ with $p\nmid y$ and divides $x+a_{i+1}y$ by $p$ at a visit.

**Combining.** Use the Chinese remainder theorem on the allowed residues modulo $11^6$ and $13^{12}$, giving $z$ with $`0\le z\lt L=11^6\,13^{12}`$. JavaScript obtains its shorter list at 11 by projecting the full list of 12 visits. Any valid start is $d=z+Lt$ with
```math
0\le t\le\lfloor10^{29}/L\rfloor=2422834010.
```
Let $P$ be the binary modulus. Each allowed binary residue $x$ determines
```math
t\equiv xL^{-1}-zL^{-1}\pmod P.
```
Since the upper bound is less than $P$, only the least nonnegative representative can work. The script sorts the $xL^{-1}\bmod P$ values and scans the required interval cyclically. Its floating-point array stores only exact integers below $2^{52}$, and even the wrapped sums are below $2^{53}$. Products and reconstructions use arbitrary-precision integers. Lean uses $2^{15}$ bins of width $2^{32}$ instead. The start bin and the next cyclic bin cover the entire interval since $`2422834010<2^{32}`$. Both codes check $`12\lt d\le10^{29}`$ explicitly.

| Stage | [JavaScript](../../experiments/OddGreedy/sixBlocks.cjs) | [Lean](../../lean/OddGreedy/SixBlocks.lean) |
|---|---:|---:|
| Binary residues | 524,288 | 131,072 |
| Odd residue pairs | $256\cdot4096$ | $256\cdot4096$ |
| Starts in the interval after combining | 296,214 | 2,365,855 |
| Further test at 11 | 76 at depth 12 | 155,873 at depth 8 |
| All 48 uncancelled transitions | $`d_*`$ only | $`d_*`$ only |

**Checking full transitions.** The script finishes all 24 binary tests and recomputes the least odd choices, checking the raw numerators and coprimality. Lean tests the prescribed odd quotients and coprimality directly. Storing $D$ modulo $m$ suffices to recover $(D+b)/a$ modulo $m/a$ when $a\mid m$. The new product is then known modulo $m/a$, or any divisor thereof. The working moduli retain factors $2a$ and $ab$ before each step, so parity and the gcd with $b$ are exact. JavaScript starts with $`48\cdot11\cdot13\prod_{i=0}^{47}a_i`$ and divides by $a_i$ at each step. Lean's main check drops a factor $2288=16\cdot11\cdot13$ per step. A second recursive Lean check divides by $a_i$ and retains a factor 48 for the final residue.

### 4.2. Reproduction and scope of verification

From the repository root with the local Elan installation in PowerShell, run

~~~powershell
Get-Content -Raw experiments/OddGreedy/rationalContinuation.cjs | node -
Get-Content -Raw experiments/OddGreedy/sixBlocks.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/PrimeTest.lean
.\.elan\bin\lean lean/OddGreedy/SixBlocks.lean
~~~

- [PrimeTest.lean](../../lean/OddGreedy/PrimeTest.lean) proves propagation of coprimality once $2288\mid M_i$, the first-visit implication under the displayed algebraic conditions, and the integer step of (5). It checks the nine-step example up to the last integral denominator by kernel reduction.
- [SixBlocks.lean](../../lean/OddGreedy/SixBlocks.lean) verifies the enumeration with `native_decide`, which trusts Lean's native compiler. The kernel separately checks the modular constants and the 48-step residue trace. The theorem `bridge` proves by induction that such a trace yields exact least odd choices and the stated reductions. It uses `exit_of_residue` for the final two subtractions. Consequently `survivor_terminates` proves the outcome for $`d_*`$ without relying on native evaluation. The lemma `no_cancel` rules out the equation for the exceptional cancellation.
- The lifting proofs, the analysis of series, and the proof that the search includes every genuine run use the mathematical arguments above. The two implementations agree on the survivor and use different sieves. They share the mathematical reduction. No end-to-end formal proof or external replication is claimed.

## 5. Outlook and sources

The prime argument measures how late a prime can appear. Theorem 1 shows exactly which issue it misses. The special primes $2,11,13$ can move into the **denominators** of the forced rational choices without violating any of the restrictions on their numerators. A proof using prime sizes would need a further argument that uses integrality, for example a reason some $`D_i+a_{i+1}`$ must acquire a forbidden small factor **under the assumption that all previous divisions were exact**. Increasing a fixed list of primes cannot by itself supply that argument.

Theorem 3 bounds the denominator **at phase zero**. It says nothing comparable about how small a fraction's original denominator can be before the trajectory enters this pattern. It also leaves every possible larger starting denominator to consider.

For the original problem see [Erdős problem 282](https://www.erdosproblems.com/282). For the previous bounds and finite-field literature see [PrimeDelay.md](PrimeDelay.md), and for the local segments see [§11 of the main report](report.md) and [Sparsity.md](Sparsity.md). The series proof uses an elementary tail argument in the tradition of [Erdős and Straus](https://www.renyi.hu/~p_erdos/1964-19.pdf). Theorems 1–3 are proposed results of this investigation. Priority has not been established.
