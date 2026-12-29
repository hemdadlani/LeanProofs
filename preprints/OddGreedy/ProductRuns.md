# What happens when the 13-step tests overlap?

[Main report](report.md) · [Earlier counting argument](Sparsity.md) · [Lean tables](../../lean/OddGreedy/ProductRuns.lean) · [Construction](../../experiments/OddGreedy/productRuns.cjs) · [Independent replay](../../lean/OddGreedy/ProductWitness.lean)

## Abstract

For the word $W=(8,11,16,13,16,11,8,13)$, the two products in §25 of the main report have 112 possible residue pairs modulo $11^2 13^2$ in a window of 13 transitions. Exactly 32 types can continue one more step. Every finite ordering of those 32 types occurs in a genuine run. We construct a single example realizing all 1,024 ordered pairs. Thus overlap alone cannot give a finite contradiction.

We also give an exact congruence test for repeated product residues. In an infinite run three separate sequences of residues would each have to be nonperiodic, even after discarding any finite prefix. Finally we reduce the existence question to the integer iterates of one rational polynomial. An iterate that leaves the integers can never return, for the initial integers under consideration. We do not prove that every starting integer leaves.

## 1. The observations

Number the transitions from zero, start at $8/d$ with odd $`d>12`$, and use $`a_i=W_{i\bmod8}`$. Through uncancelled transitions the reduced denominators and the choices satisfy
```math
D_0=d,\quad q_i=(D_i+a_{i+1})/a_i,\quad D_{i+1}=D_iq_i=F_i(D_i).
```
Here $`F_i(x)=x(x+a_{i+1})/a_i`$. On an infinite repetition cancellation is impossible by [the adjacent-choice argument](PrimeTest.md#4-six-periods-and-the-first-failure). In a 13-step window starting at phase zero, the only possible cancellation is also internal and ruled out by that argument.

For each period $j$ define
```math
X_j=D_{8j+3},\qquad A_j=q_{8j+3}q_{8j+4},\qquad B_j=q_{8j+5}q_{8j+6}.
```
The observation from §25 is the pair $`(A_j,B_j)\bmod 20449`$, where $20449=11^2 13^2$. We distinguish windows that have **at least one further transition** along $W$. On these windows consider the three shorter observations
```math
S_{2,j}=(A_j\bmod128,B_j\bmod16),\quad
S_{11,j}=B_j\bmod121,\quad S_{13,j}=A_j\bmod169.
```
The binary information is additional to §25. The last two observations together recover that section's entire pair on a continuing window.

**Theorem 1 (finite strings).** For $t\ge1$ the exact number of strings of $t$ consecutive observations modulo 20449, over runs of $8t+5$ transitions, is
```math
112\cdot32^{t-1}.
```
If one more transition is required the number is $32^t$. These are all words on a fixed set of 32 pairs. Including $S_2$ gives all words on $16\cdot8\cdot4=512$ triples in the latter case. Every such word occurs for infinitely many starting denominators.

**Theorem 2 (agreement).** Let $p$ be 2, 11 or 13 and put $r_2=1024$, $r_{11}=121$, $r_{13}=169$. Compare positions $i,j$ with $t$ continuing windows available at both, in the same or different runs. With primes on the quantities from the second run,
```math
(S_{p,i+k}=S'_{p,j+k}\text{ for }0\le k\lt t)
\quad\Longleftrightarrow\quad
X_i\equiv X'_j\pmod{p\,r_p^t}. \qquad (1)
```
For the combined triple the modulus is $286R^t$, where $R=1024\cdot121\cdot169=20939776$.

In particular, in a single infinite run none of $`S_2,S_{11},S_{13}`$ could be eventually periodic. Otherwise two different positions would agree for every length $t$, hence have identical integer denominators by (1). They strictly increase. For example, the sequence $A_j\bmod169$ alone cannot be eventually periodic. This does not contradict periodicity of the **numerators**.

## 2. Computing one period

It is useful to begin at the first 13 in each copy of $W$. All $X_j$ being compared satisfy
```math
\begin{gathered}
X_j\equiv1\bmod2,\qquad X_j\equiv7\bmod11,\qquad X_j\equiv10\bmod13,\\
\text{equivalently}\quad X_j\equiv205\bmod286. \qquad (2)
\end{gathered}
```
At 13 the next division requires $X_j+16\equiv0$. At 11, $D_{8j+5}\equiv3$ is necessary. Starting two letters earlier than that 11, the maps $`F_3,F_4`$ must therefore carry $X_j$ to 3 modulo 11. Including the preceding map $F_2$ forces $D_{8j+2}\equiv4$ or 5, both giving $X_j\equiv7$. The lemma `anchor` checks this implication.

Write $X=X_j$, $X'=X_{j+1}$ and $`P=F_{10}\circ\cdots\circ F_3`$, so $X'=P(X)$. The eight transitions run from position 3 to position 11. A 13-step window includes two further steps. At 13 it requires $X'\equiv10$, while at 11 it only requires $`F_{12}(F_{11}(X'))`$ to be a unit. The fourteenth step requires this value to be 3 modulo 11, forcing $X'\equiv7$ by the same argument as in (2).

### 2.1. Odd primes

For each $p$, take the $p^2$ representatives of (2) modulo $p^3$ at that prime. For the eight maps compute $q_i$ and $D_{i+1}$ modulo the current power of $p$. When $a_i=p$ require divisibility of $`D_i+a_{i+1}`$ and drop one digit. Otherwise use the inverse of $a_i$. The first four choices at positions 3 through 6 are available modulo $p^2$, because only one division by $p$ occurs among them. The output $X'$ is available modulo $p$. A unit output together with the integral divisions forces all intermediate denominators to be units, since multiplying by integral choices preserves divisibility.

The continuing rows are as follows. Each column pair is a separate list.

| $X\bmod1331$ | $B\bmod121$ | $X\bmod2197$ | $A\bmod169$ |
|---:|---:|---:|---:|
|29|57|114|149|
|161|90|1648|6|
|183|95|1817|162|
|491|7|2142|136|
|755|2|||
|887|24|||
|975|106|||
|1030|73|||

Each displayed product column has distinct values. At 11 the weaker final unit check gives 28 rows with 28 distinct **pairs** modulo 121. The test at 13 is unchanged. This gives $28\cdot4=112$ types at the end of a string and $8\cdot4=32$ when another transition is required.

For every **continuing** row and every one of its eight maps, $`2D_i+a_{i+1}`$ is a unit at the prime being tested. The finite checks in [ProductRuns.lean](../../lean/OddGreedy/ProductRuns.lean) verify this along with the row counts, including distinctness. We use no derivative assumption on the 20 extra terminal rows at 11.

The difference identity
```math
F_i(x)-F_i(y)=(x-y)(x+y+a_{i+1})/a_i \qquad (3)
```
shows that two different inputs in the same continuing row lose exactly two digits of agreement over the whole period. Indeed they agree modulo $p$ before every step and the second factor in (3) is a unit. Conversely, every refinement of the target class in (2) is reached within each continuing row. At precision $p^{3+k}$ there are $p^k$ lifts of the input and their images are distinct modulo $p^{1+k}$ by (3). This accounts for every target lift.

### 2.2. The prime 2

Group the eight steps into four pairs starting at odd numerators. For a triple of letters $b,e,c$ with $e=2^\ell$ even, the two maps are
```math
y=x(x+e)/b,\qquad z=y(y+c)/e.
```
Here $bc=143$ and $x$ is odd. For $z$ to be odd we need $y+c\equiv e\bmod 2e$, equivalently $x^2\equiv-143\bmod 2e$. For $e=16$ this gives $x\equiv\pm7\bmod16$, and for $e=8$ it gives $x\equiv\pm1\bmod8$.

Within either class modulo $e$, (3) first gains one digit because $x+x'+e$ has valuation one, and then loses $\ell$ digits because $y+y'+c$ is odd. Thus the net loss is $\ell-1$. The same finite counting argument as above gives every odd output within each class. The losses are $3,2,2,3$, summing to 10. The 16 possible strings of branch choices therefore yield 16 classes modulo $2^{11}$. The four products' factors at positions 3 through 6 are known to sufficient precision for the following table. In particular the first pair leaves eight bits, and the second leaves six.

|$X\bmod2048$|$A\bmod128$|$B\bmod16$|$X\bmod2048$|$A\bmod128$|$B\bmod16$|
|---:|---:|---:|---:|---:|---:|
|73|111|1|1033|39|7|
|265|71|15|1177|89|15|
|409|121|7|1241|33|9|
|473|65|1|1353|15|9|
|679|97|9|1559|79|1|
|791|111|9|1623|23|7|
|855|55|15|1767|41|15|
|999|73|7|1959|1|1|

The 16 pairs are distinct, as verified by `binary_rows`. An odd input arriving at $X'$ can be chosen to allow the remaining transitions by selecting another binary branch.

### 2.3. Joining the periods

For each prime the observation determines the input row, and the row determines the observation. Within that row the next input ranges over the entire target class with the stated exact loss of precision. This proves (1) by induction on $t$. It also allows an arbitrary string to be built backwards. One may end with a terminal row, including one of the extra rows at 11, and then prepend any continuing row at every step.

To start at phase zero, every required class at phase 3 has a local predecessor. At 13 the first three maps send 4 to 10 modulo 13 with nonzero derivative. At 11 lift $D_2=4\bmod11$ through $F_2$ to the desired $X$, solve $`D_1(D_1+16)=11D_2`$ near $6\bmod11$, then lift $D_0=2\bmod11$ through $F_0$. Each derivative is a unit. At 2 solve $`D_2(D_2+13)=16X`$ on the simple odd branch. Then $D_2\equiv3\bmod8$ and $11D_2\equiv1\bmod8$, so $`D_1(D_1+16)=11D_2`$ has an odd solution. For instance substitute $D_1=1+4z$ and divide the resulting equation by eight to obtain an odd derivative. Finally solve $`D_0(D_0+11)=8D_1`$ on the simple odd branch.

All lifting here can be done to finite precision. Keep enough initial digits to cover the valuations of all the divisors and the required output precisions, and combine the three starts by the Chinese remainder theorem. Every sufficiently large positive representative gives a genuine run since the prescribed choices are odd, all reductions are exact and $`0\lt a_{i+1}<2a_i`$. This proves Theorem 1. In particular there is no forbidden finite ordering among the 32 continuing product pairs.

## 3. An integer test using only the endpoint

The complete freedom in Theorem 1 is local. For a fixed string of $t$ continuing triples the input $X$ must belong to one class modulo $286R^t$. An infinite string determines nested classes. Their least nonnegative representatives are nondecreasing. They represent one ordinary positive integer exactly when they eventually stop changing. Indeed a fixed positive representative is eventually smaller than the modulus, and a stabilized representative satisfies all the conditions. The residue 205 in (2) excludes zero.

An alternative test avoids prescribing any observations. Use the same eight-step composition $P$, now evaluated over the rationals even if some intermediate choices are invalid. Define the degree-256 polynomial
```math
T(z)=\frac{P(205+286z)-205}{286}\in\mathbb Q[z].
```

**Theorem 3 (no return to the integers).** Fix $z\in\mathbb Z_{\ge0}$. If $T^n(z)$ is an integer for any $n\ge1$, so is every earlier iterate. Starting at $13/(205+286z)$, the first $n-1$ periods from phase 3 are genuine. The last is genuine too if $P^n(205+286z)\equiv\pm1\bmod8$.

Consequently an infinite repetition of $W$ exists if and only if there is a nonnegative integer $z$ with **infinitely many integer iterates** under $T$. One may replace the latter condition by all iterates being integers. This reduces the test to one checkpoint per period and allows a single distant endpoint to certify all earlier complete periods except possibly the last.

**Proof.** Write $X_0=205+286z$ and $`X_j=P^j(X_0)`$. Only $2,11,13$ can appear in denominators. Whenever $`v_p(x)<0`$, we have
```math
v_p(F_i(x))=2v_p(x)-v_p(a_i)<0.
```
Thus an integral final endpoint forces every earlier intermediate $D_i$ to be integral. This argument alone does not make every $q_i$ integral. To handle that issue, work backwards one period at a time. Locally renumber the period from $D_3=X$ to $D_{11}=X'$ and suppose $X'\equiv205\bmod286$.

**At 11.** If $11\mid D_8$ then $`D_9=D_8(D_8+11)/8`$ is divisible by $11^2$. Even after the division at 9 this forces $11\mid X'$, impossible. Thus $D_8$ is a unit. So are $`D_6,D_7`$ by backward propagation, and $D_9$ by the displayed formula. Also $D_{10}$ must be a unit because the next step divides by 16 and $X'$ is a unit. If $11\mid D_5$, the relation $`D_5=D_4(D_4+11)/16`$ forces $11\mid D_4$ and then $11^2\mid D_5$. That would give $11\mid D_6$. Thus $`D_5,D_4,D_3`$ are units too. The division at 5 now forces $D_5\equiv3\bmod11$. If the period has a predecessor then $`D_3=F_2(D_2)`$ for an integral $D_2$, so the calculation in §2 gives $X\equiv7\bmod11$. For the first period this is an initial assumption.

**At 13.** If $13\mid D_7$ then $`D_7=D_6(D_6+13)/8`$ forces $13\mid D_6$ and hence $13^2\mid D_7$. The division at 7 cannot remove both factors, contradicting $13\nmid X'$. This proves that $D_4$ through $D_{11}$ are units at 13 by propagation on either side of that division. When a preceding $D_2$ exists, $13\mid D_3$ would similarly force $13^2\mid D_3$ and hence $13\mid D_4$. For the first period $D_3$ is already a unit. Integrality of $D_4$ now gives $X\equiv10\bmod13$.

**At 2.** On a pair $b,e,c$ as in §2.2 let $u=v_2(x)$, $e=2^\ell$. If $`u>0`$, then $y$ is even and
```math
v_2(z)=u+v_2(x+e)-\ell.
```
If $u\ge\ell$ the output valuation is at least $\ell$. Otherwise it equals $2u-\ell$. For $e=8$ the possible nonnegative output valuations from an even input are therefore 1 or at least 3. For $e=16$ an even input can give an odd output only at $u=2$.

Because $D_{11}$ is odd, $D_9$ is odd or has valuation 2. The preceding pair has $e=8$, so $D_7$ must be odd. Applying the same argument to the pair before that shows $D_5$ is odd. If $D_3$ were even it would have to be $4v$ with $v$ odd. In this case
```math
D_5=\frac{v(v+4)}{13}(D_4+11)\equiv3\bmod8
```
since $16\mid D_4$. But the pair from $D_5$ to $D_7$ requires $D_5\equiv\pm1\bmod8$ by §2.2. Thus $D_3$ is odd, and the pair to $D_5$ forces $D_3\equiv\pm1\bmod8$ as well.

This proves $X\equiv205\bmod286$, allowing backward induction. The only potential even input left is $D_9=4v$ with $v$ odd. In that case
```math
D_{11}=\frac{v(v+4)}{11}(D_{10}+13)\equiv3\bmod8.
```
It is therefore excluded whenever $X'\equiv\pm1\bmod8$, in particular when another period follows before the certified endpoint. All other intermediate denominators in such a period are odd. With unit denominators at all three primes, the identity $`q_i=D_{i+1}/D_i`$ implies that the forced choices are units there. They can have no other denominator primes. Thus they are odd integers and all reductions are exact. The numerators of $W$ give minimal choices, and $X_0\ge205$ is well inside the ordinary greedy range. This proves the finite statement.

For the equivalence, any infinite run has a phase-3 denominator satisfying (2). Conversely, integer endpoints at unbounded times certify every finite prefix **from the same input**. Five transitions from the first 13 bring us back to phase zero. This proves Theorem 3.

**Why the last-period qualification matters.** At $X=73797992473$ the residues of $`D_3,\ldots,D_{11}`$ modulo 286 are
```math
205,\ 9,\ 47,\ 105,\ 83,\ 251,\ 248,\ 258,\ 205.
```
The endpoint passes, although $D_9$ is even. Here $D_{11}\equiv3\bmod8$, so the next period cannot pass. The rational continuation after the failure is not an odd greedy trajectory.

### 3.1. Exact counts for the endpoint test

For $n\ge1$, exactly $2\cdot512^n$ classes of $z\bmod R^n$ have $T^n(z)\in\mathbb Z$. Exactly half of them allow a further integer iterate for **some** representative. To see this, the first $n-1$ periods have the 512 ordinary branches per period. In the last period the odd-prime counts are unchanged. The genuine binary returns have 16 classes. The exceptional ones have another 16. Indeed the first two pairs each have two branches leading to odd $D_7$. On the third pair, even $D_9$ requires $D_7^2\equiv9\bmod16$, giving two classes modulo 8. By (3) each maps onto all evens with two digits lost. Now $`v_2(D_9)=2`$ gives the two choices 4 or 12 modulo 16. These yield $2^4$ classes at the same input precision of 11 bits. They all fail the next checkpoint. Each ordinary branch can be refined to reach a continuing branch at the next period. The factor 286 in $X_0=205+286z$ converts the modulus of (1) to $R^n$ for $z$.

Thus the fraction of starts passing at time $n$ is $2/40898^n$. The count concerns residue classes with varying integer representatives. It cannot exclude a single integer surviving every test.

## 4. Verification and limitations

[ProductRuns.lean](../../lean/OddGreedy/ProductRuns.lean) checks the three finite tables by kernel reduction and proves the abstract induction for (1) and nonperiodicity from a one-period agreement law and growth. The interpretation of the tables, lifting, the one-period law and the endpoint argument are written proofs.

[checkpoint.cjs](../../experiments/OddGreedy/checkpoint.cjs) separately tests §3 by dividing the entire numerator $`D_i(D_i+a_{i+1})`$ at each step. For two periods, the ordinary local counts at 2, 11 and 13 are 256, 64 and 16. At 2 there are 256 additional classes with an exceptional final period. The script checks the last-period example by full integer arithmetic.

[productRuns.cjs](../../experiments/OddGreedy/productRuns.cjs) independently starts at phase zero, enumerates local starts for one and two overlapping windows and verifies all combinations. At 11 it finds 224 two-window pairs, of which 64 continue. At 13 all 16 continue. It also checks all 256 binary pairs. It then prescribes a string of 1,025 odd-prime observations containing each of the $32^2$ ordered pairs once, constructs an input by lifting backwards, and replays **8,206** transitions from $8/d$ using a shrinking modulus. The [8,753-digit denominator](../../lean/OddGreedy/productStart.txt) is stored as decimal digits. Their SHA-256 digest without the line ending is `e33af152121d7b3e1af1af5e59627eaef5df9f40de53804ac9602dcd91483238`.

[ProductWitness.lean](../../lean/OddGreedy/ProductWitness.lean) reads those digits and independently iterates
```math
q_{i+1}=\frac{a_iq_i^2+a_{i+2}}{a_{i+1}}-q_i.
```
It first verifies the initial division. Each subsequent division drops a factor $a_{i+1}$ from the modulus, retaining $2\cdot121\cdot169$. Thus all parity and product tests are exact. Given $`D_i=a_i q_i-a_{i+1}`$ the recurrence gives $`D_iq_i=a_{i+1}q_{i+1}-a_{i+2}`$, which is coprime to $a_{i+1}$. At the final step the target is 8 and the denominator is odd. The check counts 32 distinct reduced observations and 1,024 distinct ordered pairs. This replay uses Lean native evaluation, which trusts the compiler. Neither program claims termination or nontermination of that input beyond the prefix.

From the repository root in PowerShell, run

~~~powershell
Get-Content -Raw experiments/OddGreedy/checkpoint.cjs | node -
Get-Content -Raw experiments/OddGreedy/productRuns.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/ProductRuns.lean
.\.elan\bin\lean lean/OddGreedy/ProductWitness.lean
~~~

Add `--denominator` after the final dash of the Node command to print the constructed integer. For background see [Pihko on numerator sequences](https://www.fq.math.ca/Scanned/39-3/pihko.pdf) and [Kingsbery, Levin, Preygel and Silva](https://arxiv.org/abs/0903.4226) on the $p$-adic shift. Our argument uses explicit finite congruences and does not rely on a general symbolic dynamics theorem. Priority for these specific results has not been established.

The unresolved question is now whether every nonnegative integer eventually has a noninteger iterate under $T$. The freedom to prescribe all finite strings explains why checking more adjacent windows alone cannot settle it.
