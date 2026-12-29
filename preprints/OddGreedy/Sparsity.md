# Counting long runs of small numerators in the odd greedy algorithm

Research addendum · 17 December 2026 · [Main report](report.md)

## Abstract

Fix the starting numerator $a$. Among any $X$ consecutive possible integer denominators, at most $`O_a(X^{\log_{13}2})`$ yield infinite ordinary odd greedy trajectories with all reduced numerators below 32. The estimate also holds for trajectories staying in this range for a sufficiently large constant times $\log X$ steps. The constant from the proof is enormous. The exponent is about 0.27024. The argument uses the computer-assisted rigidity result in §15 of the main report and a polynomial counting lemma proved below. Separately, we count exactly the odd denominators realizing any prescribed number of uncancelled copies of the eight-step word from §11.

The estimates concern hypothetical bounded trajectories. An exceptional set of size one would still suffice to refute termination.

## 1. Setup and motivation

Write $`a_i/d_i`$ for a positive reduced remainder. Take the smallest odd $`q_i\ge d_i/a_i`$, subtract $1/q_i$, and reduce. Start below $2/3$, where the greedy choices increase strictly and hence are also the distinct choices. A step from numerator $a$ to $b$ with cancellation factor $g$ updates the denominator by
```math
d\longmapsto d(d+gb)/(ag),\qquad 0\lt gb<2a.
```
See [Erdős problem 282](https://www.erdosproblems.com/282) and [Pihko (2001)](https://www.fq.math.ca/Scanned/39-3/pihko.pdf) for the problem and the study of numerator sequences. The following counting arguments are proposed deductions in this project. No priority determination has been made.

The new-prime condition of §17 is automatic on an uncancelled run. Indeed $`d_{i+1}=d_iq_i`$ and $`\gcd(d_i,q_i)=1`$ since any common factor would cancel. Each choice is therefore coprime to the earlier choices in that run. This alone cannot shorten the long finite runs constructed in §11. Instead we count how many distinct starts can give those runs, including trajectories that enter the pattern only after irregular initial steps.

Write $W=(8,11,16,13,16,11,8,13)$ with indices modulo eight. A complete block means eight transitions, from the initial 8 through the following 8. We always require the specified transitions to have $g=1$. Put $`F_i(x)=x(x+W_{i+1})/W_i`$. Along a block the exact recurrence is $`d_{i+1}=F_i(d_i)`$.

## 2. Exact counts for the periodic word

**Theorem 1.** For $t\ge1$ the odd $`d>12`$ for which $8/d$ makes $t$ complete uncancelled blocks form exactly
```math
2^{9t-2}\quad\text{residue classes modulo}\quad
M_t=2^{10t+2}\,11^{2t}\,13^{2t}.
```
Their natural density relative to odd denominators is
```math
\frac{1}{8\cdot 40898^t}.
```
The first block occurs for one in 327,184 odd denominators. Conditional on any positive number of complete blocks the relative density of one more is $1/40898$.

**Proof.** The local requirements are that $d_i$ be a unit at each prime dividing $W_i$, the quotients $`(d_i+W_{i+1})/W_i`$ be integral and odd, and the output denominators be odd. Only 2, 11 and 13 occur in the divisors. Once these conditions hold through the endpoint, every prescribed step is genuine by $`W_{i+1}<2W_i`$ and reduction. CRT combines the three counts. All local maps below can equally be computed modulo sufficiently large powers of their prime.

**At 13.** Every four-step segment from phase 0 or 4 ends with a division by 13. Write $G$ for the first three maps and $b$ for the numerator after that division. Its input $y$ must satisfy $G(y)\equiv-b\pmod{13}$. The full root lists are $4,11$ at phase 0 and $6,9$ at phase 4. All four derivatives are units, as checked in [Segments.lean](../../lean/OddGreedy/Segments.lean). On each root class the output $G(y)(G(y)+b)/13$ runs bijectively over all residues at one lower precision. Indeed the derivative of the numerator before division is nonzero modulo 13. Each next digit is determined by a linear equation with unit coefficient. Thus there are $4^t$ input classes modulo $13^{2t}$.

**At 11.** The initial step must give $d_1\equiv-16\pmod{11}$. This is $d_0^2\equiv4\pmod{11}$, with two simple roots. Through the first division by 11 these each leave unrestricted digits at one lower precision. For later segments start immediately after an 11, at phase 2 or 6. Again take the next three maps as $G$.

|Phase|Required $G(y)$ modulo 11|Roots|Derivatives in the same order|
|---:|---:|---|---|
|2|3|4, 5|9, 2|
|6|6|1, 3, 6, 8, 10|9, 6, 5, 2, 0|

The last root at phase 6 needs special treatment. For $y\equiv10\pmod{11}$, $G(y)\equiv17\pmod{121}$ since $G'(10)$ vanishes modulo 11. The next value is then $17(17+16)/11\equiv7\pmod{11}$, impossible at the next phase 2 test. Every phase 6 test included in a whole number of blocks is followed by that test. The other roots are simple and again transfer all remaining digits bijectively. Counting the initial two choices, $t$ phase 2 tests and $t-1$ phase 6 tests gives $2\cdot 2^t4^{t-1}=8^t/2$ classes modulo $11^{2t}$. The last two steps following the last 11 require no further division by 11.

**At 2.** Group the steps into pairs starting at an even numerator $a$, followed by odd $b$ and even $c$. From an odd denominator $x$ the quotient must be odd, equivalently $x\equiv a-b\pmod{2a}$. Conditional on that class, $y=x(x+b)/a$ is uniform among odds. Indeed the difference multiplier before division is $x+x'+b$, which is odd. Here uniform means equal counts under refinement by powers of two. Then $D=y(y+c)/b$ lies in the class $b^{-1}\pmod8$. Within either odd class modulo four, $y+y'+c$ has valuation one, so each such class maps uniformly onto that entire class modulo eight. The difference valuations prove these uniformity statements by injectivity on the corresponding finite residue sets of equal size.

Initially $x\equiv13\pmod{16}$ costs a fraction $1/8$ of odd inputs. At each subsequent even numerator $c$ the required class $c-e\pmod{2c}$, where $e$ is the next odd numerator, agrees with $b^{-1}\pmod8$ because $be=143$ and $8\mid c$. Its conditional fraction is $4/c$. Among the remaining $4t-1$ even steps there are $2t$ with $c=16$ and $2t-1$ with $c=8$. The resulting fraction among odds is $1/(4\cdot64^t)$. Precision $10t+2$ suffices. A pair starting at $a$ loses $v_2(a)-1$ digits for arguments agreeing in the required branch, hence ten per block. More explicitly, before the four successive even tests in a block the accumulated losses within that block are $0,2,5,8$. Adding the required precisions $4,5,5,4$ gives a maximum of 12 for one block. This yields $2^{4t-1}$ classes modulo $2^{10t+2}$. Multiplying the three counts proves the theorem. ∎

## 3. A polynomial counting lemma

A set of rational numbers integral at an odd prime $p$ has **branching at most $b$ through depth $k$** if, for every $`0\le j\lt k`$, each occupied class modulo $p^j$ has at most $b$ occupied subclasses modulo $p^{j+1}$. For the phase-zero denominators that survive $k$ four-step segments we have $p=13,b=2$ by §2. In particular this holds below any already fixed string of digits.

**Lemma.** Let $`F\in\mathbb Q[X]`$ have degree $D\ge1$ and suppose the leading coefficient of $F'$ has $p$-adic valuation at most zero. Let $N\ge1$ and $`2\le b\lt p`$. If $T$ has branching at most $b$ through depth $DN$, then in any interval of at most $p^N$ consecutive integers,
```math
\#\{x:F(x)\in T\}\le
\left(1+\frac{p^2D}{b-1}\right)b^N.
```

**Proof.** Partition the integer inputs into classes modulo $p^s$ for depths $0\le s\le N$. For a class with representative $u$ put $R(Z)=F'(u+p^sZ)$. Divide by $p^\lambda$, where $\lambda$ is the minimum valuation of its nonzero coefficients. The resulting polynomial has nonzero reduction modulo $p$. Call the class regular if this reduction is a constant. The definition is unaffected by changing representative, which translates $Z$ by an integer.

At each depth there are at most $D-1$ nonregular classes. In fact the sum of the degrees of all the normalized reductions does not increase with depth. If the reduction of a normalized polynomial $P$ has a root of multiplicity $m$ at $r\in\mathbb F_p$, the coefficient of $Z^m$ in $P(r+pZ)$ has valuation exactly $m$ and higher coefficients have larger valuation. Normalization at the child leaves degree at most $m$. A nonroot gives degree zero. Sum the multiplicities, starting with degree at most $D-1$ at the root. This argument works even when the reduction has repeated roots.

On each one of the $p$ children of a regular class, $F$ multiplies all distances by a fixed factor. Precisely, for distinct $x,y$ there,
```math
v_p(F(x)-F(y))=\lambda+v_p(x-y).
```
To see this, recenter the parent at a representative of this child. Write $F(u+p^s Z)=\sum c_jZ^j$. Then $`v_p(c_1)=s+\lambda`$ and $`v_p(jc_j)\ge s+\lambda+1`$ for $j\ge2$. In the child both arguments in $Z$ are multiples of $p$. After division by their difference, every higher term has valuation at least $`s+\lambda+1-v_p(j)+j-1>s+\lambda`$. This proves the formula. The subdivision prevents cancellation at a critical point.

For such a child at depth $s+1\le N$, count only inputs mapping into $T$. At any further split at depth $j\ge s+1$, distinct child digits give output differences of valuation exactly $j+\lambda$. If this is negative, at most one child is possible by integrality. Otherwise the output digits branch at most $b$ ways, since
```math
j+\lambda\le N-1+(D-1)s\lt DN.
```
Here $\lambda\le(D-1)s$ follows from the leading coefficient of $R$. Consequently this child contributes at most $b^{N-s-1}$ inputs, since an interval of length $p^N$ has at most one integer in each final class.

Stop at the children of the first regular parent on each branch. At depth $s=0$ there is one possible parent. At later depths there are at most $p(D-1)$ candidate parents, as their own parents were nonregular. Thus each depth contributes at most $p^2D b^{N-s-1}$ from stopped children. At most $p(D-1)$ nodes at depth $N$ have no earlier regular parent. For clarity, account for these final nodes together with all children at $s=N-1$, where the bound $p^2D$ already counts *every* child of every remaining parent. Summing $p^2D\sum_{j=0}^{N-1} b^j$ proves the stated bound. ∎

## 4. Consequences for arbitrary initial steps

**Theorem 2.** For a fixed starting numerator $a$, consider reduced inputs $`a/d<2/3`$ with odd $d$ in any interval of $X\ge2$ consecutive integers. The number staying in $`[2,31]`$ for their first
```math
5240+4\cdot 2^{2623}\lceil\log_{13}X\rceil
```
numerator terms is $`O_a(X^{\log_{13}2})`$. This includes every infinite trajectory confined to the interval from the start. The threshold is a theoretical bound and is impractical for direct computation.

**Proof.** Put $N=\lceil\log_{13}X\rceil$. Discard 2,616 terms at either end by the finite-window certificate of [§15](report.md). In the remainder the uncancelled word is forced up to rotation. Advance at most seven further steps to phase zero. This fixes some start index $h\le2623$ and leaves at least $4\cdot2^{2623}N$ transitions. For each possible initial label sequence the new denominator is $F(d)$ for a composition of $h$ quadratic maps in §1. Its degree is $D=2^h$, and its leading coefficient is the reciprocal of a positive integer. Thus the leading coefficient of $F'$ has 13-adic valuation at most zero. The phase-zero denominator belongs to a set branching at most twice through depth $DN$. The lemma bounds the contribution by $O(D2^N)$. Sum over the finitely many allowed initial label sequences, independent of $X$ and of the location of the interval. ∎

**Corollary.** For fixed $a$ the same exponent holds when the bound 31 is imposed only from a fixed step $m$ onward, with a constant depending on $a,m$. For infinite trajectories one can even allow $m=\lfloor c\sqrt{\log_2 X}\rfloor$ and obtain
```math
O_a\left(X^{\log_{13}2+c^2+o(1)}\right)
```
for fixed $c\ge0$. This is sublinear for $`c<\sqrt{1-\log_{13}2}`$. Indeed $a_i\le2^i a$ and each step has fewer than $(2a_i)^2$ pairs $`(r_i,g_i)`$ of raw numerator and possible divisor. There are at most $a^{2m}2^{m(m+1)}$ initial paths. The next at most 2,623 steps contribute a fixed multiplicative constant, and the degree factor contributes at most $2^{m+2623}$. Apply the lemma to each path. A countable union over arbitrary entry times would require another argument.

## 5. Checks, dependencies and limitations

[The local enumeration](../../experiments/OddGreedy/wordCounts.cjs) checked the following numbers of residue classes.

|Complete blocks|At 2|At 11|At 13|
|---:|---:|---:|---:|
|1|8|4|4|
|2|128|32|16|

For one block, combining gives 128 classes modulo 83,759,104. The least positive representative is 121,229. Independent exact subtraction and gcd reduction verified all 128 representatives. The extended [Lean file](../../lean/OddGreedy/Segments.lean) checks the odd-prime tables and the singular calculation. The exact count and the polynomial lemma are prose proofs. Theorem 2 depends on the previously given computational certificate, rerun in both representations. These results neither prove termination for bounded trajectories nor show that a positive integer can realize an infinite word. The local counting argument and polynomial lemma have not been independently refereed or established as new in the literature.

~~~powershell
Get-Content -Raw experiments/OddGreedy/wordCounts.cjs | node -
Get-Content -Raw experiments/OddGreedy/windows.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Segments.lean
~~~

For a separate stress test, [pullbackCheck.cjs](../../experiments/OddGreedy/pullbackCheck.cjs) exhausts all 6,561 residues from 0 through $3^8-1$ for six polynomials. It computes the maximum possible number of inputs accepted by any binary target tree through depth $8D$ by retaining the two largest subtree counts at each split. For $x,x^2,(x^2-1)^2,x^4,x^5,x^4+27x$ the maxima were respectively 256, 511, 737, 511, 256 and 448. In particular the count 511 for the square map shows why simply carrying over the target bound $2^8=256$ through a nonlinear initial history is unsafe. These tests supplement the proof of the lemma.

~~~powershell
Get-Content -Raw experiments/OddGreedy/pullbackCheck.cjs | node -
~~~
