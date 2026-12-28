# Testing one odd greedy start at 2, 11 and 13

[Main report](report.md) · [Local dynamics](ProductRuns.md) · [Fourier estimate](Fourier13.md) · [Lean checks](../../lean/OddGreedy/JointPrimes.lean)

## Abstract

We combine the three prime restrictions on the periodic numerator word $W$ in two ways. Two exhaustive computations exclude every integer $0\le z\le10^{38}$ in the checkpoint coordinate. In this interval a required prime condition fails by index 85. Independently of any cutoff, a Fourier argument bounds the number of possible infinite starts in an interval of length $X$ by $300X^{0.26960}$. The exponent improves slightly on the single-prime estimate, at the cost of a larger constant. Neither argument excludes an isolated start beyond the searched range.

## 1. Definitions and results

Start at the first 13 of $W=(8,11,16,13,16,11,8,13)$, relabel and repeat
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16).
```
For $z\in\mathbb Z_{\ge0}$ set
```math
D_0=205+286z,\qquad q_i=(D_i+a_{i+1})/a_i,\qquad D_{i+1}=D_i q_i.
```
Continue the equations over the rationals. We say a start passes through $j$ if $`v_p(D_i)=0`$ for $0\le i\le j$ at all three primes $p=2,11,13$. The [checkpoint argument](ProductRuns.md#3-an-integer-test-using-only-the-endpoint) reduces the existence of an infinite repetition to finding a start passing forever. The prime products $`A_i,B_i`$ and their ratio $R_i$ are as in [the separation theorem](PrimeGap.md). A first failed index $m$ implies $`R_i<2^{-80}`$ for some $i\le m+127$.

**Theorem 1 (computer-assisted).** No $z$ in the inclusive interval $`[0,10^{38}]`$ passes through 85. Consequently each such start has some $`R_i<2^{-80}`$ with $i\le212$. The excluded interval in $z$ is 200,000 times as long in upper endpoint as in the [previous search](Polynomial.md#5-an-exhaustive-interval-for-the-polynomial). The tests use more transitions. The new result does not enumerate seventh iterates in the larger interval.

**Theorem 2 (uniform bound).** In any arithmetic progression of $X\ge2$ nonnegative integers with step coprime to 286, put $n=\lceil\log_{13}X\rceil$. At most
```math
300 X^{0.26960}
```
starts can keep $R_i\ge 2^{-80}$ for every $0\le i\le4n+138$. This includes all possible infinite starts. The count uses the written [Fourier decay theorem at 13](Fourier13.md#5-decay-of-the-fourier-coefficients) and the local tables. It does not depend on Theorem 1.

**Why the simultaneous requirement matters.** At any fixed depth the three local tests impose conditions modulo powers of distinct primes. Every triple of allowed residues lifts to infinitely many positive integers by the Chinese remainder theorem. At one complete checkpoint period the numbers of choices for $z$ are 16 modulo $2^{10}$, 8 modulo $11^2$ and 4 modulo $13^2$. At depth $t$ there are $512^t$ continuing classes modulo $20939776^t$. These follow from [the local row and lifting calculations](ProductRuns.md#2-computing-one-period). The nested residues of an infinite branch give an ordinary nonnegative integer precisely when the least representatives eventually stop increasing. A joint test gains information by requiring all residues to describe the **same small representative**.

## 2. Three necessary tests

We assume passage through 85 in deriving the filters. A failed filter rules out that assumption. The filters need not imply passage.

**At 2.** Pair successive maps at the letters $b,e,c$, where $e=2^\ell$ is even and $bc=143$. With input $x$ and output $Z$, set $y=x(x+e)/b$ and $Z=y(y+c)/e$. The condition on odd $x$ is exactly $x^2\equiv-143\bmod 2e$. Indeed $b(y+c)=x^2+ex+143$ and $ex\equiv e\bmod 2e$. This gives two classes of $x$ modulo $e$. Within one class the map loses $\ell-1$ binary digits of agreement, and each class maps onto the odd outputs, as in [the binary lifting proof](ProductRuns.md#22-the-prime-2). The losses are $3,2,2,3$ cyclically. Since $D_0=205+2\cdot143z$, the first 22 pairs allow $2^{22}$ classes of $z$ modulo $P=2^{55}$. We subsequently require 32 pairs.

**At 11.** For $k=2,4,8$, require unit denominators through $8k$ and $D_{8k}\equiv7\bmod11$. The residue is forced by the step before that 13 and the next division by 11, since $8k+3\le85$. In fact the [anchor table](ProductRuns.md#2-computing-one-period) gives that unique residue. The modulus for $z$ is $11^{2k}$, since the initial factor 286 supplies one digit and each period divides by 11 twice. We enumerate $64$ allowed classes modulo $H=11^4$, then $4096$ classes modulo $H^2$. The last test uses $11^{16}$.

**At 13.** Put $`e_0=16,e_1=8`$, $`x_k=(D_{4k}+e_{k\bmod2})/13`$. For $k=0,\ldots,21$ these must be integral at 13, since $`x_k=D_{4k+1}/D_{4k}`$. As in [the inverse branch calculation](Fourier13.md#2-inverse-branches-over-the-13-adic-integers), $x_0=17+22z$ and
```math
13x_{k+1}=H_j(x_k),\quad
H_j(x)=F_{f,13}\circ F_{11,f}\circ F_{e,11}\big(x(13x-e)\big)+f,
```
where $F_{a,b}(v)=v(v+b)/a$, $j=k\bmod2$, $e=e_j$ and $f=e_{1-j}$. The two simple roots modulo 13 are $10,11$ at phase 0 and $6,10$ at phase 1. Thus there are $2^{21}$ classes modulo $Q=13^{21}$. Index 85 in the theorem comes from the last of these division conditions. This check alone makes no demand on the residue of the output of that last division.

## 3. Two exhaustive enumerations

Let $Z=10^{38}$, $L=HQ$ and use $P,H,Q$ from §2. The program inputs are fixed in the source. Each enumeration uses only integer arithmetic.

### 3.1. Forward search

[The forward program](../../experiments/OddGreedy/jointSieve.c) lifts binary classes one pair at a time by testing every next block of digits. It computes the 11-adic reductions of $`D_i(D_i+a_{i+1})`$ before division. At 13, after $k$ accepted half periods, let $z_0$ be the current representative modulo $13^k$. The next digit $u$ changes $x_k\bmod13$ by
```math
x_k(z_0+13^k u)-x_k(z_0)\equiv
22u\prod_{i=0}^{4k-1}
\frac{2D_i+a_{i+1}}{a_i/13^{v_{13}(a_i)}}\pmod {13}.
```
This follows by factoring the difference in every update. Before each of the first $k$ divisions the two denominators still agree modulo 13, and the initial difference of $D_0$ is $22\cdot13^{k+1}u$. The final division defining $x_k$ removes the remaining 13. The slope is checked to be nonzero. Hence solving two linear congruences gives all lifts. The computation retains $D_0$ modulo $13^{k+2}$ in this step.

Choose one residue $u\bmod H$ and one $v\bmod Q$. Put
```math
w=v+Q((u-v)Q^{-1}\bmod H),\qquad 0\le w\lt L .
```
Every start in this pair has the form $z=w+Ls$ with $0\le s\le\lfloor(Z-w)/L\rfloor$. For each binary class $x\bmod P$ its only possible shift is
```math
s=(x L^{-1}-w L^{-1})\bmod P.
```
In fact $`Z/L<2^{35}\lt P`$. Group the transformed binary classes into bins of width $2^{35}$. Only the starting bin and the next one, cyclically, need inspection. The exact shift bound is checked before applying the remaining tests. The high block of four digits at 11 is
$\lfloor z/H\rfloor\bmod H=(\lfloor w/H\rfloor+Qs)\bmod H$.

### 3.2. Backward audit

[The second program](../../experiments/OddGreedy/jointAudit.c) starts at an arbitrary odd output class modulo 2 and reverses the 22 binary pairs. With output known modulo $m$, solve $y(y+c)=eZ\bmod me$ on the unique odd branch, one bit at a time. Then solve
```math
(x+e/2)^2=by+(e/2)^2\bmod me.
```
The right side is 1 modulo 8 because $y\equiv-c\bmod8$ and $bc=143$. Lifting the square root congruent to 1 modulo 4 and using both signs gives both classes of $x$ modulo $me/2$. In each lift, adding half the current modulus to the odd root toggles the next bit of its square. Finally undo the affine change to $z$. At 11 the audit computes the quotient before multiplying by the denominator.

At 13 the audit reverses all 21 maps, starting at the unrestricted residue modulo 1. For each phase it first enumerates the two preimages of every target modulo $13^5$ by evaluating $H_j$ modulo $13^6$. For higher precision it lifts $H_j(x)=13y$ by Newton's method, at most doubling the number of known digits at each stage. If $H_j(x)\equiv13y\bmod m$ and $r\mid m$, the required correction $m\Delta$ satisfies
```math
H'_j(x)\Delta\equiv(13y-H_j(x))/m\bmod r.
```
The derivative is a unit. The code uses the derivative multiplied by $16\cdot11\cdot8=1408$ on both sides. Undoing $x_0=17+22z$ yields the required classes.

The audit combines the lists by a sorted cyclic scan. Given residues $u,v$ modulo $H,Q$, respectively, write
```math
V=vH^{-1}\bmod Q,\qquad U=uQ^{-1}\bmod H,\qquad F=HV+QU.
```
Here $`0\le F<2L`$, so parameterize $z=F+L(t-1)$ with $0\le t\le\lfloor Z/L\rfloor+1$. After multiplying by $L^{-1}\bmod P$, the starting point of the cyclic scan of binary residues is
```math
VQ^{-1}+UH^{-1}-1\bmod P.
```
Sorting the first summands makes the starting point monotone apart from a single wrap for each fixed $U$. Thus a moving pointer finds every candidate. The exact endpoints are checked by $L\le F+Lt\le Z+L$.

### 3.3. Arithmetic bounds and results

The binary calculations intentionally use unsigned reduction modulo $2^{64}$ or $2^{128}$. For 32 pairs even ignoring gains of precision, the divisions lose at most $8\cdot14=112$ bits. Binary inversion by $x\mapsto x(2-ax)$ doubles the precision for odd $a$. The shorter backward lifts use moduli at most $2^{57}$, and require only low bits. The 11-adic modulus never exceeds $`11^{17}<2^{59}`$. The initial reduction of $z$ is done before multiplication by 286 at 11.

At 13 the forward search uses at most $`13^{22}<2^{82}`$ and splits a large argument into two limbs in base $13^{11}$. The square of the high limb times $13^{22}$ vanishes at the working modulus. The retained terms fit in 128 bits since $`3\cdot13^{33}<2^{128}`$. The audit uses three limbs in base $13^7$ for products modulo divisors of $13^{21}$. Products of two limbs fit in 64 bits and the retained terms use fewer than 128 bits. When $m\le2^{63}$ a direct 128-bit product suffices. Larger CRT products are reduced or split before multiplication. In the audit $`F+Lt\lt Z+3L<2^{128}`$, and the forward reconstruction never exceeds $Z$. The product $PL$ need not be stored.

| Filter | Forward | Backward |
|---|---:|---:|
| Binary list modulo $2^{55}$ | 4,194,304 | 4,194,304 |
| List modulo $13^{21}$ | 2,097,152 | 2,097,152 |
| List modulo $11^4$ | 64 | 64 |
| List modulo $11^8$ | 4,096 | 4,096 |
| Joint interval count using $2^{55},13^{21},11^4$ | 431,992,247 | 431,992,247 |
| Also passing the $11^8$ filter | 1,887,315 | 1,887,315 |
| Also passing 32 binary pairs | 59 | 59 |
| Also passing the $11^{16}$ filter | 0 | 0 |

The two lists of 59 integers agree exactly after sorting. The [Lean file](../../lean/OddGreedy/JointPrimes.lean) contains these inputs. Its kernel replays them from the original recurrence, retaining the product of all remaining divisors times 286. Each of these 59 has a nonunit by index 51. Other starts are removed by earlier filters which can inspect as far ahead as index 85. Thus the exhaustive conclusion uses 85, giving $85+127=212$ for the low ratio.

Lean's **local_checks** also verifies all three preliminary conditions for every finalist and rejection by the last test at 11. It writes $D=u/v$ locally with $p\nmid v$. For a step from $a$ to $b$, put $c=p^{v_p(a)}$ and update the pair to
```math
\left(u\frac{u+bv}{c},\,v^2\frac ac\right).
```
The test requires the division to be exact and the new numerator to remain a unit. Each prime is checked separately, so a prior failure at 11 cannot conceal an error in the test at 13. This proves Theorem 1 subject to the enumerations.

## 4. An estimate without a search cutoff

The challenge is to combine the local sets without paying for every combination separately. The 13-adic condition supplies Fourier decay, while the other two primes supply a small support. The following finite estimate quantifies the gain.

Let $Q=13^n$ and let $P$ be any positive integer prime to 13. Put $\delta=1/1152$. Suppose $\mu$ is a probability distribution on residues modulo $Q$ such that
```math
|\widehat\mu(h)|\le \frac76 Q^{-\delta} 13^{\delta v_{13}(h)}
\qquad (h\ne 0 \text{ an integer}).
```
Here $\widehat\mu(h)=\mathbb E_{x\sim\mu}\exp(2\pi \mathrm i hx/Q)$. At nonzero multiples of $Q$ the right side is at least 1. Let $\nu$ be uniform on any $B$ residues modulo $P$. Let $\sigma$ be the distribution modulo $PQ$ formed by combining independent samples of $\mu,\nu$ by the Chinese remainder theorem.

**Lemma.** For $`I=\{0,\ldots,Q-1\}`$ we have
```math
\sigma(I)\le\frac2P+\frac{13 Q^{-\delta}}{\sqrt B}.
\qquad (1)
```

**Proof.** A character at frequency $h$ factors as
$\widehat\sigma(h)=\widehat\mu(hP^{-1})\widehat\nu(hQ^{-1})$, using inverses in the appropriate residue rings. The first bound is unchanged by the unit multiplier. Put $`J=\{0,\ldots,2Q-2\}`$. The number of representations $j-i$ modulo $PQ$ with $j\in J,i\in I$, divided by $Q$, majorizes the indicator of $I$. Indeed each $k\in I$ has the $Q$ pairs $(k+i,i)$. By character orthogonality the zero-frequency contribution is $(2Q-1)/(PQ)$. For $`0<|h|\le PQ/2`$, a geometric sum over a consecutive interval of length $L$ is bounded by $\min(L,PQ/(2|h|))$. Thus the product of the two interval sums is bounded by $2Q^2 w(h)$, with $w(h)=\min(1,P/|h|)^2$.

Allow both signs and extend the positive sum to infinity. The error above the zero-frequency contribution is at most
```math
\frac4P \frac76 Q^{-\delta}
\left(\sum_{h\ge1} w(h)13^{2\delta v_{13}(h)}\right)^{1/2}
\left(\sum_{h\ge1} w(h)|\widehat\nu(hQ^{-1})|^2\right)^{1/2}.
```
The first sum is at most
```math
\sum_{a\ge0}13^{2\delta a}\sum_{k\ge1} w(13^a k)
\le 2P\sum_{a\ge0}13^{-(1-2\delta)a}<26P/11.
```
For the middle inequality integrate the decreasing function $w$ on the positive half-line. For the final one use $`13^{2\delta}<2`$. In the second sum each full block of $P$ frequencies has unweighted sum $P/B$ by orthogonality. The first block has weights at most 1 and subsequent blocks have weights at most $j^{-2}$ for $j=1,2,\ldots$. The sum is at most $3P/B$. Since $`4(7/6)\sqrt{78/11}<13`$, this proves (1). $\square$

**Proof of Theorem 2.** Choose
```math
P_0=2^{10}11^2=123904,\qquad B_0=16\cdot8=128,\qquad
t=\left\lceil\frac{\delta\log Q}{\log(P_0/\sqrt{B_0})}\right\rceil,
\qquad P=P_0^t,\quad B=B_0^t.
```
Use the $B$ allowed residues in $t$ continuing periods at 2 and 11. At 13 use the $2^n$ leaves through $n$ half periods. The necessary conditions follow from passage through $\max(8t+3,4n+1)$. Indeed the three extra steps suffice for the terminal anchor at 11. Since $`P_0/\sqrt{B_0}>13`$, $t\le1+n/1152$ and the maximum is at most $4n+11$. A start avoiding a low ratio through $4n+138$ must pass through that index $4n+11$ by §1.

Index the given progression from zero. Its step is a unit at all three primes, so we can pull both sets of residues back to indices. The affine input $17+22z$ at 13 is also a unit affine change there. The [Fourier bound](Fourier13.md#5-decay-of-the-fourier-coefficients) holds for the resulting uniform measure $\mu$, since unit affine changes preserve the frequency valuations. At 2 and 11 we only use the support size. Every surviving index is in $I$ since $X\le Q$. All $2^n B$ atoms have equal mass. By (1) the number is at most
```math
Q^d\big(2B/P+13Q^{-\delta}\sqrt{B}\big),\qquad d=\log_{13}2.
```

Put $`c=\log B_0/\log P_0`$ and $\alpha=(1-c)/(1-c/2)$. The ceiling defining $t$ gives $B/P\le Q^{-\delta\alpha}$ and $`Q^{-\delta}\sqrt B\le\sqrt{128}\,Q^{-\delta\alpha}`$. With $\eta=d-\delta\alpha$ and $`Q<13X`$, our bound is less than
```math
300 X^\eta,\qquad \eta=0.26959651\ldots<0.26960.
```
For the final comparisons use $13^d=2$, $`13\sqrt{128}<148`$, $`c<5/12`$, $`\alpha>14/19`$ and $`d<237/877`$. The integer comparisons are checked in Lean. This proves Theorem 2. $\square$

The previous exponent was about $0.26960413$. This slight gain is asymptotic. The previous constant of 6 is better than 300, its time bound differs, and it also allows more choices of progression step. The proof here shows why using roughly equal numbers of periods at all three primes would be wasteful in (1). Only a small amount of extra precision at 2 and 11 can be paid for by the available Fourier decay.

## 5. Reproduction, scope and open question

From the repository root in PowerShell with the project's Lean toolchain, use the following commands. The two C programs require 64-bit unsigned long long and unsigned 128-bit arithmetic. Without the optional PRINT_FINALISTS definition they print the counts and any final hits. With it the output includes each of the 59 candidates before the last filter.

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/JointPrimes.lean
if ($LASTEXITCODE -ne 0) { throw "Lean check failed" }
.\.elan\bin\leanc -O3 -std=c11 -Wall -DPRINT_FINALISTS experiments/OddGreedy/jointSieve.c -o .lake/jointSieveList.exe
if ($LASTEXITCODE -ne 0) { throw "Forward compile failed" }
.\.elan\bin\leanc -O3 -std=c11 -Wall -DPRINT_FINALISTS experiments/OddGreedy/jointAudit.c -o .lake/jointAuditList.exe
if ($LASTEXITCODE -ne 0) { throw "Backward compile failed" }
.\.lake\jointSieveList.exe | Set-Content -Encoding ascii .lake/jointSieveList.txt
if ($LASTEXITCODE -ne 0) { throw "Forward sieve failed" }
.\.lake\jointAuditList.exe | Set-Content -Encoding ascii .lake/jointAuditList.txt
if ($LASTEXITCODE -ne 0) { throw "Backward audit failed" }
$src=Get-Content -Raw lean/OddGreedy/JointPrimes.lean
$expected=[regex]::Matches($src,'[0-9]{30,}') | ForEach-Object { $_.Value } | Sort-Object
if ($expected.Count -ne 59) { throw "Wrong number of Lean inputs" }
$counts="4194304,2097152,64,4096,431992247,1887315,59,0"
foreach ($name in @('.lake/jointSieveList.txt','.lake/jointAuditList.txt')) {
  $rows=Get-Content -LiteralPath $name
  $found=$rows | Where-Object { $_ -match '^[0-9]{30,}$' } | Sort-Object
  if (($found.Count -ne 59) -or (Compare-Object $expected $found)) { throw "Mismatched finalists" }
  $stats=$rows | Where-Object { $_ -notmatch '^[0-9]{30,}$' }
  if (($stats -join ',') -ne $counts) { throw "Mismatched counts" }
  Write-Output "$name matches all counts and 59 Lean inputs"
}
~~~

For these fixed outputs the large integers are the candidates and the eight small integers are the stage counts in the order of the table. The comparison sorts decimal strings, so it does not rely on a fixed-width integer parser.

**Verification boundary.** [JointPrimes.lean](../../lean/OddGreedy/JointPrimes.lean) checks the individual candidates, the elementary modular shift lemma and numerical inequalities. It does not verify the C loops or prove the Fourier estimates. The two programs use different traversals and matching algorithms but share the mathematical filters and were run with the same compiler. These are internal cross-checks. No external replication or priority claim is made.

**Remaining gap.** The finite exclusion shifts the lower bound for a hypothetical ordinary starting integer. The counting theorem still permits a very sparse exceptional set. In particular its upper bound increases with $X$. To rule out infinite repetition one must show that no infinite sequence of compatible classes has an eventually constant least representative, or otherwise exclude every such integer. Neither Chinese remaindering alone nor (1) proves this.
