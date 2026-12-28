# How late can a prime divide a denominator in an odd greedy expansion?

17 December 2026 · [Project report](report.md) · [The eight patterns](Recurrence.md) · [JavaScript checks](../../experiments/OddGreedy/primeDelay.cjs) · [Lean checks](../../lean/OddGreedy/PrimeDelay.lean)

## Abstract

Consider a finite run following one of the eight periodic patterns in the [classification through numerator 43](Recurrence.md). We bound the primes dividing each chosen unit denominator in terms of its position in the run. For a prime $p$ outside a fixed finite set, its last possible position is at most $3p+2$ for the seven patterns of length eight. A finite-field argument sharpens this to $`(16+o(1))p/\log_2\log_2 p`$. For the length-two pattern the asymptotic constant is four. The proof checks that successive critical values stay distinct for arbitrarily long compositions of the associated quadratics, then applies a theorem of Juul. We also give an exact finite procedure that finds the last possible position for any eligible prime. The maximum over primes up to 10,000 for the first pattern is 751, counting from zero.

These results concern both long finite examples and hypothetical infinite expansions. They leave [Erdős problem 282](https://www.erdosproblems.com/282) unresolved.

## 1. Results and notation

In an ordinary odd greedy expansion, let $`a_i/d_i`$ be the reduced remainder and let $q_i$ be the least odd integer at least $`d_i/a_i`$. The **chosen denominator** is $q_i$, the denominator of the unit fraction being subtracted. Write $g_i$ for the common factor removed when reducing the new fraction. Then
```math
r_i=a_iq_i-d_i=g_i a_{i+1},\qquad
d_{i+1}=d_iq_i/g_i.
```

Consider a consecutive run of transitions labelled by $`(a_i,a_{i+1},g_i)`$ following any rotation of a row in the table. Index the first transition in the run by zero. Seven rows have $g_i=1$ throughout. In Z the factor on $43\to26$ is 3 and on $26\to43$ it is 1.

|Row|One period of numerators|Excluded primes|
|---|---|---|
|W|8, 11, 16, 13, 16, 11, 8, 13|2, 11, 13|
|A|19, 20, 29, 20, 19, 34, 25, 34|2, 5, 17, 19, 29|
|B|16, 19, 32, 29, 26, 23, 34, 29|2, 13, 17, 19, 23, 29|
|C|23, 24, 25, 36, 23, 30, 37, 30|2, 3, 5, 23, 37|
|D|27, 32, 37, 24, 35, 36, 37, 40|2, 3, 5, 7, 37|
|F|18, 29, 32, 43, 24, 29, 36, 43|2, 3, 29, 43|
|J|16, 19, 32, 21, 34, 43, 24, 29|2, 3, 7, 17, 19, 29, 43|
|Z|43, 26|2, 3, 13, 43|

Write $m$ for the period, and call $p$ eligible if it does not divide $`2\prod_{i=0}^{m-1} a_i g_i`$. Thus the exclusion list depends only on the row. Let $D(p)$ be the largest possible $j$ with $p\mid q_j$, over all phases and all finite runs of that row. The exact realization claim in §2 uses the finite constructions in [Recurrence.md](Recurrence.md). The upper bounds use only the displayed recurrence.

**Theorem 1.** For every row and every eligible prime,
```math
D(p)\le 1+\frac{m(3p+1)}8. \qquad (1)
```
In particular $D(p)\le3p+2$ for W. As eligible primes tend to infinity,
```math
D(p)\le(2m+o(1))\frac{p}{\log_2\log_2 p}. \qquad (2)
```
Equivalently, every eligible prime factor of $q_j$ satisfies
```math
p\ge \left(\frac{1}{2m}-o(1)\right)j\log_2\log_2 j
\quad (j\to\infty).
```
Indeed (1) gives $p\gg j$, which suffices to replace the iterated logarithm in this lower bound.

**Consequence for an infinite W tail.** Every prime factor of $q_j$ would satisfy the bound with $m=8$. Oddness excludes 2. Any 11 or 13 dividing $q_j$ would persist in all subsequent $d_i$, contradicting reduction at the next occurrence of that numerator. The same argument removes all excluded primes for the other six uncancelled infinite patterns. In a finite pattern this argument requires a later occurrence of the corresponding numerator.

For Z, neither 13 nor 43 can occur in a chosen denominator on an infinite tail, since neither divides a cancellation factor. At a descent both $d_i$ and $q_i$ are divisible by 3. Indeed $`43q_i-d_i=78`$ and $`3\mid d_iq_i`$. Their minimum 3-adic valuation is one. At the ascent the denominator $d_i$ retains a factor of 3, so $`26q_i-d_i=43`$ makes $q_i$ a unit at 3. Once the valuation of $d_i$ exceeds one, it stays there and each subsequent descent has $`v_3(q_i)=1`$. Thus the bound applies to all prime factors of $`q_j/g_j`$ on an infinite Z tail with at most one exceptional descent.

By the [earlier classification](Recurrence.md), every hypothetical infinite trajectory eventually confined to numerators below 44 would have one of these tails. In particular, after removing the prescribed cancellation, its least prime factor would grow faster than linearly with the step index. The fixed shift to the beginning of the tail does not affect (2). This strengthens the qualitative conclusion of [§17 of the report](report.md) for these trajectories.

## 2. Turning divisibility into a first visit to zero

In the field $\mathbb F_p$ put
```math
y_i=-d_i/a_i,\qquad c_i=a_i/r_i,\qquad h_i(x)=x-c_i x^2.
```
Since $`q_i=1/c_i-y_i`$, the exact update gives $`y_{i+1}=h_i(y_i)`$. Zero stays zero. If $p\mid q_j$, then $`y_j=1/c_j\ne0`$ and $y_{j+1}=0$. Hence the first zero occurs at time $j+1$. Conversely, a first zero at that time forces $p\mid q_j$. In particular the same eligible prime cannot divide two choices within the run.

The pairs (phase, nonzero residue) through time $j$ are distinct. A repeated pair would give a loop of nonzero states and preclude a first zero. Thus $j+1\le m(p-1)$. This already proves finiteness. For the sharper bounds let $I_{s,k}$ be the image in $\mathbb F_p$ of the composition of the $k$ consecutive maps immediately **preceding** phase $s$, in their chronological order. Each state at time $i\ge k$ lies in the corresponding image. Since all images contain zero,
```math
j+1\le k+\sum_{s=0}^{m-1}\bigl(\# I_{s,k}-1\bigr). \qquad (3)
```

**Realization lemma.** Every first visit to zero in this finite graph is attained by genuine fractions following the row for arbitrarily many further finite steps. More generally one may prescribe such a path for each of finitely many distinct eligible primes, provided the initial phase is the same.

*Proof.* Choose the desired length. By [the local constructions in §3 of the classification](Recurrence.md), the row can be realized through this length starting at the desired phase. To rotate a row, start with an extra complete period and discard the unwanted prefix. At each excluded prime $\ell$, keep the starting denominator fixed modulo $`\ell^{2+\sum_i v_\ell(a_i g_i)}`$ over the desired steps. This preserves every required local divisibility, parity and reduction test, since the map $`d\mapsto d(d+r_i)/(a_i g_i)`$ loses at most $`v_\ell(a_i g_i)`$ digits. At every eligible $p$ impose $`d_0\equiv-a_0y_0\bmod p`$. The Chinese remainder theorem gives infinitely many odd starting denominators satisfying all these requirements, with $`a_0/d_0<2/3`$. No eligible prime divides the denominators of the maps or any reduced numerator. Thus the steps remain integral and reduced, and $`0\lt r_i<2a_i`$ forces the prescribed greedy choices. This proves the claim for each finite length. ∎

The lemma shows why finding one prime whose graph cannot accommodate a late first visit cannot by itself rule out an infinite run. For example one can keep $y_i=0$ at any fixed finite set of eligible primes by including them all in $d_0$. This puts none of them into the $q_i$.

## 3. An elementary linear bound

Take consecutive coefficients $c,d$ and put $A=2-4c/d$ in $\mathbb F_p$. The image $S$ of $h_c(x)=x-cx^2$ has size $(p+1)/2$. It consists of the $z$ for which $1-4cz$ is a square, including zero as a square. The next map identifies $z$ with $1/d-z$. Write $N$ for the number of $z$ for which both members are in $S$. The map $z\mapsto 1-4cz$ turns the pair into $u,A-u$. If $A\ne0$, the equation $v^2+w^2=A$ has at least $p-1$ solutions. Indeed for the quadratic character $\chi$ extended by zero,
```math
\sum_v\chi(v^2-A)=-1
```
by counting $(v-w)(v+w)=A$, so the number of solutions is $p-\chi(-1)$. Each possible $u=v^2$ occurs at most four times. Consequently $N\ge(p-1)/4$. At most one of the $N$ values is fixed by the reflection. It follows that
```math
\#h_d(S)\le(p+1)/2-(N-1)/2\le(3p+9)/8.
```
Applying (3) with $k=2$ gives (1) whenever no adjacent pair has $A=0$.

For consecutive labels $(a,r),(b,s)$ a failure requires $p\mid 2as-br$. These integers are nonzero for every row. The following are all eligible primes dividing at least one such integer.

|Row|Exceptional primes for the two-step argument|
|---|---|
|W|3, 5, 7, 37, 41|
|A|3, 7, 13, 37, 41, 103, 241|
|B|3, 7, 47, 59, 89, 823|
|C|7, 41, 73, 233, 401, 431, 911, 1103|
|D|19, 53, 167, 199, 487, 503, 647, 1511, 1831|
|F|5, 7, 31, 79, 137, 311, 313, 599, 887|
|J|5, 13, 31, 47, 73, 113, 137, 347|
|Z|5, 167, 2207|

[PrimeDelay.lean](../../lean/OddGreedy/PrimeDelay.lean) verifies the divisor lists and computes the three-step images by direct enumeration. In each listed case it checks $`8(1+\sum_s(\#I_{s,3}-1))\le m(3p+1)`$. Equation (3) now proves (1) also in these cases. The graph computation in §5 separately verifies (1) at these primes.

## 4. Why the latest possible position is sublinear in the prime

The following argument uses a finite-field image estimate of [Jamie Juul, Theorem 2.1](https://arxiv.org/pdf/1706.07458#page=5). A key issue is that our maps vary from step to step. We verify the Galois group for a composition of different quadratics before applying the estimate.

### 4.1. Critical values remain distinct

Fix a consecutive string $`h_0,\ldots,h_{k-1}`$ with any initial phase. Consider the $k$ numbers
```math
v_i=h_{k-1}\circ\cdots\circ h_{i+1}\left(\frac1{4c_i}\right),\qquad 0\le i\lt k.
```
They record the value of the composition at each possible stage of first passing through a critical point. The critical point of $h_i$ is $1/(2c_i)$ and its image is $1/(4c_i)$. We first work over the rationals.

**Lemma.** For all eight rows, all phases and every $k$, the $v_i$ are pairwise distinct.

*Proof.* Throughout each row,
```math
1/2\lt c_i<5/2,\qquad c_i<3c_{i-1}.
```
These are finite inequalities checked in [PrimeDelay.lean](../../lean/OddGreedy/PrimeDelay.lean). Immediately before map $h_i$, every earlier critical image $z$ satisfies
```math
0\lt z\le 1/(4c_{i-1})<3/(4c_i).
```
Induct on the number of maps, using the positivity of $h_i$ on $`0\lt z<1/c_i`$ and its maximum $1/(4c_i)$. In addition,
```math
\frac1{h_i(z)}=\frac1z+\frac{c_i}{1-c_i z}>\frac1z+\frac12.
```
Call the age of a critical image the number of maps applied starting with the one producing it. At age one its reciprocal is $`4c_i>2`$. At age at least 17 its reciprocal exceeds $2+16/2=10$.

A collision of two previously different values under $h_i$ requires their sum to be $1/c_i$. If either has age at least 17, that sum is strictly less than
```math
1/10+3/(4c_i)<1/c_i.
```
An old value could also map to the newest critical image, which requires it to equal $1/(2c_i)$. Again age at least 17 makes this impossible. Thus at the first collision both resulting values have age at most 17.

For every final phase, compute the list of the last 17 images by starting with an empty list, applying each successive map to the current entries and adjoining its critical image. A shorter history gives a suffix of the same history and hence a subset of this list. All 17 entries are distinct modulo 65,537 for each row and phase, as checked in Lean. Every denominator is a unit there. Distinctness after reduction implies distinctness over the rationals. [The JavaScript check](../../experiments/OddGreedy/primeDelay.cjs) also compares the critical images modulo 1,000,003 in the coordinate $d$ instead of $-d/a$. The coordinate changes at a given phase are invertible for these tests. ∎

### 4.2. Reduction modulo a growing prime

For a rational number $u/v$ in lowest terms put $H(u/v)=\max(|u|,|v|)$. A critical image at age one has height at most 172. Application of $h_i$ replaces $u/v$ by
```math
\frac{u(r_i v-a_i u)}{r_i v^2}.
```
Since $a_i\le43$ and $r_i\le78$, the new height is at most $121H^2$. After at most $k$ maps, $`\log_2 H<8\cdot2^k`$ by iterating the bound. Thus the nonzero cross determinant between two of the critical images has absolute value less than $2^{1+16\cdot 2^k}$. In particular all critical images remain distinct modulo $p$ whenever
```math
\log_2 p\ge32\cdot2^k. \qquad (4)
```
This argument is uniform over the eight rows and all ending phases. The large constant makes (4) chiefly an asymptotic tool.

### 4.3. The splitting field of a composition

**Lemma.** In odd characteristic, let $`F=h_{k-1}\circ\cdots\circ h_0`$, with each $c_i$ nonzero. If the $k$ critical images above are pairwise distinct, the geometric Galois group of $F(X)-T$ is the full automorphism group of the binary tree of height $k$.

*Proof.* Work over an algebraically closed field $K$ of the given characteristic, with $T$ transcendental. The tree consists of the successive inverse images of $T$, starting with the outermost quadratic. It is a complete binary tree because $T$ is transcendental and each quadratic is separable. The splitting field of $F(X)-T$ contains every level by forward evaluation. The group acts faithfully by tree automorphisms.

The case $k=1$ follows from the nonsquare linear discriminant $1-4c_0 T$. For the induction let $`G=h_{k-1}\circ\cdots\circ h_1`$. Its tree has the full group by induction since its list of critical images omits just $v_0$. Restriction from the full splitting field onto the splitting field of $G(X)-T$ is surjective. The remaining extension adjoins square roots of $1-4c_0 z$ over all roots $z$ of $G(X)-T$.

Set $b=1/(4c_0)$ and $`T_0=G(b)=v_0`$. Every finite critical value of $G$ belongs to the list $`v_1,\ldots,v_{k-1}`$ by the chain rule. Consequently $G(X)-T_0$ has only simple roots. At $T=T_0+u$ they all lift to power series in $`K[[u]]`$ by solving one coefficient at a time using the nonzero derivative. Exactly one lift starts at $b$, and its linear term is $u/G'(b)$. Therefore exactly one discriminant has valuation one in $u$, and all the others are units. Every unit has a square root in $`K[[u]]`$ because $K$ is algebraically closed and 2 is invertible.

In this realization inside $K((\sqrt u))$, changing the sign of $\sqrt u$ fixes every parent root and swaps exactly one pair of children. Restricting to the field generated by the roots yields an element of the Galois group. Conjugating by lifts of the transitive group on parents gives every individual swap at the last level. These generate the entire kernel of restriction for the tree automorphism group. Together with surjectivity, this proves the induction. ∎

Over $\mathbb F_p(T)$ the arithmetic group also acts faithfully on the same tree and contains the geometric group. Hence the groups coincide, and the splitting field has constant field exactly $\mathbb F_p$ by the arithmetic–geometric Galois group exact sequence. The group order is $B_k=2^{2^k-1}$, one independent binary decision per internal vertex. In particular ramification is tame for odd $p$.

### 4.4. Counting reachable residues

Let $f_k$ be the fraction of tree automorphisms fixing a leaf at depth $k$. A root swap fixes no leaf. In the absence of a root swap the two subtree actions are independent, each uniform. Thus
```math
f_0=1,\qquad f_{k+1}=\tfrac12(1-(1-f_k)^2)=f_k-\tfrac12 f_k^2.
```
Since $`1/f_{k+1}\ge1/f_k+1/2`$, one has $f_k\le2/(k+2)$.

Apply [Juul, Theorem 2.1, geometric case](https://arxiv.org/pdf/1706.07458#page=5) with the **entire composition** as the polynomial, degree $2^k$, and iteration index one. The hypotheses were verified above. The theorem counts the projective image, which bounds our affine image from above. For (4) this gives
```math
\#I_{s,k}\le f_k\left(p+6B_k\,2^k\sqrt p\right).
```
For sufficiently large $p$ choose $`k=\lfloor\log_2\log_2 p\rfloor-5`$. Then (4) holds, $B_k\le p^{1/32}$, and the error inside the parentheses is $o(p)$. Substitution into (3) yields
```math
j+1\le k+\frac{2m}{k+2}(p+o(p)).
```
This proves (2). The finite-field estimate is external. The allowance for differing quadratic maps is accounted for by the critical-value and splitting-field arguments.

## 5. Exact computations and independent checks

For each eligible prime up to 10,000 the search started at every phase and every nonzero residue. It computed the maximum attainable step $D(p)$ and the number of starting states that eventually hit zero. Two methods agreed on both counts for each row and prime.

* The forward method uses $`(i,d)\mapsto(i+1,d(d+r_i)/(a_i g_i))`$ modulo $p$, with phases taken modulo $m$. It marks paths reaching zero, cycles avoiding zero and paths leading to those cycles. For each maximum it replays an attaining path via the quotient formula.
* The backward method begins with all zero states. At each earlier phase it solves $x-c_i x^2=y$ by enumerating square roots of $1-4c_i y$. Zero predecessors are omitted and a repeated root is counted once. These layers are disjoint because every nonzero start has a unique first hitting time if it hits at all. A layer at distance $h$ corresponds to a divisor at step $h-1$.

The table gives the maximum over the indicated prime range. Phase zero is the initial position displayed in §1. The final column is the largest ratio over that same range, which can occur at a different prime.

|Row|Primes tested|Maximum $D(p)$|Attaining $p$|Starting phase|$d_0\bmod p$|Maximum $D(p)/p$|
|---|---:|---:|---:|---:|---:|---:|
|W|1,226|751|9,949|2|2,497|11/7|
|A|1,224|712|5,351|6|1,005|12/7|
|B|1,223|904|5,471|6|470|4/3|
|C|1,224|826|9,227|5|4,055|16/11|
|D|1,224|795|6,869|7|16|28/17|
|F|1,225|834|8,761|1|1,277|8/5|
|J|1,222|952|9,151|5|1,952|9/5|
|Z|1,225|367|8,699|0|4,085|3/5|

For W this means that starting with step 752, no eligible prime up to 10,000 can divide $q_j$. Step 751 itself is possible for arbitrarily long finite runs by the realization lemma. The maximum ranges over rotations. For example, the attaining phase for 9,949 starts at the first 16. The lemma prescribes the initial denominator modulo 9,949. It does not assert that the small representative 2,497 alone realizes this history.

**A witness at the cutoff.** Start with $16/d$, where the 860-digit $d$ is the constant `witness` in [PrimeDelay.lean](../../lean/OddGreedy/PrimeDelay.lean). It begins with 709965823411 and ends with 872767906243. [cycleWitnesses.cjs](../../experiments/OddGreedy/cycleWitnesses.cjs) reconstructs it by advancing two steps in a phase-zero construction, preserving its residue modulo
```math
M=16\cdot 11\cdot 13\cdot\left(\prod_{i=0}^7 W_i\right)^{100}
```
and imposing $d\equiv2497\bmod9949$. This input follows W for at least **800 transitions**. Of the 800 chosen denominators, exactly $q_{751}$ is divisible by 9,949.

The script recovers the greedy quotient from a denominator representative, retaining a modulus initially equal to $9949M$ and dividing it by $a_i$ after each step. It checks parity, the full raw numerator and cancellation. Lean instead starts with modulus $9949(16\cdot11\cdot13)^{801}$, dividing by $16\cdot11\cdot13$ at each step. For the target numerator $b$, it checks $d+b\equiv a\bmod 2a$ and $`0\lt b<2a`$. These force the greedy quotient to be $(d+b)/a$. It then checks that $d$ and $q$ are each coprime to $b$. The current modulus is divisible by both $2a\cdot9949$ and $ab$ in both methods, so changing the representative preserves the quotient modulo $b$ and 9,949 as well as the raw numerator. Both next moduli divide the previous modulus divided by $a$. Thus these checks determine all required data of the exact integer trajectory.

**An explicit example.** The reduced input $16/44675013$ follows W from phase 4 for twelve transitions. Full integer subtraction and reduction give the following residues of the chosen denominators modulo 7.

~~~
1 5 3 1 2 3 4 4 4 6 4 0
~~~

This attains $D(7)=11$. The thirteenth choice is outside the scope of this example.

### Reproduction

Run from the repository root using PowerShell, Node.js 20 and Lean 4.36.

~~~powershell
Get-Content -Raw experiments/OddGreedy/primeDelay.cjs | node -
Get-Content -Raw experiments/OddGreedy/cycleWitnesses.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/PrimeDelay.lean
~~~

[PrimeDelay.lean](../../lean/OddGreedy/PrimeDelay.lean) checks the coefficient inequalities, the exceptional prime lists, the three-step inequalities at the exceptional primes and distinctness for the most recent 17 critical values. It also verifies the 800-step example. It uses native evaluation and trusts Lean's compiler. [primeDelay.cjs](../../experiments/OddGreedy/primeDelay.cjs) contains both graph searches, the critical-image cross-check and the direct fraction example. The two graph methods share the input words and label conventions. The arguments from the finite checks to the general result, including the Galois theory, are prose proofs.

## 6. Literature, limitations and next questions

- [Erdős problem 282](https://www.erdosproblems.com/282) gives the underlying termination question. [Pihko, *Remarks on the “Greedy Odd” Egyptian Fraction Algorithm II*](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf) studies prescribed increasing numerator runs.
- [D. R. Heath-Brown, *Iteration of Quadratic Polynomials Over Finite Fields*](https://arxiv.org/abs/1701.02707) proves recurrence bounds of order $q/\log\log q$ for specified starts and maps. Our argument needs a uniform bound for a periodic sequence of different maps.
- [J. Juul, *The image size of iterated rational maps over finite fields*](https://arxiv.org/abs/1706.07458), version 3, Theorem 2.1, supplies the effective image estimate used in §4.4.

Searches for prime factors of odd greedy denominators and related finite-field orbit bounds found no matching application to these patterns. This is a proposed result pending review. The finite-field strategy has established precedents, and priority for the application and constants is uncertain.

The least-prime restriction is compatible with the very fast growth of the chosen denominators. Even a prime forced to exceed a large multiple of the step index can be small compared with $q_j$. Moreover, §2 realizes any finite collection of compatible divisibility histories at eligible primes. A termination proof would need a constraint that survives this flexibility. Two concrete questions are whether the first-visit bound can be made polynomially smaller than $p$, and whether controlling many primes simultaneously as the starting denominator varies can exclude any fixed positive integer from all depths.
