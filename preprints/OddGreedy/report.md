# Sharp frequency bounds and periodic numerator patterns in odd greedy Egyptian fractions

Research note · 15 December 2026 · Updated 19 December 2026

## Abstract

In any block of $L$ nonunit remainders of the ordinary odd greedy algorithm, the number $H$ of reduced numerators at least 16 satisfies $L-4H\le17$. Both constants are sharp. We strengthen this result by counting departures from the eight-step word $W=(8,11,16,13,16,11,8,13)$. If $E$ counts transitions outside the uncancelled cyclic edges of $W$, then $6(L-4H)+E\le134$. Exactly one labelled word attains equality. The sharp constant drops to 111 when the block is followed by four more nonunit terms. Every hypothetical infinite trajectory at the limiting frequency $1/4$ must have the same limiting frequencies of all fixed finite blocks as $W$.

We also classify the eight primitive words with numerator ceiling 43 admitting arbitrarily many finite repetitions. The smallest pair admitting arbitrarily long finite alternation is 43 and 26, with a cancellation by three. A separate argument shows that almost all chosen denominators on an infinite trajectory would introduce a prime. For the eight patterns we also bound how late a prime can divide a chosen denominator. Sections 19–27 give the counting results, the limits of the prime argument and the latest computer-assisted proofs. These are proposed contributions subject to independent review. The varying inputs in the constructions leave Erdős problem 282 unresolved.

**Guide to the latest results.** The [classification paper](Recurrence.md) gives the eight possible periods. [Section 21](#21-stability-of-the-one-quarter-bound) contains the sharp inequalities and the smallest equality example, $12/3217423591$. [Section 22](#22-counting-near-extremal-blocks-with-no-numerator-ceiling) counts unusually long runs near the lower frequency bound. The [prime factor paper](PrimeDelay.md) gives a quantitative restriction on every late step. [Section 2](#2-selected-conjecture-and-previous-work) gives the precise greedy rule.

## 1. Problem selection and status audit

I searched the Erdős Problems database, MathOverflow, arXiv, journal papers, preprints and secondary indexes. The table doubles as an annotated bibliography for the shortlist. Scores from 1 to 5 estimate tractability, room for originality, significance and prospect of partial progress, in that order. Ranking favors concrete partial progress. Each appears open in the sources found. Dates and search coverage vary, and absence of a solution in these searches cannot certify open status. Some database pages were available only through indexed excerpts. The last several candidates are considerably more active or harder than the first.

|Rank|Conjecture and source|Scores|Possible experiment and status caveat|
|---|---|---|---|
|1|[Odd greedy termination, #282](https://www.erdosproblems.com/282), §2 below|4/5/4/5|Search periodic numerator words. [Recent working report](https://www.erdosproblemaday.com/report/282) gives finite verification. Convention matters.|
|2|[Bermond](https://mathworld.wolfram.com/BermondsLobsterConjecture.html) — every tree within distance two of a path admits a bijection to 0 through its edge count with distinct absolute edge differences|3/4/4/4|Enumerate branch types and splice labels. The index reports a 2026 subcubic case.|
|3|[Integer complexity](https://arxiv.org/abs/1606.03635) — forming 2^k from ones using addition and multiplication costs 2k ones for k positive|3/3/4/4|Prune expression trees by defect. The linked result covers k through 48 even with extra powers of three. Lower status confidence given the age of this source. [Additional project listing](https://github.com/BrettKnox/open-problems-lab).|
|4|[Erdős–Selfridge](https://arxiv.org/abs/2607.25628) — no finite family of residue classes with distinct odd moduli greater than one covers the integers|2/4/5/4|Search prime supports with finite certificates. Recent lcm exclusions are partial.|
|5|[Primary pseudoperfect numbers, #313](https://www.erdosproblems.com/313) — infinitely many integers m greater than one satisfy 1/m plus the sum of 1/p over prime divisors p equal to one|2/5/3/3|Search extensions of prime sets by factoring residual equations. Database marks open.|
|6|[Frankl](https://arxiv.org/abs/2610.02295) — a finite union-closed family of finite sets with a nonempty member has an element in at least half its sets|2/3/5/4|Enumerate minimal generators. Recent frequency bounds address the general case partially.|
|7|[Lehmer](https://arxiv.org/abs/2612.18460) — no composite n has φ(n) dividing n−1|2/3/4/3|Sieve compatible prime supports. December preprint describes it as open.|
|8|[Giuga](https://mathworld.wolfram.com/GiugaNumber.html) — for n greater than one, the sum of j^(n−1) over 1 ≤ j < n is −1 modulo n only for primes|2/3/4/3|Intersect Giuga and Carmichael conditions. [Recent bound study](https://hexagonmath.org/pdf/2612.00263v1) concerns hypothetical counterexamples.|
|9|[Lonely runner](https://arxiv.org/abs/2609.02604) — for any k distinct positive integer speeds there is a real time t when each speed times t has distance at least 1/(k+1) from the integers|1/3/5/3|Search near-extremal speed sets. The cited result treats fourteen runners. The general question is the candidate.|
|10|[Erdős–Moser](https://arxiv.org/abs/2611.28637) — no integers m ≥ 2, k ≥ 2 satisfy the sum of j^k for 1 ≤ j < m equal to m^k|1/3/4/3|Test continued-fraction and congruence filters. Recent work excludes further indices.|

## 2. Selected conjecture and previous work

For coprime integers $`0\lt a\lt d`$ with $d$ odd, put $x_0=a/d$. While $`x_i>0`$, define
```math
q_i=\min\{q\in 2\mathbb N+1:q\ge 1/x_i,\ q\notin\{q_0,\ldots,q_{i-1}\}\},\qquad
x_{i+1}=x_i-1/q_i.
```
Here the odd integers start at one. **Conjecture** — some $x_i=0$. This is the distinct version of Stein's question recorded by Erdős and Graham [1,2]. Existence of odd Egyptian representations alone does not control the greedy choices [3]. The question also appears in [4].

All constructions below start below $2/3$. In this range the ordinary rule allowing reuse gives the same choices. For $q=3$ the remainder is below $1/3$. For $q\ge5$ it is less than $`2/(q(q-2))<1/q`$. Thus choices strictly increase. For larger inputs the distinct rule can keep forcing choices even after the remainder drops below $2/3$. As long as the remainder after each choice $q$ is at least $1/q$, the next choice is $q+2$. This cannot persist indefinitely since the sum of reciprocals of consecutive odd integers diverges. Once the remainder is positive and below $1/q$, the ordinary choice is larger than $q$ and unused, and the two rules agree thereafter. We analyze ordinary steps in this small-remainder regime.

Pihko [5,6] studied numerator parity and constructed long successive increases, including runs from 2 through $p-1$ followed by 1 for odd primes $p$. Brown [7] describes factorial examples and modular computation. Recent online investigations [2,8] discuss finite searches and how long climbs end. These examples rule out a universal fixed-time descent argument. They leave a different issue — can long survival occur while using only two numerator values? The following results address that issue. They do not imply that the whole trajectory stays bounded after the specified prefix.

## 3. Local arithmetic and necessity

Write $x=a/d$ in lowest terms. For the least eligible odd $q$ let $r=aq-d$. Then $`0\le r<2a`$. Conversely this interval and oddness characterize the choice. At a nonterminal step set $g=\gcd(r,dq)$, $b=r/g$ and $e=dq/g$. The new reduced fraction is $b/e$. Thus
```math
d=aq-gb,\qquad e=dq/g,\qquad gb<2a.
```
The factor $g$ is odd, $a,b$ have opposite parity and $\gcd(a,gb)=1$. For a return to numerator $a$ with choice $s$ and cancellation $h$, substitution of $e=bs-ha$ gives
```math
gb(q+s)=a(q^2+gh). \qquad (1)
```

**Theorem 1.** Let $`A>B>1`$. Arbitrarily long prefixes $A,B,A,B,\ldots$ occur for reduced inputs below $2/3$ exactly when
```math
\begin{gathered}
A<2B,\quad 3B<2A,\quad (A,B)=1,\quad AB\equiv2\pmod4,\quad 3\nmid AB,\\
z^2\equiv-3\pmod{AB}\ \text{is soluble}. \qquad (2)
\end{gathered}
```
The same criterion applies to arbitrarily long internal blocks in the small-remainder regime.

*Necessity.* For a return, $`gh<4`$ by multiplying the two step bounds. Hence $gh=1$ or 3. If the center $b$ is even, $a$ is odd and the left side of (1) is divisible by four. An odd square is 1 modulo eight, ruling out 1 and forcing $v_2(b)=1$ when $gh=3$. The ascending edge always has factor one since $`hA<2B`$ for an ascent with factor $h$. Every interior descending edge touches an even vertex that is the center of a return, so its factor is three. This proves both strict inequalities and the parity condition. At a descent $d=Aq-3B$, hence $3\nmid A$. Since $3\mid dq$, both $d$ and $q$ are multiples of three. Consequently $3\mid e$, so $3\nmid B$ by reduction. Use (1) at both kinds of interior centers with product three. Coprimality gives roots of −3 modulo each center, hence modulo their product by CRT. Only interior edges were used, avoiding any assumption on the two boundary cancellations. ∎

An equivalent prime test is that all odd primes dividing $AB$ are 1 modulo 3, alongside the other conditions. Indeed for odd $p\ne3$ a square root of −3 gives a nontrivial cube root of unity via $(-1+z)/2$, and conversely. The multiplicative group modulo $p$ is cyclic. Each of the two roots lifts uniquely through prime powers since $2z$ is a unit, by expanding $(z+t p^k)^2$ modulo $p^{k+1}$. Thus for an eligible odd part $m$ the number of roots is $R(m)=2^{\omega(m)}$, including $R(1)=1$.

## 4. Construction and exact counts

Put $a_i=A,B,A,B,\ldots$ and $g_i=3,1,3,1,\ldots$ starting at zero. Let $m_i$ be the odd part of $a_{i+1}$. Start with $q_0\equiv3\pmod6$. At test $i$ require
```math
q_i^2+3\equiv0\pmod{m_i},\qquad
q_{i+1}=\frac{a_i(q_i^2+3)}{g_i a_{i+1}}-q_i. \qquad (3)
```
By (2) the quotient before subtraction is even since $`v_2(q_i^2+3)=2`$. At even indices $3\mid q_i$, so the division by three is legal and $q_{i+1}\equiv A/B\pmod3$. At odd indices the next residue is $B(A/B)^2/A-A/B=0$ modulo three. This proves integrality and parity inductively. All modular fractions here use invertible denominators after the indicated exact divisions.

**Lifting lemma.** After $L$ tests the surviving initial choices comprise exactly
```math
\prod_{i\lt L}R(m_i)\quad\text{classes modulo}\quad M_L=6\prod_{i\lt L}m_i.
```
For each such class, the $m_L$ refinements modulo $M_{L+1}$ produce every residue of $q_L$ modulo $m_L$ exactly once.

*Proof.* The initial class is 3 modulo 6. Compare inputs differing by $M_L t$. For an odd prime $p\mid AB$ write $v=v_p$, $e=v(AB)$. At step $j$ the difference is multiplied by
```math
\frac{a_j(q'_j+q_j)-g_j a_{j+1}}{g_j a_{j+1}}. \qquad (4)
```
If $p\mid a_j$ this factor is a unit. If $p\mid a_{j+1}$ and the arguments agree modulo $p^e$ at a successful test, the numerator is a unit since the common root is nonzero modulo $p$. The valuation drops by exactly $e$. Therefore the initial difference has enough precision for every earlier test, losing exactly the powers budgeted by the preceding factors $m_j$. This is an induction over $`j\lt L`$ for all primes together, with parity and three handled separately above. At stage $L$ the difference has valuation $v_p(t)$ for each $p\mid m_L$ when $t\ne0$. Two different refinements thus cannot coincide modulo $m_L$. Equal finite sizes give bijectivity, including the singleton case. Selecting the root residues proves the count by induction. ∎

*Proof of sufficiency.* Choose any surviving class for $L\ge2$ and take $q_0$ sufficiently large and positive. Set $`d_i=a_iq_i-g_i a_{i+1}`$. Equation (3) gives $`d_{i+1}=d_iq_i/g_i`$. Initially $d_0$ is odd, coprime to $A$ and greater than $3A/2$. The strict bounds in (2) make $q_i$ the greedy choice whenever $d_i$ is the current denominator. The new denominator is odd and integral. It is coprime to $a_{i+1}$ because $q_i$ is a unit there by the root test and oddness, $`d_i\equiv a_iq_i`$ there and $g_i$ is invertible there. Hence cancellation is exactly $g_i$. Positivity follows from the positive raw numerator, and the fractions decrease. This realizes $L$ transitions, proving Theorem 1. ∎

**Theorem 2 (prefix frequency).** For $L\ge2$, specify $L$ alternating transitions with the above cancellation factors. Up to the lower cutoff on $d_0$, their starting denominators form exactly
```math
\varphi(m_{L-1})\prod_{i\lt L-1}R(m_i)
\quad\text{classes modulo}\quad A M_L. \qquad (5)
```
Indeed (1) forces the first $L-1$ tests, and the last transition needs precisely a unit $q_{L-1}$ modulo $m_{L-1}$. To see this, $`d_{L-1}=a_{L-1}q_{L-1}-g_{L-1}a_L`$ already holds, the prescribed division is integral by the three-adic calculation, and reduction is exact iff $q_{L-1}$ is coprime to $a_L$. Apply the bijection and the affine map $`d_0=Aq_0-3B`$. For $A$ odd and even $L$ all descending edges touch internal even centers, so (5) counts the entire alternating prefix without prescribing factors.

For infinite alternation from $A$, every descending edge except possibly the first is forced. For the exceptional case discard the first two steps. More explicitly, when $A$ is even and the first factor is one, the first return has product one and (1) implies $q_0^2+1\equiv0\pmod B$. The tail starts at $d_2$. Its zero density alone would not justify pulling it back through a polynomial. Instead consider the inputs starting with the forced pattern. Their density tends to zero by (5) since $`R(m)\lt m`$ for every eligible $`m>1`$ and at least one odd part exceeds one.

For the exceptional first factor one, put $p\mid B$ an odd prime (here $B$ is odd and greater than one). Work modulo powers of $p$. The map from $q_0$ to $q_2$ is the nonconstant rational polynomial
```math
F(X)=B(Y^2+3)/A-Y,\qquad Y=A(X^2+1)/B-X.
```
The tail's possible $q_2$ residues modulo $p^{ke}$, $e=v_p(B)$, number at most $2^k$ by the same difference argument (4) applied only at $p$ through $k$ tests centered at $B$. At intervening centers the multiplier is a unit. Thus this subset of $p$-adic integers has Haar measure zero. A nonconstant rational polynomial pulls such a set back to a null set. Indeed away from the finitely many derivative zeros, on each sufficiently small ball the divided difference has constant nonzero absolute value by continuity, so distances scale by a fixed factor. Cover by countably many such balls and add the finite exceptional set. For natural density, pull back the nested finite unions of residue balls at each depth. These preimages in the $p$-adic integers are clopen, hence finite unions of residue classes, and their measures decrease to zero by continuity from above. This bounds the upper density of integer inputs by zero. The affine transformation to $d_0$ preserves null density. This proves the stated zero-density assertion for starts at $A$. The same argument for starts at $B$ discards the first ascent, using $F(X)=B(X^2+3)/A-X$ for that ascent if the following descent has factor three, and choosing any odd prime dividing $AB$ for the forced tail. The following descent is internal and therefore forced.

There are infinitely many eligible pairs. Take $A=7^u$ and $B=2\cdot13^v$. The fractional parts of $u\log_{13}7$ are dense by irrational rotation (irrationality follows from unique factorization), so $`3<7^u/13^v<4`$ infinitely often. All other conditions follow immediately.

## 5. Experiments and adversarial checks

**Minimum.** The finite filter (2) through $A=43$ leaves only $(43,26)$. Direct checks give $13^2+3=4\cdot43$ and $6^2+3=3\cdot13$. The even part adds only a parity condition. There are 26 eligible pairs through $A=149$. The first five are $(43,26),(49,26),(61,38),(62,37),(67,38)$.

**Reproduction.** The adjacent files use Node.js 20.16.0 and Lean 4.36.0 with Std. From the repository root in PowerShell run

~~~powershell
Get-Content -Raw experiments/OddGreedy/check.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Minimal.lean
~~~

The JavaScript uses BigInt throughout the fraction arithmetic. The first engine follows (3) with decreasing modular precision. At each division by $`g_i a_{i+1}`$ it discards that factor from a modulus initially $`(6\,\mathrm{odd}(A)\,\mathrm{odd}(B))^{L+1}`$, sufficient for every division. The second engine takes the ceiling of the exact reciprocal, adjusts parity, subtracts and reduces by gcd. It checked six transitions for every six-test representative of all 26 pairs. For $(43,26)$ the 64 six-test classes modulo 1,048,061,274 in $q_0$ gave a smallest representative denominator of 1,883,554,593. This is a minimum for these stronger tests only.

A third calculation avoids (3). It stores $d$ modulo $M=(2\cdot43\cdot26\cdot3)^{101}$ and computes the raw numerator as the least nonnegative residue of $a-d$ modulo $2a$. At each of 100 steps the code checks $ar\mid M$. Hence $q=(d+r)/a$ is known modulo $r$, so the gcd is exact. Dividing the modulus by $2\cdot43\cdot26\cdot3$ each time is safe since $ag$ divides this factor on the verified path. The resulting denominator is therefore correct modulo the new modulus. It verified 100 transitions starting at 43 over the denominator

~~~
6465480371109907272350165867461299879132802299992268484644825691813739941005482108214167127478382760684324582652909681928039508478468677945
~~~

The exact engine also verified its first ten transitions. These are independent arithmetic implementations within one script, not external replication. The Lean kernel checked the explicit list filter through 43 and the odd-square congruence modulo four. It did not check the classification proof, lifting, or density arguments.

**A failed strengthening.** Extending the six-test representatives by one more transition gave numerator 2 in four cases instead of 26. A root at one stage does not guarantee a unit at the next. This prompted the final unit condition in (5). Exhausting the final 43 refinements per surviving class by direct subtraction yielded the following counts for $(43,26)$.

|Transitions|Refinements after earlier tests|Successful|Prediction|
|---|---:|---:|---:|
|2|86|84|84|
|4|344|336|336|
|6|1376|1344|1344|

## 6. Approaches, limits and further work

1. **Direct descent.** The exact estimate $`b<2a`$ leaves room for growth. Even $2/7$ gives $3/35$. Pihko's runs defeat fixed-time descent, and Theorem 1 defeats a uniform bound on time spent alternating between two fixed values.
2. **Extremal return argument.** Multiplying the two inequalities compresses the possible cancellation products to 1 and 3. It fails to exclude 3 because a descending step can share a factor with both denominator factors.
3. **Modular obstruction.** Odd squares eliminate all uncancelled returns about an even center. Roots of −3 survive the corrected test. Local compatibility alone does not show those choices coexist over long paths.
4. **Inductive lifting.** The difference quotient in (4) resolves coexistence. The price is a growing modulus. Each longer prefix may require a different rational input.
5. **Computational falsification.** Direct fraction iteration found the terminal-unit issue above. Losing precision under division makes fixed-modulus simulation unreliable, which motivated the decreasing budget.
6. **Measure and dynamics.** The zero-density result rules out a positive-density source of alternating counterexamples. Nested residue classes give profinite limits, which need not be ordinary positive integers. Even one such integer would matter. Density cannot exclude it.

**Next questions.** Can one exclude ordinary integers from the infinite lifting tree for 43 and 26? A separate problem is to classify longer periodic words, where the product of all cancellations over a period of length $t$ is less than $2^t$ by telescoping. This gives a finite initial filter for each fixed word. A third direction is to quantify the least denominator giving $L$ transitions. Formula (5) gives an exponential upper bound, with no matching lower bound here.

**Confidence and priority.** I have high confidence in the two-step identity and finite checks. The classification and counting proofs are mathematical arguments offered for review. The density extension, especially the first-edge exception, merits separate checking. Searches for odd greedy cycles, bounded or alternating numerators, the pair 43 and 26, and Pihko's work found long increasing runs and modular experiments, but no matching classification. This is evidence of possible novelty only. I have no priority determination or external referee report. No computation here detects nontermination.

## 7. Bibliography for the selected problem

1. P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory* (1980), p. 30, as discussed with a source link in [2]. See also [T. Bloom, Erdős Problem 282](https://www.erdosproblems.com/282).
2. [Erdős Problem 282, Greedy odd unit fractions](https://www.erdosproblemaday.com/report/282), online working report. Secondary account of the convention and finite searches.
3. [David Eppstein, Algorithms for Egyptian Fractions](https://ics.uci.edu/~eppstein/numth/egypt/approx.html), discussion of restricted denominators.
4. [MathOverflow, Not especially famous, long-open problems which anyone can understand](https://mathoverflow.net/questions/100265/not-especially-famous-long-open-problems-which-anyone-can-understand/501379), community discussion.
5. J. Pihko, [Remarks on the “Greedy Odd” Egyptian Fraction Algorithm](https://www.fq.math.ca/Scanned/39-3/pihko.pdf), *Fibonacci Quarterly* 39 (2001), 221–227.
6. J. Pihko, [Remarks on the “Greedy Odd” Egyptian Fraction Algorithm II](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf), *Fibonacci Quarterly* 48 (2010), 202–208, especially Theorems 2.3 and 3.5.
7. [Odd-Greedy Unit Fraction Expansions](https://www.mathpages.com/home/kmath478.htm), MathPages.
8. [Erdős 282, odd greedy algorithm on factorial inputs](https://www.erdosproblemaday.com/day/282-odd-greedy-after-the-factorial-runs-out), online computational investigation.


## 8. Follow-up — the least denominator for 38 transitions

**Computational proposition.** Among reduced inputs $`43/d<2/3`$ with odd denominator, the least $d$ giving 38 consecutive transitions alternating between 43 and 26 is

~~~
D = 102476419357670110681254384850225325962449
~~~

This input reaches numerator 8 on transition 39. Thus an infinite alternation starting at 43 requires $`d>D`$. The restriction on the starting fraction costs nothing for this particular prefix. If $43/d\ge 2/3$, then $`43\lt d\le64`$ and the first choice is 3. The only multiple of 26 in the raw range 65 through 85 is 78, forcing $d=51$. The remainder is $26/51$. The next unused choice is 5, giving $79/255$ in lowest terms.

**Reduction to a finite search.** In 38 transitions all 19 descents touch internal even centers. Equation (1) therefore forces the first 37 tests, in particular the first 36. Write $q_0=6x+3$, $d=258x+51$, $x\ge0$. The 36 tests amount to 18 conditions modulo 13 and 18 modulo 43. Projection to each prime separately is legal because the intervening divisions by units are invertible locally. By (4), at each successive test for a given prime $p$, the next digit of $x$ maps bijectively onto the test residue. Each root has exactly one digit preimage. There are precisely $2^{18}$ surviving residues for each prime power. Every combination occurs by the Chinese remainder theorem and the lifting lemma.

**Algorithm.** For a digit change $x\mapsto x+t p^n$ propagate the leading coefficient $s$ of the difference starting at 6. At iteration $i$ put $`b=g_i a_{i+1}`$, $l=v_p(b)$ and $c=a_i/(b/p^l)$. When at least one power of precision remains before the step, (4) updates the coefficient to $s(2c q_i-p^l)$ modulo $p$, reducing the precision exponent by $l$. At the next free digit the coefficient is a unit, so solve two linear equations for the two root choices. This is the tree routine in frontier.cjs.

Let $P=13^{18}$ and $Q=43^{18}$. The two lists describe $2^{36}=68,719,476,736$ combined classes. Convert each residue to its CRT contribution in $[0,PQ)$ with the other component zero. For a fixed first contribution $a$, the smallest reduced sum arises either at the smallest second contribution or at the first one at least $PQ-a$. Binary search on the sorted second list therefore gives an exhaustive minimum with no pairwise enumeration. Its denominator is $D$. The search minimized a necessary condition only. The separate successful 38-step trace at $D$ is what proves sharpness.

**Audit.** The file audit.cjs shares the candidate lists but verifies every residue using different equations. Start with $E=(258x+51)(2x+1)$, the denominator at numerator 26. Compute $d'=E(E+43)/26$ and $E'=d'(d'+78)/129$ in succession. At 13 check $E+43=0$ modulo 13 before dividing, and at 43 check $d'+78=0$ modulo 43 before dividing. These are the local return conditions from the two denominator identities in §3. Each relevant division consumes one digit. For each prime the audit verifies 262,144 distinct representatives in range, exhausting the theoretically possible count. It independently minimizes $x=u+Pt$ by finding the smallest nonnegative difference $t=(v/P-u/P)\bmod Q$ between the two scaled lists for each $u$, where $u$ and $v$ are residues modulo $P$ and $Q$. A sorted sweep gave the identical minimum.

The forward fraction check uses the shrinking-modulus method of §5 with an extra factor of 86 factorial to accommodate the unknown final raw numerator. Step 39 has raw numerator 24 and gcd 3. This calculation proves departure from the pattern only. The search is computational and has not been formalized in Lean.

**Quantitative consequence.** Let $N(X)$ count denominators up to $X$ producing infinite alternation from 43. For $X\ge51$, take the least nonnegative $k$ with $`43^k>(X-51)/258`$. The corresponding range of $x$ contains at most one representative of each class modulo $43^k$. Projection to 43 alone gives
```math
N(X)\le 2^k=O(X^{\log 2/\log 43}).
```
The exponent is approximately 0.1843. The bound also applies to inputs passing the first $2k$ tests. It improves the density statement for this pair but still allows isolated integer solutions.

**Reproduction** from the repository root in PowerShell, using Node.js and no external packages

~~~powershell
Get-Content experiments/OddGreedy/frontier.cjs,experiments/OddGreedy/audit.cjs | node -
~~~


## 9. What happens after a long run?

**Exit theorem.** Write $H_k$ for the reduced inputs $43/d$ below $2/3$ whose initial numerators are $(43,26)^{k+1}$, meaning $k$ full returns followed by one descent. For every $k\ge2$ the next reduced numerator has the following distribution. Probabilities are relative natural densities among the denominators in $H_k$. The support restriction holds pointwise.

|Numerator|1|7|17|23|43|
|---|---:|---:|---:|---:|---:|
|Weight out of 706146|306059|84065|103845|97223|114954|

In particular about 43.34 percent reach a unit fraction on this step and terminate one step later. The table concerns the very next step only. A return to 43 does not guarantee another descent to 26.

**Boundary factor.** The final descent has factor three even though its endpoint is not an internal center. Its factor is either one or three by the raw bound. The preceding ascent has factor one. If the last factor were one, (1) at center 43 would give a square root of −1 modulo 43, impossible by Fermat's little theorem. Consequently $H_k$ is characterized by $2k$ root tests and the requirement that the next choice $q=q_{2k}$ be a unit modulo 13.

**Free residues.** Within each surviving class after $2k$ tests, write $q_0=3+6x$. Varying $x$ by multiples of $559^k$ makes $q$ uniform modulo $559=13\cdot43$. Indeed by (4) the difference in $q$ has lost exactly $k$ powers at each prime, so distinct refinements modulo 559 give distinct outputs. Conditioning on the unit test leaves 12 choices at 13 and 43 choices at 43, independently. The initial denominator $d=258x+51$ is independently uniform modulo $7\cdot17\cdot23$ by CRT. These are exact periodic counts.

**Raw step.** Write $D_j$ for the denominator at occurrence $j$ of 43, indexing from zero, and $E_j$ at the following 26. Then
```math
E_j=D_j(D_j+78)/129,\qquad D_{j+1}=E_j(E_j+43)/26
```
when the return occurs. Put $E=E_k=(43q-78)q/3$. The next raw numerator $r$ is the representative of $26-E$ modulo 52 in $[0,52)$. Substituting $q\equiv3\pmod6$ gives

|$q$ modulo 13 up to sign|1|2|3|4|5|6|
|---|---:|---:|---:|---:|---:|---:|
|$r$|3|51|27|35|23|43|

Each column has weight $1/6$. For example $E\equiv3\pmod4$ and $E\equiv43q^2/3\pmod{13}$ determine the table. With $s=(E+r)/26$, the actual reduction factor is $\gcd(r,Es)$. For every prime dividing these raw values, divisibility of $s$ by that prime is equivalent to divisibility of $E$ because 26 is invertible there.

**Forced factors.** Write $`D_j=3u_j`$, initially possible since $q_0$ is divisible by three. Then $`E_j=3u_j(u_j+26)/43`$, and $`u_{j+1}\equiv u_j(u_j+2)/2\pmod3`$. The residue 2 goes to 1, then 0, and 0 remains fixed. Thus $9\mid E_k$ for $k\ge2$. When $r=27$ both $E$ and $s$ are divisible by nine, so cancellation is complete. The same conclusion holds for $r=3$.

For the other auxiliary primes the following table gives exactly when $p\mid E_k$ for all $k\ge2$.

|$p$|Allowed initial $d$ modulo $p$|
|---|---|
|5|all|
|7|0, 6|
|17|0, 7|
|23|0, 14, 18, 19|

To verify, reduce the displayed denominator maps modulo $p$, calling the first $e$ and their composition $f$. Enumerate $e(f^2(d))=0$. On the image of $f^2$ check $e(y)=0$ iff $e(f(y))=0$. This image is forward invariant, proving the table inductively. The attached Lean file Basins.lean checks the finite calculations with kernel reduction.

Hence 35 reduces to 7 or 1, 51 to 17 or 1, and 23 to 23 or 1. Finally $E\equiv-26q\pmod{43}$, so raw 43 cancels with probability $1/43$. Combining the columns gives the claimed weights. In particular, if $2737=7\cdot17\cdot23$ divides $d$, then the only possibilities are 1 and 43, with weights $36/43$ and $7/43$ respectively. Such inputs exist at every depth by CRT. This constructs arbitrarily long alternating words that end immediately in a unit fraction.

**Longer survival.** For $k\ge2$ the relative density of $H_{k+t}$ inside $H_k$ is $(4/559)^t$ for every integer $t\ge0$. Indeed $H_k$ has $4^k$ root classes modulo $559^k$ in $x$, each passing the last unit test with fraction $12/13$. The same density ratio holds after restricting $d$ to any fixed residue class modulo an integer coprime to $258\cdot559$. It does not assume statistical independence of successive greedy steps.

## 10. An obstruction to simple infinite trajectories

**Proposition.** On an infinite alternating trajectory, neither binary word
```math
(q_{2j}\bmod13)_{j\ge0},\qquad (q_{2j+1}\bmod43)_{j\ge0}
```
can be eventually periodic. Each has at least $n+1$ distinct contiguous blocks of length $n$ for every $n\ge1$.

In fact, compare two distinct positions $`i\lt j`$ of the same parity, using $p=13$ for even and $p=43$ for odd. The length of the common prefix of the two corresponding residue tails is exactly
```math
v_p(q_j-q_i).
```
While the symbols agree, the test update loses exactly one power of $p$ by (4), since the common symbol is a nonzero root and $p$ is odd. The intervening update preserves the valuation since its linear difference multiplier is −1 modulo $p$. Iteration proves the equality, including the zero case. The positive integer difference is nonzero by strict increase of greedy choices. Identical infinite tails are therefore impossible. For the block count, if the number of distinct blocks ever stopped increasing, every block of that length would have a unique successor. A deterministic walk on finitely many blocks eventually cycles. Since both symbols must occur, strict increase gives the stated bound.

The same proof works at any odd prime dividing either member of an eligible pair, using the corresponding test subsequence and losing the prime's multiplicity per test. For multiplicity greater than one use agreement of roots modulo the full prime power, which follows from agreement modulo the prime by unique lifting. In that setting the common prefix length is the valuation divided by the multiplicity.

**Limitation.** Periodic reduced numerators do not force periodic modular choices. These results exclude repeating local choices and give exact finite exit laws, but do not exclude an aperiodic infinite trajectory. The deductions in §§9–10 have not been checked for publication priority.

**Replication.** The script checks all 559 refinements of one root class at each depth $k=2$ through 6, using direct greedy subtraction modulo a decreasing precision budget. It also checks a CRT shift to a multiple of 2737 for every successful refinement. Each depth gave 516 qualifying residues, 86 per raw value, with two complete cancellations among the 86 raw 43 cases. This experiment samples root classes. The all-depth claim rests on the proof above.

~~~powershell
Get-Content -Raw experiments/OddGreedy/exits.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Basins.lean
~~~

## 11. A sharp ceiling for long runs

**Computer-assisted theorem.** Consider consecutive positive reduced numerators under the usual odd greedy rule, starting below $2/3$. For a ceiling $B$, omit the final unit numerator and ask whether runs in $`[2,B]`$ can have arbitrarily many terms. The least such $B$ is **16**.

* The first exclusion below gives 120 terms for a run in $`[2,15]`$. Section 12 sharpens this to the exact maximum of **17**.
* Every run in $`[2,16]`$, after discarding 71 terms at each end, follows a rotation of the periodic word
```math
W=(8,11,16,13,16,11,8,13).
```
Here the assertion about the interior applies when at least three terms remain. All its interior transitions are uncancelled.
* For every $t\ge1$ there are infinitely many reduced inputs $8/d$ whose first $8t+1$ numerators are $W^t$ followed by 8.

Thus every nonterminating orbit has numerator limsup at least 16. If the limsup is exactly 16, the numerator sequence is eventually periodic with the indicated word. These conclusions also apply to the distinct rule. Indeed, eventually a chosen denominator $q$ leaves remainder below $1/q$, or the process stops. Otherwise the increasing choices would continue through consecutive odd denominators, contradicting divergence of their reciprocal sum. Once below that threshold the next greedy choice is unused, and the small-remainder argument in §2 applies from then on.

### 11.1. Finite exclusion and rigidity

Let an edge label $i=(a,b,g)$ encode a step from $a$ to $b$ with cancellation $g$. List all such labels with both endpoints in the interval, opposite parity, $g$ odd, $`gb<2a`$ and $\gcd(a,gb)=1$. This list may include spurious steps. Initialize the permitted adjacent pairs with all $i=(a,b,g),j=(b,c,h)$. If consecutive odd greedy choices are $q,s$, the denominator after the first step satisfies
```math
(aq-gb)q/g=bs-hc,
\qquad s=(aq^2+ghc)/(gb)-q.
```

For an even modulus $M$, make vertices $(i,q\bmod M)$. For each currently permitted pair enumerate odd $`1\le q\lt Mgb`$. Keep the arc to $(j,s\bmod M)$ whenever $2gb$ divides $aq^2+ghc$. Adding $Mgb$ to $q$ preserves the test and changes $s$ by a multiple of $M$. Thus every actual path appears, even though a graph path need not have a consistent integer lift.

Delete simultaneously all arcs lacking a predecessor or successor arc. After one round the internal arcs of every actual path survive except possibly the first and last. After $r$ rounds at most $r$ arcs at each end are lost. When stable, retain the label pairs of the surviving arcs and restart with another modulus. Losses add across restarts. This avoids any assumption that a finite path must lie on a cycle.

The following reproducible certificate lists the number of deletion rounds and remaining distinct label pairs at each restart.

|Modulus|15 rounds|15 pairs|16 rounds|16 pairs|
|---:|---:|---:|---:|---:|
|2|3|109|3|151|
|30|8|59|8|76|
|8|4|53|6|64|
|18|11|28|11|37|
|22|8|12|8|24|
|10|10|8|11|17|
|14|8|8|4|16|
|16|7|0|8|13|
|14|—|—|12|8|

For ceiling 15 there are 59 rounds in total. A run of $L$ numerators has $L-2$ arcs, so $L-2\le118$. At 16 the 71 rounds leave exactly the eight consecutive triples of the cyclic word $W$, with both cancellation factors one. Each ordered pair of consecutive letters in this cycle occurs only once, so continuation is deterministic inside the surviving region.

The script ceiling.cjs also regenerates the arcs from positive old denominators $d$ in a full period of length $aMbg$. It requires $d+gb\equiv a\pmod{2a}$, forms $e=d(d+gb)/(ag)$ exactly and checks $e+hc\equiv b\pmod{2b}$. The vertex for label $i$ records $d\bmod aM$ via its quotient by $a$ rounded down, since the label already fixes $d\bmod a$. Both calculations gave the displayed table and the identical final pairs. They share the pruning code. The code uses small integers exactly representable in JavaScript, and the largest enumeration has $a,M,gb\le 32$. This is a computational certificate, not a Lean verification of the graph.

### 11.2. Realizing the word to every finite depth

Let $`a_i=W_{i\bmod8}`$ with indexing from zero. We seek odd denominators $d_i$ with
```math
d_{i+1}=F_i(d_i),\qquad F_i(x)=x(x+a_{i+1})/a_i.
```
Each $`a_{i+1}<2a_i`$, and adjacent terms are coprime. It suffices that the successive $d_i$ are odd integers coprime to $a_i$ through the required endpoint and that $`q_i=(d_i+a_{i+1})/a_i`$ is integral and odd. Then the greedy numerator before reduction is exactly $a_{i+1}$ and no cancellation occurs.

We solve these conditions locally at $2,11,13$, the only primes dividing any $a_i$. We use the elementary simple-root lifting rule. If a polynomial with coefficients integral at $p$ has a root modulo $p$ with derivative a unit, a unique next digit lifts the root at each precision, by expanding at $x+t p^k$ modulo $p^{k+1}$. Rational coefficients with denominators prime to $p$ are allowed.

**At 2.** Work backward by pairs of steps. Write the four consecutive numerators as $a,b,c,e$ with $a,c$ even. Then $8\mid a,c$ and $be=143$. Suppose the chosen denominator $D$ at $c$ satisfies $D\equiv-e\pmod8$. At the final 8 we may start with $D=-11$ locally. We need a denominator $y$ at $b$ with
```math
y(y+c)=bD.
```
The right side is 1 modulo eight. Substitute $y=1+4z$ and divide the difference by eight. The constant is integral and the remaining terms are $(1+c/2)z+2z^2$. This has a unique root modulo two and odd derivative. Lift to obtain $y$. Next solve $x(x+b)=ay$ for an odd $x$ at $a$. The root 1 modulo two has odd derivative. As $x$ is a unit, $x+b=ay/x$ has exactly the two-adic valuation of $a$. Thus $x\equiv-b\pmod8$ as required for the next backward pair, and the greedy quotient is odd. This constructs the entire local segment.

**At 11 or 13.** Fix $p$ equal to one of these primes. Visits to numerator $p$ are four steps apart. From an occurrence at index $i$ set $y=d_{i+1}$ and let
```math
G_i=F_{i+3}\circ F_{i+2}\circ F_{i+1}.
```
All three divisions are by units at $p$. Given the denominator $D$ at the next visit, with $D\equiv-a_{i+5}\pmod p$, solve $G_i(y)=D$. The following entries give a usable starting root in every phase.

|$p$|$i$ modulo 8|$y$ modulo $p$|$G_i(y)$ modulo $p$|Derivative modulo $p$|
|---:|---:|---:|---:|---:|
|11|1|4|3|9|
|11|5|1|6|9|
|13|3|6|5|3|
|13|7|4|10|9|

Segments.lean verifies the values and derivatives by kernel reduction using the chain rule recurrence for a value and its formal derivative. Each root lifts since its derivative is nonzero. Now solve $x(x+a_{i+1})=py$ for $x$ near $-a_{i+1}$ modulo $p$. The derivative there is $-a_{i+1}$, a unit. This restores the required congruence at the preceding visit and makes $x$ a unit. Start at a visit beyond the desired endpoint with $D=-a_{i+5}$ for the segment ending there, and continue back past index zero. Taking the resulting segment from index zero handles any initial incomplete block.

**Gluing.** For a fixed $t$, approximate each local starting value simultaneously by a positive integer $d_0$ using CRT. Precision $`v_p(\prod_{i<8t}a_i)+1`$ suffices at each prime. Indeed the difference of two evaluations of $F_i$ is the input difference times $`(x+x'+a_{i+1})/a_i`$, losing at most $`v_p(a_i)`$ digits. This also works inductively when the other input is only a rational approximation, since congruence to an integral local value ensures local integrality for the next step. The quotient $q_i$ has the same loss bound. All rational iterates and quotients are therefore integral at the three primes and have no other possible denominator primes, hence are integers. The unit and parity conditions persist. Infinitely many representatives have $`d_0>12`$, yielding the desired genuine greedy prefixes. This step only glues finitely many conditions.

### 11.3. Checks and open question

For a small example, direct subtraction from $8/121229$ gives
```math
8,11,16,13,16,11,8,13,8.
```
The denominator at the last displayed 8 already has 1,047 decimal digits. The construction in blocks.cjs checks one, two, five and twelve blocks using shrinking modular precision and also checks one block by full fraction arithmetic. The 96-transition example starts at 8 over

~~~
1861831590520121474513242181052906805072336704940303174526168626416920574750511106721462543717031662496093
~~~

Reproduce the certificate and examples in PowerShell from the repository root.

~~~powershell
Get-Content -Raw experiments/OddGreedy/ceiling.cjs | node -
Get-Content -Raw experiments/OddGreedy/blocks.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Segments.lean
~~~

The threshold concerns arbitrarily long finite runs. Whether one positive integer realizes the word forever is unresolved here. In particular, the same finite-to-infinite gap seen with 43 and 26 occurs already with ceiling 16. Targeted searches for bounded numerators, periodic odd greedy expansions and the specific word did not locate this threshold. The literature search is incomplete and no claim of priority is made.


## 12. Exact maxima below the threshold

**Computer-assisted theorem.** For $2\le B\le15$, let $L(B)$ be the maximum number of consecutive reduced numerators in $`[2,B]`$ under the ordinary rule below $2/3$. Count the initial numerator if eligible. A final 1 is excluded. Every internal run can be studied by starting afresh at its first fraction. The exact values and one attaining fraction for each are as follows.

|Ceiling $B$|Maximum $L(B)$|Witness|
|---:|---:|---:|
|2|1|2/5|
|3|2|2/7|
|4|3|2/7|
|5|5|2/11|
|6|6|5/53|
|7|8|5/53|
|8|8|5/53|
|9|12|5/563|
|10|12|5/563|
|11|13|4/877|
|12|13|12/271|
|13|16|13/834997|
|14|17|12/9271|
|15|17|12/9271|

**Rigidity at the maximum.** There are exactly two 17-term words for ceiling 15. Each is displayed with the following unit numerator, separated by a vertical bar.

~~~
  12/9271     12  5  2  3  4  5  6  7  8  9 10 11 12 13 14  3  2 | 1
  10/495821   10  9 14  3  4  5  6  7  8  9 10 11 12 13 14  3  2 | 1
~~~

In both, the descent from 14 to 3 cancels a factor of five and the other 15 transitions among the displayed nonunit terms are uncancelled. Any realization of either word must go next to 1. Indeed the raw numerator after 2 is odd and less than four, and a reduced 3 would give an impossible 18th term. Thus **every 17 consecutive steps of an infinite orbit in the ordinary regime include a numerator at least 16**. In particular the lower asymptotic frequency of such numerators is at least $1/17$. This strengthens the limsup conclusion of §11.

### 12.1. Finite proof of the upper bounds

For a proposed edge $(a,b,g)$ of §11 write $r=gb$. The input denominator must satisfy $d\equiv a-r\pmod{2a}$ and the output denominator is
```math
e=\frac{d(d+r)}{ag}.
```
For each even $m$ in $32,54,14,22,26,250$, keep a set of possible denominator residues modulo $m$. Start each set full. For an edge, enumerate representatives $`0\le d\lt mag`$ in the specified congruence class whose residues are in the current set. Keep $e\bmod m$ when $e$ is integral and $\gcd(e,\gcd(m,b))=1$. This computes a necessary condition since actual output fractions are reduced. The interval is sufficient since adding $mag$ preserves the congruence and changes $e$ by $m(2d+r+mag)$. In particular no input-size bound is assumed.

Branch over all permissible edge labels and prune when any one set empties. By induction the residue of every genuine trajectory stays present along its own branch. The different residue sets may be mutually inconsistent. That can create spurious paths, but cannot remove a genuine one. The depth-first enumeration in maxima.cjs gave the following counts of surviving label paths for ceiling 15, beginning with the 14 one-term starts and ending at depth 18.

~~~
14 93 170 204 241 229 210 175 139 109 85 69 54 40 27 11 2 0
~~~

The last two survivors at length 17 are exactly the words above. The same script verifies the witnesses by computing the ceiling of the reciprocal, adjusting to odd parity, subtracting and reducing full integers without modular truncation. The endpoint denominators at numerator 1 have 411,913 and 621,395 decimal digits respectively.

### 12.2. Cross-checks

* Seventeen.lean implements the six-modulus search with Boolean arrays. Lean checked by native evaluation that some branch survives 16 transitions and none survives 17. This uses Lean's native compiler trust path. The theorem concerns the program output. The connection from actual greedy trajectories to this finite search is the mathematical argument in §12.1.
* quotientAudit.cjs instead propagates odd quotient residues by the adjacent-pair identity of §11 with moduli $2,128,54,50,98,22,26$. It exhausts this relaxed search before comparing with the proposed bounds. To eliminate any excess paths of length at least the proposed maximum, for each prime $p\le29$ it enumerates starting denominators modulo $`p^{1+\sum_i v_p(a_i g_i)}`$. The product here ranges over the proposed edges. Each update loses at most $`v_p(a_i g_i)`$ digits, leaving at least one digit to test coprimality and oddness. The numerator of the update is evaluated using BigInt. No larger prime divides a denominator of an update or a reduced numerator under test. If a prime has no loss and does not divide the last numerator, its test is vacuous except for initial oddness, which can always be chosen at 2 in that case. The audit reproduced every maximum for ceilings 3 through 15. Ceiling 2 follows immediately by parity.
* All finite upper bounds use the ordinary choice of the least eligible odd denominator. They apply directly to distinct expansions starting below $2/3$ and to their eventual ordinary tails as in §11.

## 13. A separation law for the eight-step word

Consider the uncancelled word of §11 started at its first 8. Denote by $y_j$ the denominator at index $4j$, so that these positions alternate between numerators 8 and 16. At each such position three applications of $F_i$ lead to numerator 13. Call that three-step composition $G$ and write $b$ for the numerator immediately after the 13. Then
```math
G(y_j)\equiv-b\pmod{13},\qquad y_{j+1}=G(y_j)(G(y_j)+b)/13.
```
The congruence follows from the fourth uncancelled step. Direct enumeration in the extended Segments.lean gives the full table.

|Starting index modulo 8|$b$|Allowed $y_j$ modulo 13|Corresponding derivatives of $G$ modulo 13|
|---:|---:|---|---|
|0|16|4, 11|9, 4|
|4|8|6, 9|3, 10|

**Separation lemma.** For two trajectories in the same phase whose current residues agree and which make the four required steps, the 13-adic valuation of the denominator difference drops by exactly one. Indeed the divided difference of $G$ is congruent to the common nonzero derivative because all divisions in $G$ are by units. In the last quadratic step the factor $G(y)+G(z)+b$ is congruent to $-b$, a unit, and division by 13 removes one power. Denominators that are initially distinct therefore stay distinct.

Three consequences follow.

1. **Arithmetic progressions.** If $d,d+h,d+2h$ with $`h>0`$ all start the word in phase zero, they cannot all complete $4(v_{13}(h)+1)$ uncancelled transitions. All three pairwise differences have the same valuation initially. At each common block with positive valuation the lemma drops it by one. At valuation zero the three residues are distinct, whereas only two are allowed. In particular, if $13\nmid h$, at least one fails within four transitions.
2. **Counting.** Through $k$ four-step blocks there are at most $2^k$ possible starting residue classes modulo $13^k$. A common string of $k$ root choices forces divisibility of the initial difference by $13^k$ by the lemma. Thus among $1\le d\le X$, the count of infinite realizations from phase zero is at most $2^{\lceil\log_{13}X\rceil}$ for $X\ge1$, hence $O(X^{\log_{13}2})$. The exponent is approximately 0.2702.
3. **Aperiodicity.** The sequence of residues $y_j\bmod13$ could never be eventually periodic on an infinite realization. Otherwise compare two tails separated by an even multiple of the period to align phases. Their distinct denominators (each uncancelled step strictly increases them) would differ by an integer divisible by arbitrarily high powers of 13.

These conclusions refer to uncancelled copies, including the forced interior from §11. They do not assert that every finite numerator-only prefix prescribes every cancellation at its boundaries. A sparse set avoiding arithmetic progressions can contain isolated integers. The existence of an infinite example remains unresolved. Searches for the witness and bounded numerator results did not locate a prior exact table. Priority remains unverified.

### Reproduction for §§12–13

~~~powershell
Get-Content -Raw experiments/OddGreedy/maxima.cjs | node -
Get-Content -Raw experiments/OddGreedy/quotientAudit.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Seventeen.lean
.\.elan\bin\lean lean/OddGreedy/Segments.lean
~~~


## 14. A sharp frequency bound without a numerator ceiling

**Computer-assisted theorem.** In any block of $L$ consecutive positive nonunit remainders in the ordinary odd greedy regime, let $H$ count reduced numerators at least 16. Then
```math
\boxed{L-4H\le17.}
```
Equivalently $H\ge\max(0,\lceil(L-17)/4\rceil)$. In particular every infinite trajectory of the distinct algorithm has lower asymptotic frequency at least $1/4$ for numerators at least 16, since the ordinary regime is eventually reached (§11). This is a frequency bound. It allows individual four-term blocks with no large numerator.

Both constants are sharp for the finite-block inequality. The 17-term examples in §12 have $H=0$. Section 11 constructs arbitrarily many copies of the eight-letter word $W$, with precisely two 16s per copy. Choosing the first $8t$ terms gives $H=2t$, so no fixed additive constant can work with a coefficient smaller than four in $L-4H$. This does not establish existence of an infinite trajectory attaining equality in the asymptotic bound.

### 14.1. Reduction to a finite invariant

Give a term weight $+1$ for $2\le a\le15$ and $-3$ for $a\ge16$. The sum on a block is $L-4H$. If any block violates the inequality, drop a prefix ending at the last minimum of its partial sums, including the empty sum. The remaining block still violates it and every nonempty prefix has strictly positive weight. It therefore starts at a numerator in $`[2,15]`$. We need only bound trajectories while their accumulated weight stays positive.

A state consists of a numerator $a$, an upper bound $s$ on the current weight sum, and sets $S_m$ of possible denominator residues for the ten moduli
```math
32,54,50,98,22,26,34,38,46,58.
```
A state covers a concrete weighted remainder when its numerator agrees, its sum is at most $s$, and its denominator belongs to every indicated residue set. One state contains another when the numerator agrees, the score bound is at least as large, and each set is a superset. This order allows a single stored state to certify many visits, including visits after long cycles.

**Certificate conditions.**

1. For each starting $a=2,\ldots,15$, a state contains score one and all residue classes.
2. Every stored state has $1\le s\le17$.
3. For every stored state enumerate **all** labels $b\ge2$, $g$ odd positive, $`gb<2a`$, $a+b$ odd and $\gcd(a,gb)=1$. Compute $t=s+1$ for $`b<16`$ and $t=s-3$ otherwise. Ignore $t\le0$. For each modulus propagate the residue set by §12.1. If no resulting set is empty, a stored state must contain the new sets at numerator $b$ and score $t$.

By induction the states cover every actual prefix whose partial sums stay positive. Condition 1 starts the induction. The label of every genuine next step occurs in condition 3 by §3. For a positive continuation its updated upper bound is positive and every propagated set includes the actual new residue. The containing state gives the next induction hypothesis. Condition 2 proves the inequality.

This argument explains why a finite certificate can control unbounded numerators. The certificate's largest stored numerator is 101. No cutoff at 101 is assumed. A positive-score successor exceeding 101 with all residue tests nonempty would fail the check. Once the sum ceases to be positive, the prefix argument already accounts for the possibility of a new start. The same reasoning covers a first term of an arbitrary block deep inside a trajectory.

### 14.2. Computation and adversarial verification

The generator in quarter.cjs uses the denominator propagation of §12.1 and discards any state contained in a stored one. Its safety guards throw an error if exceeded. They never silently truncate a path. The separate closure checker in that file does not rely on the order or completeness of the generator's traversal.

For each label the checker instead enumerates odd $q$ modulo $mg$ and uses
```math
d=aq-gb,\quad e=dq/g.
```
It tests input membership, integrality and $\gcd(e,\gcd(m,b))=1$. Replacing $q$ by $q+mg$ changes $d$ by $amg$ and $e$ by $m(d+aq+amg)$, so these representatives suffice even when $d$ is negative. The generator uses integer-valued Number arithmetic within the exact range and BigInt bit masks. The independent Lean implementation uses natural numbers, enumerates raw values and their odd divisors, and takes $q=3,5,\ldots,mg+1$ to keep $d$ positive.

|JavaScript certificate statistic|Value|
|---|---:|
|Stored states|6,893|
|Maximum score bound|17|
|Maximum stored numerator|101|
|Positive-score label checks|51,060|
|Checks with every successor set nonempty|7,323|
|Uncovered successors|0|

Quarter.lean builds a cover and rechecks closure by native evaluation. The precise Lean statement is that the build followed by the closure check returns some true. It requires the native compiler trust path. The mathematical induction, greedy-step semantics and optimality arguments above are supplied as prose proofs. They have not all been formalized. The two implementations use different representative conventions and the same mathematical invariant.

## 15. Rigidity extends through ceiling 31

**Computer-assisted theorem.** Every infinite ordinary orbit eventually confined to $`[2,31]`$ has, up to rotation, eventual numerator word
```math
(8,11,16,13,16,11,8,13)^{\infty}
```
with no cancellations on the periodic tail. In particular **an infinite trajectory either eventually follows this word or reaches at least 32 infinitely often**. Its numerator limsup cannot be any integer from 17 through 31. There is no assertion that 31 is the largest ceiling with this property.

**Method.** Start with the edge-label graph of §11.1 for $B=31$. After a sequence of modular reductions, replace each surviving arc by a new vertex. Two new vertices are adjacent if the endpoint of the first old arc is the starting vertex of the second. This is the directed line graph. It remembers how earlier adjacent pairs overlapped. Retain the first edge label at every vertex and keep distinct vertex identifiers even when the labels agree. Repeat the same modular tests on the first labels of adjacent windows. An actual path lifts to overlapping windows, with its original quotient or denominator data attached at the first position of each window. Thus the earlier proof of preservation under trimming still applies. Taking the line graph shortens a finite path by one vertex at the right end.

The exact modulus schedule is in windows.cjs. Both quotient and denominator versions produced the same counts.

|Window length in original edges|Surviving arcs|Cumulative deletion rounds|
|---:|---:|---:|
|1|803|117|
|2|1,016|316|
|3|537|673|
|4|34|1,321|
|5|30|1,742|
|6|32|2,144|
|7|8|2,610|

The final eight arcs project exactly to the eight consecutive edge pairs of $W$ with both cancellation factors one. Every such ordered numerator pair has a unique continuation there. For a finite run one may conservatively discard 2,616 terms at each end to cover all deletion rounds and six window extensions, provided at least three terms remain. An infinite tail loses only a finite initial segment. This proves the claim. The computation shares its pruning logic between the two representations and is separate from the Lean frequency certificate.

### Implications and limitations

The two results isolate different obstacles. Even an orbit with unbounded excursions must spend at least a quarter of its time at numerators 16 or higher in the lower-density sense. An orbit that avoids 32 eventually would have exactly one possible periodic numerator tail, with frequency precisely one quarter. Section 13 constrains the corresponding denominator choices but does not rule out an ordinary integer in the infinite lifting tree. Searches for bounded numerators and frequency estimates in odd greedy expansions did not identify these statements. Priority and external review remain outstanding.

### Reproduction for §§14–15

~~~powershell
Get-Content -Raw experiments/OddGreedy/quarter.cjs | node -
Get-Content -Raw experiments/OddGreedy/windows.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Quarter.lean
~~~


## 16. A cancellation bound for the entire history

Here $`a_i/d_i`$ is reduced, $q_i$ is the chosen odd unit denominator, $`r_i=a_iq_i-d_i`$, and $`g_i=\gcd(r_i,d_iq_i)`$. We consider only transitions leaving a positive remainder. The basic relations are
```math
g_i a_{i+1}=r_i<2a_i,\qquad g_i d_{i+1}=d_iq_i.
```
A prime is called new at step $i$ if it divides $q_i$ but does not divide $`d_0 q_0\cdots q_{i-1}`$. A prime that has disappeared from the current denominator still counts as old.

**Theorem.** Define
```math
L_i=\mathrm{lcm}(d_0,q_0,\ldots,q_{i-1}),\quad
h_i=\gcd(q_i,L_i),\quad H_n=\prod_{i\lt n}h_i,\quad G_n=\prod_{i\lt n}g_i.
```
Then $`d_n\mid L_n`$, $`G_nd_n=H_n L_n`$, and for $`n>0`$
```math
H_n\mid G_n,\qquad a_n H_n\le a_nG_n<2^n a_0. \qquad (6)
```

*Proof.* The common divisor $`\gcd(d_i,q_i)`$ divides both $r_i$ and $`d_iq_i`$, hence divides $g_i$. Thus $d_{i+1}$ divides $`\mathrm{lcm}(d_i,q_i)`$, proving the first assertion inductively. Multiply $`h_i L_{i+1}=L_iq_i`$ over the prefix and compare with the denominator recurrence. This gives the identity and divisibility, since $`L_n/d_n`$ is integral. Multiplication of the strict raw bounds proves (6). ∎

This tracks all earlier choices even after cancellation. For instance $8/15-1/3=1/5$ loses a factor of three from the denominator. For $11/19$ the sixth step has $d_i=95468132165$, $q_i=47734066083$, $h_i=3$ but $g_i=1$. Thus a proposed pointwise inequality $`h_i\le g_i`$ fails. The prefix divisibility survives both objections.

**Consequence 1.** The number of choices through step $n-1$ sharing any prime with the initial denominator or earlier choices is at most
```math
\log_3(2^n a_0/a_n),
```
since every nontrivial $h_i$ is odd and at least three. Hence on any infinite ordinary trajectory the lower frequency of completely coprime choices is at least $1-\log_3 2\approx0.36907$.

**Consequence 2 (prime introduction).** On any infinite ordinary trajectory, all but $`O_{a_0}(n/\log n)`$ of the first $n$ choices introduce a new prime. More precisely, for a fixed prefix let $K$ denote the number of distinct prime divisors of $H_n$. Then
```math
(K+1)!\le H_n<2^n a_0/a_n.
```
Discard at most $K$ indices. For every remaining index write $`q_i=R_i U_i`$, with $R_i$ the full part of $q_i$ supported on old primes, including all their current powers. Then the retained indices satisfy
```math
\prod_{\text{remaining }i} R_i\le H_n.
```

*Proof.* For one prime $p$ let $`y_i=v_p(q_i)`$ and $`x_i=v_p(L_i)`$. A discrepancy $`v_p(R_i)>v_p(h_i)`$ arises when $`0\lt x_i\lt y_i`$. There can be several such record increases for a single prime. For each prime of $H_n$, discard an index of a largest exponent among $`d_0,q_0,\ldots,q_{n-1}`$ if that index is a chosen denominator. Summing the exponents of that prime over the retained choices gives at most $`v_p(H_n)`$, since the total including the initial denominator minus one maximum is exactly $`v_p(H_n)`$. Primes outside $H_n$ occur at most once and therefore contribute nothing to any old part. This proves the product bound for the remaining old parts. The argument does not ensure equality $`R_i=h_i`$ at each remaining index. Only the product bound is needed.

Each prime divisor of $H_n$ contributes at least its own value to the product. List the distinct prime divisors in increasing order starting at index one. The prime at index $j$ is at least $j+1$. This proves the factorial bound. Using just the last half of the factors gives $`K=O_{a_0}(n/\log n)`$. Among the remaining choices with no new prime one has $`q_i=R_i`$. If there are $m$ of them they have product at least $(m+1)!$ since the choices are distinct integers greater than one. Apply the same argument to $m$. This proves the assertion. ∎

In fact, let $F_i$ be the product of all powers in $q_i$ belonging to new primes. For each fixed $`0<\epsilon\le1`$, all but $`O_{a_0,\epsilon}(n/\log n)`$ of the first $n$ choices satisfy $`F_i\ge q_i^{1-\epsilon}`$. For the retained exceptions $`R_i>q_i^\epsilon`$, so the same factorial estimate applies after raising to $\epsilon$. In particular an infinite trajectory must use at least $`n-O_{a_0}(n/\log n)`$ distinct primes in its first $n$ unit denominators. These are conditional restrictions on hypothetical trajectories, not an existence assertion.

## 17. A stronger restriction for bounded numerators

**Theorem.** Suppose all numerators lie in $`[2,B]`$ on an infinite ordinary trajectory. Let $C$ be the lcm of the odd positive integers at most $B-1$. For each prime $p$, among the list $`d_0,q_0,q_1,\ldots`$ at most one entry has $p$-adic valuation exceeding $v_p(C)$. Consequently any two *different positions* in that list have gcd dividing $C$.

*Proof.* Since $a_{i+1}\ge2$, the raw bound implies $`g_i\lt B`$ and hence $g_i\mid C$. Put $k=v_p(C)$, $`x=v_p(d_i)`$, $`y=v_p(q_i)`$ and $`z=v_p(g_i)`$. We have
```math
\min(x,y)\le z\le k,\qquad v_p(d_{i+1})=x+y-z.
```
If $`x>k`$, then $`y\le k\lt x`$. In this case $p\nmid a_i$ by reduction and $`v_p(a_iq_i-d_i)=y`$, so $z=y$ and the valuation stays $x$. If instead $`y>k`$ then $`x\le k\lt y`$, the raw numerator has valuation $x$, and $z=x$. The next valuation is $y$ and stays there forever. This proves the assertion. The same proof works on a finite block with $C$ replaced by the lcm of its actual cancellation factors. ∎

**Termination criterion.** Given any finite set $S$ of primes, let $C_S$ be the part of $C$ supported on $S$. There can be at most $|S|$ choices above $C_S$ having no prime factor outside $S$, because each needs one exceptional exponent. In particular no bounded infinite trajectory can choose denominators supported on a fixed finite prime set infinitely often.

Take $S$ to be the odd primes below $B$. After at most $|S|$ exceptional indices (whose positions need not be early), every other choice has a divisor at least $q_i/C$ composed entirely of primes at least $B$, all new and never usable again. In particular all sufficiently late choices introduce a new prime, since $q_i$ increases without bound. The least prime in these new parts tends to infinity. This strengthens the density conclusion of §16 in the bounded case.

For the particular periodic tail $W$ from §11, every $g_i=1$. Thus all of its unit denominators and its initial remainder denominator are pairwise coprime. None of these choices can contain 11 or 13, since such a prime would persist in the denominator until a later occurrence as numerator, contradicting reduction.

## 18. Why a natural family of descent arguments fails

**Obstruction.** Fix any finite set $S$ of primes. For every length $N$ there is a genuine trajectory following the uncancelled word $W$ through at least $N$ transitions on which
```math
v_p(q_i)=0,\qquad
v_p(d_i)=\begin{cases}0 & p=2,11,13,\\1 & p\in S\setminus\{2,11,13\}\end{cases}
\quad(p\in S).
```

*Proof.* Use §11.2 for the desired word plus one extra full block. Let $P$ be the product of primes of $S$ other than 2, 11 and 13. If $`P>1`$, add $d_0\equiv P\pmod{P^2}$ to the CRT construction. Its modulus is coprime to the three existing prime powers. Each prime dividing $P$ divides $d_i$ but divides neither adjacent numerator. Thus $`q_i=(d_i+a_{i+1})/a_i`$ is a unit at that prime, and $`d_{i+1}=d_iq_i`$ preserves the valuation one. Oddness handles 2. The extra block ensures a future occurrence of both 11 and 13 after every tested transition. Persistence and reduction therefore give their valuation zero. ∎

It follows that no ranking function depending only on the current numerator, these exact finitely many valuations and any additional finite-valued state can decrease strictly at every step of every ordinary trajectory. The word sees only finitely many different states on the constructed runs, so one must repeat on a sufficiently long run. This also excludes strict descent at all fixed-length intervals, by sampling at that spacing. The same argument allows dependence on the entire denominator if the rank is nondecreasing under divisibility at each fixed state, since the denominators form a divisibility chain here. This rules out that monotonicity assumption for many measures based on prime counts or denominator size.

The candidate $`a_n H_n/2^n`$ need not decrease at every step. For $17/33$ the first choices are 3, 7 and 27. The third step takes $3/77$ to $4/2079$ with $h_2=3$ and $g_2=1$. The candidate doubles at this step. The corrected quantity $`a_n G_n/2^n`$ decreases strictly by the raw bound, but lies in the positive dyadic rationals, which admit infinite descent. A termination argument needs a well-founded order or another reason the values cannot decrease indefinitely. Neither the prime supply bound nor the fixed-prime obstruction supplies that missing step.

### Verification and scope

Overlap.lean proves the accounting identity, divisibility of the remainder denominator into the historical lcm, and inequality (6) for arbitrary finite prefixes satisfying the displayed arithmetic hypotheses. It uses Std, induction and kernel-checked proofs. The prime-frequency consequences and the obstruction are prose proofs. The script primeChecks.cjs tested 22,496 transitions from 5,336 reduced inputs below $2/3$ with $2\le a_0$ and odd $d_0\le199$, stopping at a unit fraction or 12 steps. It checked both the overlap relations and the pairwise gcd restriction against actual interval lcms. The extended blocks.cjs checked 96 steps with fixed valuations for every prime at most 31. This is a sample of the construction. Literature searches for denominator divisibility and prime factors in odd greedy expansions supplied no priority determination. The lcm identity is elementary, and the novelty of its applications here remains uncertain.

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Overlap.lean
Get-Content -Raw experiments/OddGreedy/primeChecks.cjs | node -
Get-Content -Raw experiments/OddGreedy/blocks.cjs | node -
~~~



## 19. Counting long bounded runs

The [17 December addendum](Sparsity.md) gives an exact formula for complete uncancelled copies of the eight-step word. It also proves a bound of $`O_a(X^{\log_{13}2})`$ for the number of denominators in any interval of length $X$ that give an infinite ordinary trajectory confined to numerators below 32 from a fixed starting numerator $a$. The proof controls arbitrary initial steps before the forced word by a polynomial counting lemma. Its finite threshold and its implicit constant are very large.

## 20. Periods through numerator 43

The [classification and counting paper](Recurrence.md) extends §§15 and 19. Exactly eight primitive numerator words with entries in $`[2,43]`$ can repeat arbitrarily many times on finite trajectories, up to rotation. Seven have period eight and need no cancellation. The remaining one alternates 43 and 26. Every hypothetical infinite trajectory eventually confined to this range must eventually follow one of these eight labelled cycles. Thus a numerator limsup below 44 would have to equal $16,34,37,40$ or $43$.

The proof uses a finite partition into pieces of periodic words, modular obstructions to two additional candidates and separate local constructions of all eight surviving words. It also bounds the number of denominators giving infinite confinement from the start in any interval of $X$ consecutive integers by $X^{\log_{19}8+o(1)}$. The proof permits changes between periodic words. None of these constructions gives a single input with an infinite expansion.

## 21. Stability of the one-quarter bound

Let $W=(8,11,16,13,16,11,8,13)$ as in §11. In a block of $L\ge1$ nonunit numerators under the ordinary rule, let $H$ count numerators at least 16. A transition **agrees with W** if its ordered endpoints occur consecutively in the cyclic word and its cancellation factor is one. Let $E$ count the other transitions among the $L-1$ internal ones.

**Computer-assisted theorem.** Without any upper bound on the numerators,
```math
\boxed{6(L-4H)+E\le134.} \qquad (7)
```
The constant 134 is optimal for these coefficients. In particular the stronger of §14 and (7) gives
```math
H\ \ge\ \frac{L-17}{4}+\frac{\max(0,E-32)}{24}.
```
Thus each additional 24 departures beyond the first 32 forces one more large numerator relative to the linear bound of §14. No optimality claim is made for the coefficient of $E$ in this last inequality.

**Why the order of the letters is forced.** Each ordered pair of opposite parities from $`\{8,11,13,16\}`$ occurs exactly once in $W$. If two consecutive transitions agree with $W$, write their numerators as $a,b,c$. The identity in §11.1 implies
```math
aq^2+c\equiv0\pmod{2b}
```
for the first odd choice $q$. When $b$ is even this implies $a+c\equiv0\bmod8$, so 11 and 13 must alternate across $b$. If $b=11$, the two outside letters must differ since $-1$ is a nonsquare modulo 11. If $b=13$, they must agree since $-2$ and $-1/2$ are nonsquares modulo 13. These are precisely the continuations in $W$. Thus **cutting at the $E$ exceptional edges gives at most $E+1$ strings**, each a segment of the periodic word or a singleton. A singleton can be outside the four-letter alphabet.

### 21.1. Proof by a finite cover

Let $w(a)=6$ for $2\le a\le15$ and $w(a)=-18$ for $a\ge16$. Count the first term with weight $w(a)+1$ and every subsequent term $b$ with weight $w(b)$ plus one if its incoming transition is exceptional. The total is
```math
S=6(L-4H)+E+1.
```
The initial bonus is essential. After dropping a prefix, restarting the following term with that bonus can only increase the sum of the remaining increments. If $`S>135`$, discard the prefix ending at the last minimum of the partial sums, including the empty sum. This gives a block of score greater than 135 with every nonempty partial sum positive. It must begin in $`[2,15]`$ with score 7.

Use the residue sets of §14.1. Replace the initial score by 7 and the upper limit by 135. For each label $(a,b,g)$ update the score by the new increment at $b$ and keep every positive continuation having nonempty residue sets. The containment test is still monotone, since the next increment depends only on the label. The induction of §14.1 proves (7) once the three finite conditions there are checked. In particular no bound on the size of a future numerator is imposed in the mathematical statement. A positive successor outside the computed cover would make the check fail.

|Certificate statistic|Value|
|---|---:|
|Stored states|72,218|
|Maximum score bound|135|
|Largest stored numerator|194|
|Positive-score label checks|590,785|
|Checks with all successor sets nonempty|78,554|
|Uncovered successors|0|

The [closure checker](../../experiments/OddGreedy/quarter.cjs) uses the actual cyclic pairs of $W$ while the generator uses membership of both endpoints in the four-letter alphabet. The parity test makes these equivalent. The arithmetic checks use the two residue conventions of §14.2. The search guards reject overflow of their bounds.

### 21.2. Sharpness and equality

The first input we constructed to attain equality was
```math
\frac{12}{1232852370134412010843917682786795782151}.
```
Its initial 33 numerators are

~~~
12 5 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 26 51 2 3 4 5 6 7 8 9 10 11 12 13 2
~~~

The factors are 47 on $51\to2$, 7 on the final $13\to2$, and one elsewhere. This gives $(L,H,E)=(33,4,32)$, attaining both (7) and the original $L-4H=17$. The next numerator must be 1 by §21.3. Each input starting with this word therefore terminates in exactly 34 greedy subtractions.

The [exact witness check](../../experiments/OddGreedy/stabilityWitness.cjs) starts with the modulus
```math
\begin{aligned}
M&=(2\cdot3\cdot5\cdot7\cdot11\cdot13\cdot17\cdot47)\prod_{i=0}^{31}a_i g_i\\
&=1391046396226910190742859195351040000000.
\end{aligned}
```
It recovers the least eligible odd quotient using the current denominator representative, then checks the raw numerator $r$ and $\gcd(r,dq)$ before dividing $M$ by $ag$. Indeed, adding $M$ to $d$ adds $M/a$ to $q$ since $2a\mid M$. The raw numerator is unchanged and $r\mid M/a$, so the gcd is unchanged as well. The next denominator is fixed modulo $M/(ag)$, as required. This proves that adding any nonnegative multiple of the initial $M$ to the example gives another witness.

**Equality classification.** The displayed labelled word is the only equality case in (7), allowing the denominator to vary.

*Positive partial sums.* At each step use the first containing box in the closure check. Any excess of its score over the true partial sum persists or increases, because the increments agree and subsequent containment only increases the upper bound. Thus a path of strictly positive partial sums ending at 135 must begin at an initial box of score exactly 7 and must always enter a box of exactly the updated score.

The checker records these equalities of scores and follows them backwards from every box with score 135. It fails if a cycle is encountered in this traversal. Exactly three paths reach an initial box. All have the indicated length, factors and final 30 letters. The three possibilities for their first three letters are
```math
(10,9,2),\qquad(10,9,14),\qquad(12,5,2).
```
For the first path exhaust $d$ modulo $5^7=78125$ and for the second exhaust $d$ modulo $13^4=28561$. These exponents are $`1+\sum_i v_p(a_i g_i)`$ for the respective primes. At each step impose divisibility of $d+g b$ by the $p$-part of $a$, compute $d(d+g b)/(ag)$ at precision reduced by $v_p(ag)$, and require the output to be a unit when $p\mid b$. Each test is necessary and the loss of precision suffices by the difference formula for the quadratic map. The longest surviving prefixes have 22 and 17 transitions respectively. Only the third path can attain equality.

*Possible prefixes with sum zero.* No partial sum of an equality block can be negative, since discarding such a prefix would violate the proved bound after restarting. Suppose there were a last nonempty prefix of sum zero. The suffix then restarts with score at least 135, hence exactly 135, and has strictly positive partial sums. By the preceding argument it begins at 12 and is the displayed word.

Write $a,b$ for the last two numerators of the zero prefix. Its last term must have negative increment. Thus $b\ge16$, and since it precedes 12 it is odd, hence at least 17. Its incoming edge is exceptional. The score immediately before it is exactly 17. The first term by itself cannot score zero, so $a$ exists. Starting immediately after the previous zero, or at the original start if there was none, the partial sums up to $a$ are positive. The initial bonus can only raise them. Some box therefore covers $a$ at score at least 17. A larger bound is impossible. It would give a positive bound after $b$ and then cover the whole suffix at a final bound greater than 135. Thus the box has score exactly 17, $a\le194$, and $`17\le b<388`$.

The final test in [quarter.cjs](../../experiments/OddGreedy/quarter.cjs) pulls full sets of residues at the last letter of the displayed word back to its first 12. To pull back over $(a,b,g)$, enumerate odd $q=3,5,\ldots,mg+1$ for each modulus. Retain $d=aq-gb\bmod m$ if $e=(aq-gb)q/g$ is integral, belongs to the target set modulo $m$, and $\gcd(e,\gcd(m,b))=1$. By §14.2 this includes every possible input residue. Pulling back once more over all labels from a possible $b$ to 12 leaves 84 labels with nonempty sets for all moduli. Pulling back again to $a$ and intersecting with the score-17 boxes gives **zero** matches having every intersection nonempty. This excludes the zero prefix and completes the classification.

#### The least witness and exact density

The least starting denominator for an equality block, reading the block from its own starting remainder, is **3,217,423,591**. In particular
```math
\frac{12}{3217423591}
```
is a shorter input for the same 33-letter word. Among all positive integers the natural density of denominators for this word starting with 12 is
```math
\frac{41451520}{278668426961925000}=\frac{94208}{633337334004375}.
```
This uses all integers as the ambient set, before conditioning on oddness or reduction.

Here are the local tests from [stabilityWitness.cjs](../../experiments/OddGreedy/stabilityWitness.cjs). At each prime $p$, require the denominator to be a unit when $p\mid a$, as well as at 2. Require $d+gb$ to be divisible by the $p$-part of $a$ and at 2 require the quotient to be odd. Require $d(d+gb)$ to be divisible by the $p$-part of $ag$, update the denominator by the rational map, and require reduction through the last output. These conditions are sufficient together. They ensure both quotients are integers, greedy selection by $`0\lt gb<2a`$, and the exact cancellation since the output denominator is coprime to $b$. Only the primes in the table divide any $2agb$.

To justify the precision, let $`v_i=v_p(a_i g_i)`$ and let $\delta_i$ equal one when $p=2$ and $a_{i+1}$ is even, zero otherwise. Two inputs $x,y$ following the same label give a difference with numerator $`(x-y)(x+y+g_i a_{i+1})`$. At 2 the second factor is even in the indicated case because both inputs are odd. The loss of digits is at most $`v_i-\delta_i`$. Thus one can start at precision
```math
h=\max\left(1,\ \max_{0\le i<32}\left(1+v_i+\sum_{j\lt i}(v_j-\delta_j)\right)\right).
```
At each step this leaves the required digits for divisibility and parity, and at least one digit afterwards. Exhaust the classes modulo $p^h$. The last two columns result from repeatedly testing whether all entries with the same residue modulo the next lower power of $p$ agree.

|Prime|Initial $h$|Accepted modulo $p^h$|Reduced modulus|Accepted modulo reduced modulus|
|---:|---:|---:|---:|---:|
|2|14|2,048|8|1|
|3|14|531,441|9|1|
|5|7|800|3,125|32|
|7|5|2,156|343|44|
|11|3|253|121|23|
|13|4|208|2,197|16|
|17|3|136|289|8|
|47|2|470|47|10|

The Chinese remainder theorem gives the claimed density by multiplying the last two columns separately. Combining the reduced tests at $2,3,5,13,17$ gives 4,096 classes modulo 142,859,925,000. Testing the least nonnegative representatives against the remaining conditions gives 22 solutions in that first period of the five tests. The least is the integer displayed above. All 22 were rechecked by the full greedy computation with shrinking precision.

**Independent minimum check.** [Sharpness.lean](../../lean/OddGreedy/Sharpness.lean) first checks the smaller witness by kernel reduction. Its separate search uses just the necessary conditions $d\equiv7\bmod24$ from the first transition and the full tests at 5 and 13. It tracks a residue as $x/y$ with $y$ a unit, replacing it by
```math
\frac{x((x+g b y)/v)}{y^2(ag/v)}
```
at a modulus divided by $v$, the $p$-part of $a$. Here neither prime divides any $g$ and neither square divides any $a$. This gives 800 and 208 possible residues respectively. The program pairs them by CRT with $7\bmod24$ and checks the three congruences on every representative. The modulus $24\cdot5^7\cdot13^4=53551875000$ exceeds the proposed minimum. Of the 166,400 classes tested, only the displayed witness passes the full word check in the interval $`18\lt d\le3217423591`$. This last search uses native evaluation.

### 21.3. Sharp bounds when the block continues

Suppose the block is followed immediately by at least $k$ more positive nonunit remainders in the ordinary regime. The following are sharp upper bounds for $6(L-4H)+E$.

|$k$|Boxes retained after $k$ tests|Largest retained score|Sharp upper bound|
|---:|---:|---:|---:|
|0|72,218|135|134|
|1|52,013|128|127|
|2|47,325|121|120|
|3|45,473|114|113|
|4|44,931|112|111|

*Proof.* During the closure check, record an arc from each source box to the selected containing box of every positive successor having all residue sets nonempty. Initially mark every box. At each round keep all boxes with score at most 18 and every box with an arc to a box marked in the previous round. This is a necessary test. For score greater than 18 every nonunit continuation has positive updated upper bound, since a single increment costs at most 18. Its actual label must therefore give a recorded arc to a box whose numerator and residue sets cover the next remainder. Induction on the number of remaining nonunit transitions proves that a covering box with a genuine continuation survives the corresponding number of rounds. This argument uses the upper score of the box even if the actual partial sum has dropped to zero.

For a block with positive total score, discard the prefix through its last partial-sum minimum as in §21.1. The new block has the same final remainder and therefore admits the same continuation. Its last covering box survives $k$ rounds. The retained upper score minus one bounds $6(L-4H)+E$ for the original block. The case of nonpositive total score is automatic.

For $0\le k\le3$, take the first $33-k$ terms of the equality example. Each omitted term decreases the left side by seven. For $4\le k\le17$, the first 16 terms have $H=0$, $E=15$ and leave 17 further nonunit terms. Thus **111 is sharp even with any prescribed continuation length from four through seventeen**. This example gives no sharpness claim for an infinite continuation.

For the unweighted certificate of §14, [the checker](../../experiments/OddGreedy/quarter.cjs) also verifies that every score-17 box has numerator 2. The same last-minimum argument implies any block with $L-4H=17$ ends at 2. Another nonunit numerator would then have to be 3, contradicting §14 on the extended block. Therefore $L-4H\le16$ whenever even one further nonunit term follows. The first 16 terms above attain this. Both equality cases from §21.2 and §14 necessarily go next to a unit fraction.

Combining the bounds, **in every block followed by at least four nonunit terms** we have
```math
\boxed{\displaystyle H\ \ge\ \frac{L-16}{4}+\frac{\max(0,E-15)}{24}.} \qquad (8)
```

### 21.4. Consequences for hypothetical infinite trajectories

For prefix counts $`H_L,E_L`$ in the ordinary regime,
```math
4H_L-L\ \ge\ \max\left(-16,\frac{E_L-111}{6}\right).
```
Consequently either the trajectory is eventually $W$ with no cancellation, or $4H_L-L\to+\infty$. In the first case $4H_L-L$ is bounded. Indeed $E_L$ never decreases, and finitely many exceptional edges force an eventual copy of $W$ by the local three-letter argument. Divergence in the second case may be sublinear.

If $H_L/L\to1/4$, then $E_L=o(L)$. For any fixed length $k$, all but $o(L)$ of the windows of length $k$ in such prefixes follow $W$. More precisely, for a given numerator word of length $k$ the limiting frequency is its number of starting phases in the bi-infinite repetition of $W$, divided by eight. At most $(k-1)E_L$ windows cross an exceptional edge. Within each of at most $E_L+1$ strings, the error from incomplete periods is bounded by a constant depending only on $k$. Singletons contribute at most one each. The same argument includes prescribed cancellation factors and applies along any subsequence on which the ratio approaches $1/4$. In particular each of $8,11,13,16$ has limiting frequency $1/4$ along that subsequence.

This stability result does not force an infinite trajectory of frequency $1/4$ to be eventually periodic. It allows infinitely many departures at zero density.

### 21.5. Reproduction and scope

Run the following commands from the repository root. The finite cover computation can take several minutes.

~~~powershell
Get-Content -Raw experiments/OddGreedy/quarter.cjs | node -
Get-Content -Raw experiments/OddGreedy/stabilityWitness.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/Quarter.lean
.\.elan\bin\lean lean/OddGreedy/Sharpness.lean
.\.elan\bin\lean lean/OddGreedy/CoverArgument.lean
~~~

[Quarter.lean](../../lean/OddGreedy/Quarter.lean) verifies the two finite cover checks by native evaluation. [CoverArgument.lean](../../lean/OddGreedy/CoverArgument.lean) proves the score induction in the Lean kernel assuming initial coverage and closure. Its proof restarts whenever the sum is nonpositive. Connecting those abstract hypotheses to the computed boxes still uses the mathematical argument in §§14.1–14.2.

[Sharpness.lean](../../lean/OddGreedy/Sharpness.lean) checks both witnesses by kernel reduction and verifies the two prime-power exclusions and the minimum search by native evaluation. Native evaluation trusts the compiler. The backward search, the zero-prefix computation, the full density table and the continuation table are JavaScript checks. No full formalization or external replication is claimed. Searches for results on periodic numerator sequences and lower frequencies in the odd greedy algorithm found no matching stability statement. Novelty remains uncertain.

## 22. Counting near-extremal blocks with no numerator ceiling

The stability result and the counting argument in [§4 of the classification paper](Recurrence.md) combine to give an estimate even when no upper bound is imposed on a trajectory in advance.

**Theorem.** Fix $a\ge2$ and an integer $s\ge0$. For any interval of $X\ge2$ consecutive integers put
```math
N=\lceil\log_{13}X\rceil,\qquad R=7s+6,\qquad T=R+4\cdot2^R N,\qquad A=\max(a,16).
```
The number of odd $d$ in the interval with reduced $`a/d<2/3`$ whose first $T$ transitions between nonunit numerators have at most $s$ exceptional edges is at most
```math
(s+1)T^s\,8^{s+1}(2^{s+1}A)^{2s}\,13^R\,2^N. \qquad (9)
```
In particular, for any fixed integer $u\ge-17$ put $s=134+6u$. The number of inputs having **some** prefix of $L\ge T+1$ nonunit terms with $4H_L-L\le u$ is
```math
O_{a,u}\!\left(X^{\log_{13}2}(1+\log X)^{134+6u}\right).
```
The length may depend on the input and can be arbitrarily large. Indeed (7) gives $E_L\le s$ at that length, so it suffices to count the first $T$ transitions. The exponent $\log_{13}2$ is about $0.27024$. When the prefix must be followed by four more nonunit terms, use $s=111+6u$ for $u\ge-16$ by §21.3, both in $T$ and in the logarithmic exponent.

**Proof.** Cut the transition list at its exceptional edges. Each remaining nonempty string follows $W$. Split each string into four-step segments starting immediately after a division by 13 and ending at the next division by 13, with at most three unused steps at each end. The two possible starting phases are 0 and 4 with the numbering of §11. There are at most $s+6(s+1)=R$ single steps including the exceptional ones. There are at least $2^R N$ complete segments.

For a fixed label list, use the following bound through depth $n$ at 13. In each class at depth $t$, count at most $`C\,2^j`$ occupied subclasses at depth $t+j$ for $t+j\le n$. Class depths refer to powers of 13. Two facts from [the transfer argument](Recurrence.md) apply.

* Through one arbitrary step a target bound to depth $2n$ gives an input bound to depth $n$ with constant at most $13C$. This is §4.1 with $p=13$ and branching two.
* Through a complete four-step segment a target bound to depth $n$ gives an input bound to depth $n+1$ with the same $C\ge1$. There are two simple root classes at the first digit. Within either class the map lowers every valuation of differences by one. For $t\ge1$ apply the target bound with starting depth $t-1$. For $t=0$ and $j\ge1$ sum at most $`C\,2^{j-1}`$ over each of the two root classes. The two root calculations appear in [the earlier counting note](Sparsity.md).

To see that the available depth suffices, start with a demand of $N$ digits at the input. Move forward, doubling the demand at each single step and lowering it by one at each complete segment, stopping when it reaches zero. It must reach zero. Otherwise the final demand is at most $2^R N$ minus the number of complete segments, which is nonpositive. A target bound at depth zero holds for every set with $C=1$. Pull back to the start to obtain at most $13^R2^N$ classes modulo $13^N$. Each gives at most one integer in the interval.

There are at most $(s+1)T^s$ choices of the exceptional positions and at most $8^{s+1}$ choices of the phases of the intervening strings. Since a numerator can grow by a factor less than two on an exceptional step and otherwise stays at most 16, all numerators are at most $2^s A$. Each exceptional label has fewer than $(2^{s+1}A)^2$ choices of raw numerator and factor. The starting numerator and earlier labels determine its source. Multiplying proves (9).

**Growing allowances.** Formula (9) also gives $X^{\log_{13}2+o(1)}$ for fixed $a$ and $s=o(\sqrt{\log X})$, provided the prefix reaches the stated $T$. The logarithm of the extra factor beyond $2^N$ is $O_a((s+1)^2+(s+1)\log(1+\log X))$. The thresholds are large. A density bound at a fixed allowance does not settle existence of a single integer with an infinite expansion, or give a density estimate for a union over unrestricted allowances.

## 23. A lower bound on every prime factor along W

Suppose a run follows the uncancelled pattern $W$ from any phase, with step index $j$ starting at zero. Denote the unit fraction subtracted by $1/q_j$. A prime $p$ other than 2, 11 or 13 can divide $q_j$ only if
```math
j\le 3p+2.
```
On an infinite W tail the three excluded primes cannot occur either. The [prime factor paper](PrimeDelay.md) gives a stronger asymptotic estimate. Every prime dividing a late $q_j$ on such a tail would satisfy
```math
p\ge (1/16-o(1))j\log_2\log_2 j.
```
The same method applies to all eight patterns of §20 with the specified treatment of cancellation. The new step beyond §17 is a bound at a particular position independent of the starting denominator.

For an eligible prime, track $`-d_i/a_i`$ modulo $p$. The update is a quadratic fixing zero, and $p\mid q_j$ forces the first zero at time $j+1$. The paper bounds the number of reachable states using the images of successive quadratic maps. Its asymptotic argument invokes [Juul's finite-field image theorem](https://arxiv.org/abs/1706.07458) after proving a condition on the critical values for these specific maps.

Two [graph computations](../../experiments/OddGreedy/primeDelay.cjs) give an exact cutoff. For W, the last possible step for any eligible prime up to 10,000 is 751, attained at $p=9949$ for a suitable starting phase. [Lean](../../lean/OddGreedy/PrimeDelay.lean) verifies the finite inputs to the general bounds. The cutoff is a JavaScript computation and the asymptotic argument is a prose proof. The result permits arbitrarily long finite runs and leaves the existence of a fixed denominator for an infinite run open.

## 24. Integrality and six complete periods

The [follow-up paper](PrimeTest.md) asks whether §23 can force the pattern to stop. Write $`a_i=W_{i\bmod 8}`$ and continue the forced recurrence over the rationals,
```math
D_0=d,\qquad Q_i=(D_i+a_{i+1})/a_i=U_i/V_i,\qquad D_{i+1}=D_iQ_i,
```
with $`U_i/V_i`$ in lowest terms. For every $t\ge1$ one can arrange $8t+1$ genuine uncancelled transitions followed by nonintegral choices forever, while $`d,U_0,U_1,\ldots`$ stay pairwise coprime and coprime to 286. Every prime factor of $U_i$ still obeys §23. Thus the first-visit argument misses the failure of integrality.

For bounded integer weights $c_i$, the paper proves that $`\sum_i c_i/U_i`$ is rational if and only if $`c_i/V_i`$ is eventually constant. In particular, an infinite repetition exists if and only if $`\sum_i 1/U_i`$ is rational for some odd $`d>12`$. This is a reformulation. The uniform irrationality question remains unresolved.

Two searches exclude 49 transitions of $W$ from $8/d$ at phase zero for odd $`12\lt d\le10^{29}`$. Only $d=28884359134893534944640755037$ gives 48 uncancelled transitions in that range. The Lean kernel verifies its exact choices and subsequent termination. The enumeration uses both [JavaScript](../../experiments/OddGreedy/sixBlocks.cjs) and [Lean native evaluation](../../lean/OddGreedy/SixBlocks.lean). The [proof of coverage and reproducibility details](PrimeTest.md#4-six-periods-and-the-first-failure) give the scope of each check.

## 25. Two products of choices and a sharp 13-step test

Suppose a run begins at phase zero of $W=(8,11,16,13,16,11,8,13)$ and completes 13 uncancelled transitions. Write $`q_0,\ldots,q_{12}`$ for the odd denominators of the unit fractions subtracted. Put
```math
A=q_3q_4,\qquad B=q_5q_6.
```

**Proposition.** For every $r,s\ge1$, the products $A^uB^v$ with $u,v\ge0$ run through **every** invertible residue modulo $11^r13^s$. Thirteen transitions suffice and twelve do not. In particular the prime factors occurring in these four choices cannot all belong to a proper subgroup of those units.

**Finite calculation.** The exact updates $`a_iq_i=d_i+a_{i+1}`$ and $`d_{i+1}=d_iq_i`$ imply
```math
a_i q_i^2+a_{i+2}=a_{i+1}(q_i+q_{i+1}),\qquad 0\le i<12.
```
Also $11\nmid d_{13}$ because $a_{13}=11$ is reduced. In particular $11\nmid q_{12}$. These facts imply the following table.

| Prime $p$ | $A\bmod p$ | $B\bmod p$ | Test modulo $p^2$ |
|---|---:|---:|---|
| 11 | 2 | 2 or 7 | At least one of $A^{10},B^{10}$ differs from 1 modulo 121 |
| 13 | 6 | 12 | $A^{12}$ differs from 1 modulo 169 |

Here is one way to reproduce the table. Work from $q_i$ modulo $p^k$. Divide the left side of the adjacent-choice equation by $a_{i+1}$ and subtract $q_i$. Division by a unit uses its inverse. Division by $p$ requires a zero residue modulo $p$ and costs one digit. At the last division a single remaining digit suffices to test divisibility.

- Starting from $q_1\bmod11$, run through the equation at index 4. This gives $A\equiv2\bmod11$.
- Starting from $q_3\bmod169$, run through index 10, testing divisibility at 6 and 10. This gives the entire row at 13.
- Starting from $q_5\bmod121$, run through index 11, testing divisibility at 8 and retaining $q_{12}\not\equiv0\bmod11$. This gives the possibilities for $B\bmod11$. If $B^{10}\equiv1\bmod121$, then $q_5\not\equiv1\bmod11$.
- Starting from $q_3\bmod121$, run through index 4. With $A\equiv2\bmod11$, a failure $A^{10}\equiv1\bmod121$ forces $q_5\equiv1\bmod11$. Thus both failures cannot occur together.

The theorem `PairProducts.pair_products` in [PairProducts.lean](../../lean/OddGreedy/PairProducts.lean) proves the table from the exact update equations and final unit condition in the Lean kernel. No restriction on the size of the initial denominator is used.

**From the table to all powers.** The residues 2 and 7 have order 10 modulo 11, and 6 has order 12 modulo 13. A primitive root $g$ modulo an odd prime $p$ remains primitive modulo every $p^k$ if $g^{p-1}\not\equiv1\bmod p^2$. Indeed, raising $1+cp^j$ with $p\nmid c$, $j\ge1$, to the power $p$ increases the valuation of its difference from 1 by exactly one, by the binomial theorem. Thus the order multiplies by $p$ at each lift. See also [Jan Snellman, *Number Theory, Lecture 5*](https://courses.mai.liu.se/GU/TATA54/Lectures/lecture5.pdf).

Consequently $A$ generates the units modulo $13^s$, and at least one of $A,B$ generates them modulo $11^r$. We must also show that the two coordinates can be chosen independently. Modulo 143 the order of $A$ is $\mathrm{lcm}(10,12)=60$. If $B=A^u$ there, the order of $B$ modulo 11 forces $u$ odd, while $B\equiv-1\bmod13$ forces $u\equiv6\bmod12$. Thus $B$ lies outside the 60 powers of $A$, and together they generate all 120 units.

For the higher powers let $H$ be the subgroup generated by $A,B$. Its order is divisible by 120 by reduction modulo 143, and by $11^{r-1}$ and $13^{s-1}$ by the two projections. These three integers are pairwise coprime. Their product is the entire group order by the Chinese remainder theorem. Nonnegative exponents suffice because the group is finite.

**Sharpness and an excluded family.** The start $8/56723619308893$ makes 12 uncancelled transitions. Both products are 112 modulo 121, of order only 10. They therefore cover just 10 of the 110 units modulo 121. This rules out a thirteenth transition. The same conclusion holds for every
```math
d=56723619308893+2^{22}143^4 t,\qquad t=0,1,2,\ldots.
```
In the first 12 divisions the total possible digit losses at 2, 11 and 13 are respectively 21, 3 and 3. The displayed modulus therefore retains parity and the required unit tests throughout. The first seven divisions cost only two digits at 11, so both products are preserved modulo 121. The loss bound follows by subtracting the two updates $x(x+b)/a$ as in §11.2. On these 13 transitions the only possible cancellation within $W$ would be on $13\to8$ followed by $8\to11$, already ruled out in [§4 of the follow-up paper](PrimeTest.md). Thus allowing reductions gives no escape.

**Independent check.** [pairProducts.cjs](../../experiments/OddGreedy/pairProducts.cjs) follows the denominator recurrence over all starting residues modulo $11^4$ and $13^4$. It finds 112 and 104 passing local starts respectively, with 28 and 4 distinct ordered pairs of product residues modulo the corresponding prime square. It checks generation modulo 143 and uses full integer greedy subtraction on the boundary examples. For $d=23831084131677$ the run completes 13 transitions with $(A,B)\equiv(13,112)\bmod121$, illustrating why the proof allows either product to lift at 11.

~~~powershell
Get-Content -Raw experiments/OddGreedy/pairProducts.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/PairProducts.lean
~~~

The group argument and the infinite family are written proofs. This local restriction holds in every sufficiently long run of $W$. It does not force a failure on an infinite run, and it makes no assertion that the trajectory itself visits every residue.

## 26. What overlapping 13-step windows can rule out

The [paper on overlapping windows](ProductRuns.md) classifies the pair $(A,B)$ of §25 modulo $11^2 13^2$. Of 112 types possible in a 13-step window, 32 allow the next prescribed step. **Every finite ordering of the 32 continuing types occurs.** A single [constructed denominator](../../lean/OddGreedy/productStart.txt) gives at least 8,206 genuine transitions from $8/d$ and visits all 1,024 ordered pairs. In an infinite run the observations $A\bmod169$ and $B\bmod121$ would nevertheless each have to be nonperiodic on every tail. Agreement across $t$ consecutive periods forces the corresponding denominators at phase 3 to agree modulo $13^{2t+1}$ and $11^{2t+1}$ respectively.

There is a second way to test the indefinite repetition question. Let $`P=F_{10}\circ\cdots\circ F_3`$ be the eight prescribed rational maps starting at the first 13, where $`F_i(x)=x(x+a_{i+1})/a_i`$. Define
```math
T(z)=\frac{P(205+286z)-205}{286}.
```
For nonnegative integer $z$, once an iterate of $T$ leaves the integers no later iterate can be an integer. Infinite repetition of $W$ is equivalent to infinitely many integer iterates for one such $z$. An isolated integral endpoint can conceal an even denominator in the last period. The proof shows why that failure cannot occur in any earlier period. We have not ruled out an orbit consisting entirely of integers.

[Lean](../../lean/OddGreedy/ProductRuns.lean) checks the tables and the abstract induction. The [independent native replay](../../lean/OddGreedy/ProductWitness.lean) checks the long witness through the adjacent-choice equations. The [paper](ProductRuns.md#4-verification-and-limitations) gives the written proofs, the exact scope of verification and reproduction commands.

## 27. Square divisibility and the seventh iterate

The [polynomial paper](Polynomial.md) proves that whenever $T(z)$ is integral for $z\ge0$ integral,
```math
(205+286z)^2\mid T(z)-z.
```
On any uncancelled reduced trajectory $`q_i^2\mid D_j+a_j q_i`$ for every later denominator $D_j$. For $W$, the choice $j=i+8$ yields the integer
```math
L_i=\frac{D_{i+8}+a_i q_i}{q_i^2}.
```
Outside a fixed finite set, the primes dividing these integers occur in exactly one $L_i$ and never in a greedy choice in the run. Counting prime powers, their product has logarithm $(254+o(1))\log D_i$ along long finite prefixes. The proof uses a [theorem of Bugeaud, Evertse and Győry](https://arxiv.org/abs/1708.08290) and gives no explicit threshold.

Two exhaustive searches found five nonnegative $z\le5\cdot10^{32}$ for which $T^7(z)$ is integral. All five fail at $T^8(z)$. This concerns starts $13/(205+286z)$. [Lean](../../lean/OddGreedy/PolynomialSteps.lean) checks both divisibility results under their update hypotheses and the five individual computations. The interval coverage uses the [JavaScript search](../../experiments/OddGreedy/polynomialSearch.cjs), [C audit](../../experiments/OddGreedy/polynomialAudit.c) and written proof. The existence of an unrestricted infinite orbit remains open.

## 28. Comparing the two prime products

The [new comparison](PrimeGap.md) starts at the first 13 and continues the prescribed equations over the rationals. Let $A_i$ and $B_i$ be the parts of $q_i$ and $L_i$ outside $2,11,13$, counting multiplicities. After arbitrarily long genuine prefixes, these two sequences can remain pairwise coprime forever, with all their prime factors above any chosen cutoff, even though the prescribed choices become nonintegral.

Their relative sizes carry more information. For $`C_i=\prod_{j=0}^7 a_{i+j}^{2^{7-j}}`$, set
```math
R_i=\frac{a_i^{256}A_i^{254}}{C_iB_i}.
```
An infinite genuine repetition forces $`R_i>1`$ for all $i$. From the first failure of a denominator to be a unit at $2,11$ or $13$, every 128 consecutive ratio indices contain a value below $2^{-80}$. Eventually every eight consecutive indices do. The [proof](PrimeGap.md) gives a sharp limiting constant. [Lean](../../lean/OddGreedy/PrimeGap.lean) proves the integer inequality behind the genuine-run bound and checks the finite reductions. [JavaScript](../../experiments/OddGreedy/primeGap.cjs) tests exact examples. Forcing even one such low value for every ordinary start is still open.

## 29. How many starts can avoid a low ratio?

In any progression of $X\ge2$ nonnegative integers $z$ with common difference prime to 13, at most $6X^{0.26961}$ can keep every $R_i$ at least $2^{-80}$ through index
```math
4\left\lceil\frac{1152}{1151}\log_{13}X\right\rceil+128.
```
The [proof](Fourier13.md) counts all starts satisfying a necessary condition modulo powers of 13. The two inverse branches have normalized derivatives whose quotients separate after a calculation modulo $13^3$. Combining this with a moment estimate gives Fourier decay and a small improvement over the exponent $\log_{13}2=0.270238\ldots$ from counting branches alone.

Combining the interval search of §27 with §28 also gives $`R_i<2^{-80}`$ for some $i\le186$ for every integer $0\le z\le5\cdot10^{32}$. [Lean](../../lean/OddGreedy/Fourier13.lean) checks the five individual candidates and the finite certificates for the Fourier argument. [JavaScript](../../experiments/OddGreedy/fourier13.cjs) compares the tree with direct iteration. The analytic argument remains a written proof. A single exceptional integer would suffice for infinite repetition, and the count still allows one.

## 30. Joint restrictions at 2, 11 and 13

The [joint search and counting argument](JointPrimes.md) excludes every $0\le z\le10^{38}$ at the checkpoint $D_0=205+286z$. A local condition fails by index 85, so §28 forces $`R_i<2^{-80}`$ by index 212. The [forward search](../../experiments/OddGreedy/jointSieve.c) and [backward audit](../../experiments/OddGreedy/jointAudit.c) agree on the 431,992,247 preliminary matches, all intermediate counts and the exact list of 59 finalists. [Lean](../../lean/OddGreedy/JointPrimes.lean) separately checks all 59 at each prime. Exhaustive coverage relies on the C programs and the written proof.

In any interval of $X\ge2$ starts, at most $300X^{0.26960}$ can avoid a ratio below $2^{-80}$ through index $4\lceil\log_{13}X\rceil+138$. The exponent improves slightly on §29 while the constant increases. Every finite collection of compatible local choices still has ordinary integer representatives. We have no proof that all infinite branches require unbounded representatives.

## 31. One gcd for all three primes

Start at the first 13 as in §30. For $s\ge1$ write $U_{i,s}$ for the reduced numerator of $`D_{i+8s}/D_i-1`$, continuing over the rationals after failure. The [gcd calculation](ReturnGcd.md) gives
```math
r_{i,s}=\frac{U_{i,s}}{\gcd(U_{i,s},U_{i+1,s})}
=\gcd\big(a_i,\mathrm{num}(D_{i+8s}+a_{i+1})\big),
\qquad r_{i,s+1}\mid r_{i,s}\mid a_i.
```
The triple $`(r_{0,s},r_{1,s},r_{2,s})`$ stays at $(13,16,11)$ exactly when the fixed start survives forever. A failure forces the corresponding entry to become 1 permanently. Equivalently every failed start has infinitely many indices $i$ with $`U_{i,1}\mid U_{i+1,1}`$. A survivor has none.

There is a [single test at each checkpoint](ReturnGcd.md#31-a-single-quadratic-at-the-checkpoint). For $s\ge1$,
```math
G_s=\gcd\big(2288,\mathrm{num}((D_{8s}+224)^2+143)\big)
=r_{0,s}r_{1,s}r_{2,s}.
```
Defining $G_0$ by the same quadratic, $`G_{s+1}\mid G_s`$ for every $s\ge0$. Exactly $2\cdot512^s$ classes of $z\bmod 4\cdot20939776^s$ have $G_s=2288$. Each passing class has 512 passing lifts among 20,939,776. This determines the exact fraction at each finite depth and leaves open whether a single ordinary integer can stay in those classes forever.

In $0\le z\le10^{38}$, [two exhaustive enumerations](ReturnGcd.md#5-a-sharp-finite-bound-for-the-first-failure) find exactly eight starts with $G_8=2288$. None has $G_9=2288$. Every start passing through index 67 is among the eight. Six fail at 66 and two at 68. Thus the sharp maximum first failure index is **68**, improving 85 in §30 and giving a low ratio by index 195. The sharp maximum first divisibility index is **60**. Lean checks the eight starts. Coverage of the interval relies on the C searches and the written argument.

A different comparison fixes $i$ and doubles $s$. For a surviving prime $p$, the inequality $`v_p(U_{i,2s})\lt v_p(U_{i,s})`$ must occur somewhere in every four periods at 2 and 13 using $`s\in\{1,2\}`$, and every ten periods at 11 using $`s\in\{1,2,4\}`$. After failure at $p$ these losses eventually cease at every lag. [Lean](../../lean/OddGreedy/ReturnGcd.lean) proves the integer gcd argument on genuine segments, the binary return check and the combinatorial bounds under their local hypotheses. [JavaScript](../../experiments/OddGreedy/returnGcd.cjs) tests the identities and the necessity of lag 4 at 11. The [proof and limitations](ReturnGcd.md) explain why forcing a first decrease of the triple for every integer is still open.
