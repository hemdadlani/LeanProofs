# Eight possible periodic tails for the odd greedy algorithm through numerator 43

Research note · 17 December 2026 · [Project report](report.md) · [Earlier counting result](Sparsity.md)

## Abstract

For the odd greedy Egyptian fraction algorithm, we give a computer-assisted classification of periodic numerator words with entries from 2 through 43 that occur for arbitrarily many finite repetitions. There are exactly eight primitive words up to rotation. Every infinite trajectory eventually staying in this range would eventually follow one of the eight. We also give a power bound for the number of starting denominators yielding long runs in this range. In particular, the exceptional set for infinite confinement from the start has size at most $X^{\log_{19}8+o(1)}$ in any interval of $X$ consecutive integers. The argument covers changes between different repeated words.

**What remains open.** The starting denominator in a finite construction can depend on the requested length. No single positive integer is proved to realize any infinite tail. The counting bound has very large constants and leaves room for isolated exceptions.

## 1. Problem and results

Given a reduced positive remainder $`a/d<2/3`$ with $d$ odd, choose the least odd $q$ with $aq\ge d$ and subtract $1/q$. Below $2/3$ this agrees with the distinct greedy rule started afresh. We work with the ordinary rule, which is also the eventual rule for a nonterminating distinct expansion, as explained in [§11 of the report](report.md). [Erdős problem 282](https://www.erdosproblems.com/282) asks whether the odd algorithm always stops.

We call a finite word primitive if it is not a repetition of a shorter word. A repetition of length $m$ here means $m$ complete periods, including the transition back to the first numerator. The **labels** in the table specify cancellation on each transition as well as the reduced numerators.

|Name|One period of reduced numerators|Cancellation factors|
|---|---|---|
|W|8, 11, 16, 13, 16, 11, 8, 13|All 1|
|A|19, 20, 29, 20, 19, 34, 25, 34|All 1|
|B|16, 19, 32, 29, 26, 23, 34, 29|All 1|
|C|23, 24, 25, 36, 23, 30, 37, 30|All 1|
|D|27, 32, 37, 24, 35, 36, 37, 40|All 1|
|F|18, 29, 32, 43, 24, 29, 36, 43|All 1|
|J|16, 19, 32, 21, 34, 43, 24, 29|All 1|
|Z|43, 26|3 on the descent, 1 on the ascent|

**Theorem 1 (classification).**

1. For every word above and every $m\ge1$, infinitely many reduced inputs realize $m$ periods with the indicated factors.
2. There is an absolute constant $K$ such that any finite block whose reduced numerators stay in $`[2,43]`$ has its transition labels partitioned into at most $K$ contiguous pieces. Each piece is either a single transition or a segment of a repetition of one row of the table.
3. The table is exhaustive up to rotation for primitive numerator words in this range admitting arbitrarily many repetitions, even if the factors are unspecified. An infinite trajectory eventually staying in this range must have one of the indicated eventual labelled tails.

Thus if a nonterminating trajectory has numerator limsup below 44, the only possible values are $16,34,37,40,43$. In particular 34 is the first ceiling after 16 to permit a new primitive repeating word. All seven uncancelled periods have length eight. This is consistent with the pair-return congruence reported in [Yi Yu's December 2026 preprint](https://aixiv.online/abs/2612.01527). The proof below does not rely on that preprint.

**Theorem 2 (sparsity).** Write $\beta=\log_{19}8=0.7062267400\ldots$. There are absolute constants $`C_0,C_1,K'`$ such that in any interval of $X\ge2$ consecutive integers, at most
```math
C_1 X^\beta (1+\log X)^{K'}
```
denominators start a run staying in $`[2,43]`$ for at least $\lceil C_0(1+\log X)\rceil$ transitions. We allow any of the 42 possible initial numerators and require reduced inputs below $2/3$. The bound also applies to infinite confinement **from the start**. The stronger exponent from the [earlier note](Sparsity.md) still applies to ceiling 31. The new bound handles a larger alphabet. We make no density claim for a union over arbitrary, unbounded entry times from outside the alphabet.

## 2. Transition graphs and a finite decomposition

Put $r=aq-d$, $g=\gcd(r,dq)$ and $b=r/g$ at a nonterminal step. The next reduced denominator is $e=dq/g$. The label $(a,b,g)$ has $g$ odd, $a,b$ of opposite parity, $`gb<2a`$ and $\gcd(a,gb)=1$. We have
```math
d=aq-gb,\qquad e=f(d)=\frac{d(d+gb)}{ag}.
```
Two successive labels $(a,b,g),(b,c,h)$ with choices $q,s$ satisfy
```math
s=\frac{aq^2+ghc}{gb}-q. \qquad (1)
```
The numerator on the right before division must be a multiple of $2gb$ since $q+s$ is even.

### 2.1. A rank certificate

Start with one vertex for every label satisfying the listed constraints in the range, with arcs between all consecutive compatible labels. A path describes a possible list of labels, with some paths that cannot arise arithmetically. We only need that every genuine list is included at the outset.

For an even $M$, attach to each vertex the odd residue of its choice $q$ modulo $M$. Lift an arc by (1) for every eligible odd $q$ modulo $Mgb$. This covers all possibilities since adding $Mgb$ to $q$ preserves the test and the resulting residue of $s$. Compute the strongly connected components of this finite directed graph and number them in topological order. Keep a base arc if some lift stays inside one component.

The essential property is a **rank**, a positive integer on each incident lifted vertex which never decreases along a lifted arc and increases strictly when the base arc is discarded. [recurrence43.cjs](../../experiments/OddGreedy/recurrence43.cjs) checks this independently of the correctness of the component search by enumerating positive denominator representatives
```math
d=3a-gb+2aj,\quad 0\le j\lt Mgb/2.
```
It forms $q=(d+gb)/a$, $e=dq/g$ and $s=(e+hc)/b$ and tests integrality and oddness. In the implementation the first $gb$ candidates identify the valid congruence classes of $j$ modulo $gb$. Shifting by $gb$ adds $2gb$ to $q$, so preserves validity. The rank comparison is checked on every valid lift. The code bounds the integer arithmetic and uses the same graph and ranks for both enumerations.

If the base graph has $v$ vertices, a lifted path has at most $vM/2$ strict increases. Cutting between the endpoints of each discarded arc therefore divides a genuine path into at most $1+vM/2$ retained subpaths. In an infinite path only a finite prefix is affected. Acyclic transitions may occur far from either end of a finite path. This is why we use a bounded number of pieces rather than asserting a fixed cutoff time.

### 2.2. Remembering longer windows

After each round of moduli, form the directed line graph. Its vertices are the retained arcs, joined when the first ends at the start of the second. A vertex remembers the first label of its underlying window, and retains a separate identifier even when other windows start with the same label. Consecutive windows therefore have the same first-label relation (1). A path of length $l$ in vertices produces $l-1$ such windows with the first $l-1$ original labels. Set aside the last label as a singleton. This at most doubles the piece count, including the case $l=1$.

The ordered moduli at every level are

~~~
2 6 10 14 22 26 18 16 34 38 46 50 54 98 32 58 62 74 82 86 94 106 118 122 42 66 70 78 110
~~~

Starting at window length 6 append

~~~
242 338 250 162 128 578 722 1058 1250 1922 2048 1458 686
~~~

At window lengths 8 through 10 also append 4802. The computation gave the following counts.

|Window length|Vertices before tests|Retained arcs|Distinct first labels with successors|
|---:|---:|---:|---:|
|1|1,169|2,607|672|
|2|2,607|5,193|635|
|3|5,193|6,498|582|
|4|6,498|3,820|412|
|5|3,820|1,518|265|
|6|1,518|114|85|
|7|114|99|77|
|8|99|92|72|
|9|92|76|65|
|10|76|76|65|

The final graph is a disjoint union of ten directed cycles. The code checks all vertices have exactly one successor, verifies closure at the starting vertex on each traversal, and compares the cyclic sequences of full labels against the eight rows in §1 and two additional rows.

|Name|Numerators|Nontrivial factors|
|---|---|---|
|V|8, 11, 16, 13, 22, 23, 16, 17, 32, 13|3 on $32\to13$|
|E|16, 23, 40, 19, 32, 29, 40, 17|3 on both descents from 40|

### 2.3. Two local contradictions

**V.** Start at phase 3, with phases numbered from zero. For the next ten transitions the sum of the 2-adic valuations of $ag$ is 17. It suffices to try the odd initial denominators modulo $2^{18}$. If the current precision is $2^h$, write $v=2^{v_2(a)}$. Test $d+gb\equiv v\bmod 2v$ to obtain an odd quotient. Update using $f$, dividing the modulus by $v$ and inverting the odd part of $ag$. The numbers left after successive tests are
```math
131072,\ 131072,\ 131072,\ 32768,\ 32768,\ 8192,\ 8192,\ 4096,\ 4096,\ 0.
```
Thus a segment of 19 transitions is impossible, allowing up to nine steps to reach phase 3.

**E.** Start immediately after phase 5, where the numerator was 29. Let $y$ be the denominator now at phase 6. The next seven maps up to the next occurrence of 29 have composite $G$ with denominators prime to 29. The eighth step needs $G(y)\equiv-40\pmod{29}$. The roots are $2,5,9,15,21,27$. For every root $G'(y)\equiv0\pmod{29}$, so $G(y)\bmod29^2$ is independent of the lift. In every case $G(y)(G(y)+40)/29\equiv17\pmod{29}$, outside the root list. Two such full periods are impossible. A segment of 23 transitions suffices to contain them.

Both checks are in [localTables.cjs](../../experiments/OddGreedy/localTables.cjs) and [LocalCycles.lean](../../lean/OddGreedy/LocalCycles.lean). Breaking remaining V and E segments into singletons proves the decomposition. For example one can take $K=23\cdot2^9\prod(1+vM/2)$ with the product over all modulus tests and the vertex counts from the table. This is a coarse existence bound.

An infinite path gives an eventual cyclic tail since every stage has only finitely many rank increases and there are finitely many stages. For a primitive word repeated arbitrarily many times the bounded decomposition forces arbitrarily long common segments with some fixed row. Pass to one pair of starting phases among finitely many possibilities. Agreement for an entire common period implies the two infinite repetitions coincide. Each listed word is primitive by inspection. This proves the necessity in Theorem 1.


## 3. Certifying the finite repetitions

We need local solutions at each prime dividing twice the product of $ag$ over one period. For other primes no step introduces a denominator in the recurrence, and any prime dividing an output numerator is among the tested primes.

For each tested $p$ we start at a possibly different phase $i$ with the ball $z+p^k\mathbb Z_p$. One can read a ball as a congruence class with all further digits free. At a step, write $x+p^h\mathbb Z_p$ for the current ball, $r=gb$, $u=v_p(a)$, $v=v_p(ag)$ and $t=v_p(2x+r)$. Check all inputs in it satisfy the local conditions. Specifically $h\ge1$, $h\ge u$, $p^u\mid x+r$, and $x$ is a unit if $p\mid a$ or $p=2$. At 2 require $`h>u`$ and $v_2(x+r)=u$. Test $p^v\mid x(x+r)$. The identity
```math
 f(x+p^h w)=f(x)+\frac{p^h(2x+r)w+p^{2h}w^2}{ag}
```
places the image in the ball of center $f(x)$ and precision $h'=h+\min(h,t)-v$, required to be nonnegative. When $`t\lt h`$, this is onto that ball. After removing the common power the map in $w$ has unit linear coefficient and higher coefficient divisible by $p$. Thus the first digit is bijective and each subsequent digit is uniquely liftable by the same unit derivative.

Two types of successful return are used.

* **Forward inclusion.** The final ball lies in the initial ball. Every initial point continues through as many periods as desired.
* **Reverse inclusion.** Every step is onto as above and the final ball contains the initial ball. Take a point in the initial ball as the desired endpoint. Repeatedly taking preimages in that ball realizes any prescribed finite number of periods. The starting point may change with the length.

All ball data are given below as $p:(i,z,k)$. The superscript $+$ denotes forward inclusion. All unmarked entries use reverse inclusion.

|Word|Local certificates|
|---|---|
|W|$2:(1,1353,11)$, $11:(2,37,2)$, $13:(0,17,2)$|
|A|$2:(4,1,2)^+$, $5:(2,177,4)$, $17:(0,222,2)$, $19:(1,1,2)$, $29:(3,14,1)$|
|B|$2:(3,7,4)$, $13:(5,6,1)$, $17:(7,3,1)$, $19:(2,3,1)$, $23:(0,1,1)^+$, $29:(0,536,2)$|
|C|$2:(4,3,3)$, $3:(0,10,5)$, $5:(0,172,4)$, $23:(1,139,2)$, $37:(7,1,1)$|
|D|$2:(0,69,10)$, $3:(1,28,4)$, $5:(0,1,1)^+$, $7:(0,4,1)^+$, $37:(3,350,2)$|
|F|$2:(5,45,6)$, $3:(1,23,3)$, $29:(2,60,2)$, $43:(0,67,2)$|
|J|$2:(1,25,9)$, $3:(0,1,1)^+$, $7:(0,3,1)^+$, $17:(4,2,1)$, $19:(2,5,1)$, $29:(0,15,1)$, $43:(6,5,1)$|
|Z|$2:(0,1,1)^+$, $3:(0,0,1)^+$, $13:(0,2,1)$, $43:(1,6,1)$|

The checks use [cycleWitnesses.cjs](../../experiments/OddGreedy/cycleWitnesses.cjs) and [CycleBoxes.lean](../../lean/OddGreedy/CycleBoxes.lean). For instance, B at 2 starts at phase 3 with $7\bmod16$. The precisions after its eight steps are $7,6,9,8,9,5,6,1$. All steps map onto their indicated balls. In contrast, B at 23 starts at phase 0 with $1\bmod23$ and returns inside it.

For $m$ periods use at least $m+2$ periods locally and restrict each solution to the same phase-zero segment including its endpoint. By the Chinese remainder theorem approximate the resulting local starts simultaneously by a positive integer $d$ as large as desired. At each prime a precision of $2+\sum v_p(ag)$ over the desired transitions suffices, because taking a difference under $f$ loses at most $v_p(ag)$ digits on integral arguments. This preserves every divisibility, parity and unit condition including the endpoint. The rational iterates and quotients are then integral at every prime, hence integers. Choose $d$ so the initial fraction is below $2/3$. Since $`0\lt gb<2a`$, the prescribed odd quotient is exactly the greedy choice, and the checked coprimality makes the cancellation exact. This proves Theorem 1.

**Worked example.** Start at $19/12234395307558155693$. The numerator list through eight transitions is
```math
19,\ 20,\ 29,\ 20,\ 19,\ 34,\ 25,\ 34,\ 19.
```
Full integer fraction subtraction checks this example and one example of each other row. The script also constructs and independently traces twelve periods per row with shrinking modular precision. These are 96 transitions for each length-eight row and 24 for Z. The trace recovers raw numerators from the actual ceiling choice and checks the gcd before discarding precision.

## 4. Counting changes of pattern

Here is the issue behind Theorem 2. The initial trajectory may spend an arbitrarily long time in a different period before reaching the period we wish to count. Even one family of sets of density zero for each entry time does not by itself give a density-zero union over all possible entry times.

For an odd prime $p$, a ball of depth $t$ is a class modulo $p^t$ in $\mathbb Z_p$. Say a set has bound $(b,C)$ through depth $R$ when within every ball at depth $t$ it occupies at most $C b^j$ descendant balls at depth $t+j$, whenever $t,j\ge0$ and $t+j\le R$. Here $`2\le b\lt p`$ and $C\ge1$. Restricting to subsets preserves the bound and a finite union adds the constants $C$.

Use the following four primes and uniform branching bounds.

|$p$|13|19|37|43|
|---|---:|---:|---:|---:|
|$b_p$|2|8|10|8|

Each retained word has at least one of these primes dividing a numerator. We will use one such prime for a long piece. To count its inputs we must also control the earlier pieces at that **same** prime.

### 4.1. Two elementary transfers

Suppose a map on a subset of $\mathbb Z_p$ satisfies
```math
v_p(f(x)-f(y))=v_p(x-y)+s
```
for distinct arguments, with one fixed integer $s$. Among inputs whose images lie in a target with bound $(b,C)$ through depth $N+\max(0,s)$, we have the same bound through depth $N$. Indeed, within any ball of depth $t$, distinct occupied subclasses at depth $t+j$ must have distinct output classes at depth $t+j+s$, inside one class of depth $t+s$. Truncate both output depths at zero if negative. If the finer depth is nonpositive there is at most one input subclass by integrality. Otherwise the difference between the truncated depths is at most $j$.

One arbitrary step $f(x)=x(x+r)/(ag)$ transfers a bound through depth $2N$ to depth $N$, multiplying $C$ by at most $1+(p-1)/(b-1)$. For proof let $\gamma=-r/2$. On a ball of depth $t$ missing $\gamma$, the shift is $`s=v_p(x-\gamma)-v_p(ag)`$ by the difference factor $x+y+r$. It is constant there and at most $t-1$. On a ball of depth $t$ containing $\gamma$, separate the points according to the first digit differing from $\gamma$. For each $\ell=t,\ldots,t+j-1$ the $p-1$ balls at depth $\ell+1$ splitting away from $\gamma$ give at most $(p-1)Cb^{t+j-\ell-1}$ occupied classes at depth $t+j$. The central class adds at most one. Sum the geometric series. All needed target depths are at most $2N$.

Repeated application of this last estimate alone would have exponential cost in the number of initial transitions. The next two arguments make the cost uniform over the length of each periodic piece.

### 4.2. Periods with a division by $p$

For the four selected primes, each occurrence of $p\mid ag$ in the eight rows has $v_p(a)=1$, $p\nmid g$. Call the steps immediately after one such division through the next such division a segment. If $y$ is its starting denominator, let $G$ be the composition before the last division. All these preceding divisions are by units at $p$. The test for the last step is $G(y)\equiv-r\pmod p$. On each simple root class the whole segment changes the valuation of differences by $-1$, since the last numerator map has derivative $2G(y)+r\equiv-r\not\equiv0$ before division.

The following lists are computations over small finite rings. A phase index specifies the **preceding** division by $p$. The roots are residues of the denominator immediately after that division.

|Word and $p$|Phase and simple roots|Critical root and forced next residue|
|---|---|---|
|W, 13|$3:(6,9)$, $7:(4,11)$|—|
|A, 19|$0:(1,8,13,15)$, $4:(3,4,9,10,14,18)$|—|
|B, 13|$4:(6,12)$|$9\mapsto7$|
|B, 19|$1:(3,6,11,12,13,15,16,17)$|—|
|C, 37|$6:(1,3,11,13,19,21,25,26,30,32)$|—|
|D, 37|$2:(17,22)$, $6:(4,6,13,34)$|—|
|F, 43|$3:(20,28,29,37)$, $7:(24,33)$|—|
|J, 19|$1:(5,12)$|—|
|J, 43|$5:(5,6,8,9,17,28,29,40)$|$21,36\mapsto4$|
|Z, 13|$1:(2,11)$|—|
|Z, 43|$0:(6,37)$|—|

The two critical cases in this table cannot pass another complete segment. As in the exclusion of E, the derivative vanishes modulo $p$, so the next denominator modulo $p$ is determined by evaluating $G$ modulo $p^2$. The forced residue is not a root for the following segment.

On a string of $k$ consecutive simple segments, each segment reads one digit with at most $b_p$ choices. To justify the bound even inside a prescribed ball, note that agreeing on the first root implies the difference valuation drops by exactly one. Therefore input agreement through $t$ digits forces identical choices for the first $\min(t,k)$ segments. Until digit $k$ each deeper split permits at most $b_p$ possibilities. Below a class of depth $k$ the composite shifts valuations by $-k$. By §4.1 a target bound $(b_p,C)$ through depth $N$ pulls back through the whole string with the same bound through depth $N$. With unrestricted target the inputs alone have bound $(b_p,1)$ through depth $k$.

In any contiguous piece of length $l$, the initial part up to the first division, the final incomplete segment and the last complete segment can be set aside. Together they cost at most 24 single steps. The remaining $k$ segments are simple, with $k\ge(l-24)/8$ when the right side is positive. In particular we may count a long piece starting just before its first simple segment, treating the preceding at most eight transitions separately.


### 4.3. Periods whose divisions are units at $p$

For a fixed row with $p\nmid ag$ throughout, consider the map on pairs (phase, residue modulo $p$). There are at most $8p$ such pairs, and the forward path is deterministic. At a given phase the critical residue is $\gamma=-r/2\bmod p$. If this pair ever returns to itself it first does so within $p$ periods. For every such return we checked that the return map $R$ satisfies
```math
R(-r/2)\not\equiv-r/2\pmod{p^2}.
```
The center in this test is the rational number $-r/2$ evaluated modulo $p^2$. Here is the exhaustive list of returning critical pairs for the selected primes among the rows with unit divisions.

|Word|Prime|Critical phase|First return in transitions|
|---|---:|---:|---:|
|W|19|5|8|
|W|37|2|24|
|W|43|4|8|
|D|13|3|8|
|Z|19|0|2|
|J|13|5|8|

Because the first derivative in this return vanishes modulo $p$, the whole critical class has one image modulo $p^2$. After the first return, all visits to this pair are therefore at valuation exactly one from the critical center. In a periodic piece discard the first $16p$ transitions for the moment, or the entire piece if shorter. Every subsequent phase-residue pair has already occurred at least once, since the preperiod and period together have length at most $8p$.

Group inputs by their residue at the beginning of the piece. In each group, on the set of denominators reached after the discarded initial steps, the remaining composite shifts valuations of differences by a fixed $s$ with $0\le s\le l$. At a noncritical pair the factor $x+y+r$ is a unit. At a repeated critical pair, $x$ and $y$ are both congruent modulo $p^2$ to the same return value at distance of valuation one from $-r/2$. Thus $v_p(x+y+r)=1$. The denominator $ag$ is always a unit. This proves the shift assertion by multiplication of the difference factors.

Apply the first transfer in §4.1 to the remaining composite on each of these image sets. Take the union over the at most $p$ groups. Now pull back over the at most $16p$ initial steps by the second transfer. This costs a constant independent of $l$ and requires target depth at most $2^{16p}N+l$ for input depth $N$. We use the first transfer on the actual sets reached after the initial steps, where the return calculation applies. Enlarging those sets to the entire residue classes before applying the shift assertion would require additional justification.

### 4.4. Combining the estimates

For every selected $p$ and every one of the eight periodic pieces of length $l$, a target bound $(b_p,C)$ through depth $A(N+l+1)$ gives an input bound $(b_p,AC)$ through depth $N$, for a single absolute $A\ge2$. This follows from §§4.1–4.3. Increase $A$ if needed to cover a singleton. The application of §4.2 costs at most 24 individual transfers regardless of the number of simple segments. In §4.3 there are at most $16p$ individual transfers, followed in forward time by a map with shift at most $l$.

Consequently a prefix of at most $K$ pieces and $h$ steps costs a bounded factor and requires target depth at most $D(N+h+1)$ for some absolute $D$. Indeed iterate $R\mapsto A(R+l+1)$ at most $K$ times. We may include eight additional singletons by increasing $D$. It is immaterial that the resulting constant is very large.

Put $`N_*=\lceil\log_2 X\rceil`$. Fix a sufficiently large absolute integer $R_0$. In a decomposition into at most $K$ pieces of a run of length at least $`(1+R_0)^K(N_*+1)`$, some piece of length $l$ with preceding length $h$ satisfies
```math
l\ge R_0(N_*+h+1).
```
Otherwise the quantity $`N_*+h+1`$ grows by a factor less than $1+R_0$ at each piece, giving a contradiction. This chosen piece is periodic. Choose a selected prime dividing one of its numerators, for example 13 for W, B and Z, 19 for A and J, 37 for C and D, and 43 for F.

Take $`N=\lceil\log_p X\rceil\le N_*`$. By §4.2 after at most eight additional steps there are at least $(l-24)/8$ simple segments. Choose $R_0$ large enough that this is at least $D(N+h+9)$. Pull their bound back over the prefix. For a fixed description of the pieces the initial denominators occupy $O(b_p^N)$ classes modulo $p^N$. Since $p^N\ge X$, each contributes at most one integer in the interval. The exponent is bounded by
```math
\max\{\log_{13}2,\ \log_{19}8,\ \log_{37}10,\ \log_{43}8\}=\log_{19}8.
```

Finally truncate a longer run at the stated test length $`(1+R_0)^K(N_*+1)`$. A description specifies at most $K$ lengths, each $O(1+\log X)$, and for each piece one of a fixed finite list of rows and phases or a singleton label. Thus there are $O((1+\log X)^K)$ descriptions. Summing proves Theorem 2. It gives density zero for the confined starts without interchanging a countable union over entry times with an asymptotic density.

## 5. Reproduction and limits

Run from the repository root in PowerShell with Node.js 20 and Lean 4.36.0. No additional JavaScript packages are needed.

~~~powershell
Get-Content -Raw experiments/OddGreedy/recurrence43.cjs | node -
Get-Content -Raw experiments/OddGreedy/localTables.cjs | node -
Get-Content -Raw experiments/OddGreedy/cycleWitnesses.cjs | node -
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/LocalCycles.lean
.\.elan\bin\lean lean/OddGreedy/CycleBoxes.lean
~~~

* [Graph search and rank check](../../experiments/OddGreedy/recurrence43.cjs) uses quotient lifts to propose ranks and positive denominator lifts to check them. It contains both implementations in the same script. The graph has not been formalized in Lean.
* [Local computations](../../experiments/OddGreedy/localTables.cjs) and [Lean tables](../../lean/OddGreedy/LocalCycles.lean) check the exclusions and the simple and singular roots for the selected primes.
* [Witness generator](../../experiments/OddGreedy/cycleWitnesses.cjs) and [Lean ball checks](../../lean/OddGreedy/CycleBoxes.lean) verify the given local data. The latter also checks the noncoincidence at first critical returns used in §4.3. The JavaScript tables list those returns explicitly.
* The Lean calculations use native evaluation and rely on the native compiler. The decomposition argument, passage from residue balls to rational examples and transfer of the counting bounds are prose proofs. There is no claim of external replication or peer review.

The classification gives necessary conditions for nontermination, including for trajectories that are already very deep in the algorithm. It proves no positive integer follows V or E indefinitely. It leaves open the integer realization problem for each of the eight other words, as well as trajectories reaching at least 44 infinitely often. No claim is made that 43 is the maximum ceiling accessible by this method.

### Related sources

* [Erdős problem 282](https://www.erdosproblems.com/282), for the general greedy termination question.
* J. Pihko, [Remarks on the “Greedy Odd” Egyptian Fraction Algorithm](https://www.fq.math.ca/Scanned/39-3/pihko.pdf), *Fibonacci Quarterly* 39 (2001), 221–227, and [Part II](https://www.fq.math.ca/Papers1/48-3/Pihko.pdf), 48 (2010), 202–208, for numerator sequences and prescribed increasing runs.
* Y. Yu, [Erdős Problem 282: A Modulo-Eight Law for Numerator-Pair Returns](https://aixiv.online/abs/2612.01527), [Zenodo preprint](https://zenodo.org/records/24765700), 3 December 2026. The abstract reports a restriction on pair returns when reduction factors are squares. The record describes AI-assisted work without human peer review. The computational arguments here make no use of its proof.

Searches for the explicit periods, bounded odd greedy numerator sequences and periodic returns located no prior classification through 43. That negative search does not establish priority. The classification and quantitative extension should be treated as proposed results pending review.
