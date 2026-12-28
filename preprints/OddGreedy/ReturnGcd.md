# A decreasing gcd for a fixed odd greedy start

[Main report](report.md) · [Previous joint search](JointPrimes.md) · [Lean proofs](../../lean/OddGreedy/ReturnGcd.lean) · [Reproducible experiments](../../experiments/OddGreedy/returnGcd.cjs)

## Abstract

We ask whether one ordinary integer can keep the three prime conditions for the word $W$ forever. A single gcd of 2288 with the reduced numerator of $(D_{8s}+224)^2+143$ records the three tests. Each value divides its predecessor. Survival is equivalent to keeping the maximum value 2288 at every period. Among the lifts of each passing residue class, exactly one in 40,898 passes again. We prove the gcd identity by studying the reduced numerators of ratios between denominators one or more periods apart.

Two exhaustive enumerations give a sharp finite result. For $0\le z\le10^{38}$ the first nonunit occurs by index **68**, improving the previous bound of 85. Exactly two starts reach that bound. A second test compares a return of length $s$ with one of length $2s$. At a surviving prime, a power of that prime must disappear in this comparison at least once in every four periods at 2 and 13, and every ten periods at 11. The permitted values of $s$ are just $1,2,4$. At 11 even allowing all three lags $1,2,3$ misses arbitrarily long genuine examples. Whether the gcd must fall below 2288 for **every** start remains open here.

## 1. Returns of the prescribed recurrence

Rotate $W=(8,11,16,13,16,11,8,13)$ to its first 13. With $z\in\mathbb Z_{\ge0}$ put
```math
(a_0,\ldots,a_7)=(13,16,11,8,13,8,11,16),\qquad a_{i+8}=a_i,
```
```math
D_0=205+286z,\qquad q_i=(D_i+a_{i+1})/a_i,\qquad D_{i+1}=D_iq_i.
```
Continue over the rationals after any failure. All $D_i$ increase strictly since $`D_0>16`$ and $`q_i>D_i/16`$. Their only possible denominator primes are in $`S=\{2,11,13\}`$. We say $p$ **survives** if $`v_p(D_i)=0`$ for all $i$. Otherwise let $f_p$ be the first index with nonzero valuation. The [checkpoint theorem](ProductRuns.md#3-an-integer-test-using-only-the-endpoint) and [cancellation argument](PrimeTest.md#4-six-periods-and-the-first-failure) identify simultaneous survival with the desired infinite repetition from this checkpoint. Other starts of the word can be advanced to such a checkpoint.

For $`i\ge0,\ s\ge1`$, let $\mathrm{num}$ denote the positive numerator in lowest terms and write
```math
E_{i,s}=\frac{D_{i+8s}}{D_i}-1,\qquad
U_{i,s}=\mathrm{num}(E_{i,s}),\qquad
r_{i,s}=\frac{U_{i,s}}{\gcd(U_{i,s},U_{i+1,s})}.
```
Here $s$ counts periods, $i$ counts individual steps, and $U$ is local to this note. In particular $r_{i,s}=1$ means $`U_{i,s}\mid U_{i+1,s}`$.

**Theorem 1.** For every $z,i,s$ as above,
```math
\boxed{r_{i,s}=\gcd\big(a_i,\mathrm{num}(D_{i+8s}+a_{i+1})\big).} \qquad (1)
```
Consequently
```math
r_{i,s+1}=r_{i+8,s}\mid r_{i,s}\mid a_i.
```
For each fixed $i$, let $p$ be the unique prime dividing $a_i$. If $p$ survives then $`r_{i,s}=a_i`$ for every $s$. If $p$ fails then $r_{i,s}=1$ for all sufficiently large $s$.

In particular, for a fixed $z$ the triple
```math
\boxed{(r_{0,s},r_{1,s},r_{2,s})}
```
divides $(13,16,11)$ componentwise and decreases by divisibility. Its limit is exactly this triple with the entries for failed primes replaced by 1. Any strict deficit rules out the start. A start for which the product stays divisible by 286 for arbitrarily large $s$ would give an infinite run. For example, at $z=0$ the triple is already $(1,1,1)$ at $s=1$.

**An elementary proof on genuine segments.** Put $`k=8s,\ x=D_i,\ y=D_{i+k},\ a=a_i,\ b=a_{i+1}`$. Write $`q=q_i,\ q'=q_{i+k}`$ and $`t=\prod_{i\lt j\lt i+k}q_j`$. When the segment through $i+k+1$ is genuine,
```math
u=U_{i,s}=qt-1,\qquad v=U_{i+1,s}=tq'-1,\qquad
av=u(xt+a).
```
The last equality uses $`aq=x+b,\ aq'=y+b,\ y=x(u+1)`$. Since $xt\mid y$ and $\gcd(a,y)=1$, we have $\gcd(a,xt+a)=1$. Thus $`u=am,\ v=m(xt+a)`$ for an integer $`m>0`$, so $r_{i,s}=a$. This argument is proved in Lean as **genuine_gcd**. Extending (1) past failure takes more care.

## 2. The local return issue

The main difficulty is that a failure at 2 can briefly be followed by a unit. We record precisely the fact used in the proof of (1).

**Lemma 1.** If $p\mid a_i$ and $D_{i+8s}$ is a unit at $p$, then $D_i$ and $D_{i+1}$ are units at $p$. If $D_i$ is a nonunit at this prime then $D_{i+8s}$ is a nonunit as well.

**Proof.** A negative valuation $u$ evolves to $`2u-v_p(a_i)`$, strictly smaller. Write $`x_j=D_j/a_j`$ so that
```math
x_{j+1}=x_j+(a_j/a_{j+1})x_j^2. \qquad (2)
```
The valuations of $x_j$ are nondecreasing once they reach $`c_p=\max_j v_p(a_j)`$, equal to 1 at the odd primes and 4 at 2. At an odd prime the first positive failure occurs at a letter prime to $p$, since a step from a unit into a multiple of $p$ gives a unit. Hence (2) precludes any return.

At 2 use pairs of steps starting at even indices $2j$, whose letters are odd. Put $`b'=a_{2j},\ e=a_{2j+1}=2^\ell,\ c=a_{2j+2}`$, so $b'c=143$ and the exponents cycle through $4,3,3,4$. With $X=D_{2j}$ write
```math
Y=X(X+e)/b',\qquad Z=Y(Y+c)/e.
```
$Y$ is a unit exactly when $X$ is. Thus the first failure has even index. For $`u=v_2(X)>0`$ the next valuation is $2u-\ell$ if $`u<\ell`$, at least $u+1$ if $u=\ell$, and $u$ otherwise. In particular valuations at least 4 stay at least 4. The only return to a unit has $u=2,\ell=4$. Then $X=4v$ with $v$ odd and
```math
Z=v(v+4)(Y+c)/b'\equiv3\pmod8.
```
Indeed $v(v+4)\equiv5$, $16\mid Y$ locally and $c/b'\equiv143\bmod8$. From an input $X\equiv3\bmod8$ we have $v_2(X^2+143)=3$ and $b'(Y+c)=X^2+143+eX$. Thus the next valuation is negative for $\ell=4$ and positive for $\ell=3$.

A return can only come one or two pairs after the first failure. Valuation 1 leads to a negative valuation, 2 leads to 1 or a return, and 3 leads to at least 4 or to 2. After a return, either the next exponent is 4 and the valuation turns negative, or the next **two** exponents are 3. In the latter case the first gives a positive valuation and the second gives a negative valuation, 1 or at least 4. None allows another return. Within five pairs of the first failure the valuation is permanently negative or at least 4 at the odd letters. Lean's **short_return** checks this finite case split for every starting phase.

For $p=2\mid a_i$ we have $i=2j+1$. If $D_{i+8s}$ is a unit then $D_{2(j+4s)}$ is a unit. A first failure by pair $j+1$ would put this unit at least three pairs later, impossible. Thus both $D_{2j+1}$ and $D_{2j+2}$ are units. $\square$

## 3. Exact gcds even after failure

**Proof of Theorem 1.** Continue to use $`k=8s,\ x=D_i,\ y=D_{i+k},\ a=a_i,\ b=a_{i+1}`$. Direct subtraction and cancellation give
```math
F=\frac{E_{i+1,s}}{E_{i,s}}
 =1+\frac{y}{x+b}
 =1+\frac{x}{a}\prod_{i\lt j\lt i+k}q_j. \qquad (3)
```
For a prime $p$ write $`h=\max(0,v_p(E_{i,s}))=v_p(U_{i,s})`$ and similarly $h'$ at $i+1$. Then $`v_p(r_{i,s})=\max(0,h-h')`$. There is no loss outside $S$ by the last expression in (3).

If there is a loss, then $`h>0`$ forces $`v_p(x)=v_p(y)=u`$. Also $`v_p(F)<0`$ forces $`v_p(x+b)>u`$ and hence $v_p(b)=u\ge0$. If $p\nmid a$ this gives
```math
v_p(x_{i+1})=v_p(x+b)>u.
```
This reaches the threshold $c_p$ in (2). For the binary case here $u=v_2(b)$ is 3 or 4. Thus $`v_p(x_{i+k})>u`$, contradicting $a_{i+k}=a$ and $v_p(y)=u$. A loss therefore requires $p\mid a$ and $u=0$ because consecutive letters are coprime.

Fix $p\mid a$ and $\alpha=v_p(a)$. If $y$ is a nonunit there is no loss by the preceding argument, and $\mathrm{num}(y+b)$ is prime to $p$ for either sign of $v_p(y)$. Otherwise Lemma 1 gives $`v_p(x)=v_p(D_{i+1})=0`$. Hence $`v_p(x+b)=\alpha,\ v_p(F)=-\alpha`$. We obtain
```math
v_p(r_{i,s})=\min(\alpha,h)
=\min(\alpha,v_p(y-x))=\min(\alpha,v_p(y+b)).
```
The last equality uses $y+b=(y-x)+(x+b)$ modulo $p^\alpha$. This proves (1).

Shifting $s$ by one has exactly the same effect on (1) as shifting $i$ by eight. If $`r_{i,s}\lt a_i`$, either $D_{i+k}$ is already a nonunit, or $`v_p(D_{i+k}+b)<\alpha`$ at a unit and the next step has negative valuation. Lemma 1 or persistence of negativity then gives **$r_{i,s+1}=1$**. If $`r_{i,s}=a_i`$ divisibility is automatic. The survival and eventual failure statements follow from the unit update and Lemma 1. $\square$

**Corollary 1.** A fixed start survives simultaneously if and only if
```math
U_{i,1}\nmid U_{i+1,1}\quad\text{for all }i\ge0.
```
It suffices that there be only finitely many exceptions. Indeed $r_{i,1}$ is eventually 8-periodic, with precisely the letters supported on failed primes replaced by 1. In the failure case the divisibilities therefore have natural density
```math
\frac12 {\bf1}_{2\text{ fails}}+
\frac14 {\bf1}_{11\text{ fails}}+
\frac14 {\bf1}_{13\text{ fails}}.
```

If $f$ is the first failure at any prime and $j$ the first divisibility, then
```math
\max(0,f-9)\le j\le\max(3,f-5). \qquad (4)
```
Indeed passing through $i+9$ gives $`r_{i,1}=a_i`$. For failure at an odd prime take the first $i\ge\max(0,f-8)$ with $a_i=p$. Its phase is 0 or 2 modulo 4, respectively for 13 or 11, so $i\le\max(2,f-5)$. For failure at 2 with $f\ge8$, take $i=f-7$, since $D_{f+1}$ is a nonunit. For even $`f<8`$ the two terms $`D_9,D_{11}`$ cannot both be units by the one-return calculation. Use $i=1$ or 3.

By the [previous exhaustive result](JointPrimes.md#1-definitions-and-results) this gives $j\le80$ throughout $0\le z\le10^{38}$. A fresh search in §5 improves this to the sharp value 60. The occurrence of a divisibility at index $j$ uses terms through $j+9$.

### 3.1. A single quadratic at the checkpoint

The three losses can be read from **one** rational number per period. Define
```math
X_s=D_{8s},\qquad Q(X)=(X+224)^2+143,\qquad
G_s=\gcd\big(2288,\mathrm{num}(Q(X_s))\big)\quad(s\ge0).
```

**Corollary 2.** For every $s\ge1$,
```math
G_s=r_{0,s}\,r_{1,s}\,r_{2,s},\qquad G_s\mid G_{s-1}.
```
An infinite repetition from the given start is equivalent to $G_s=2288$ for every $s\ge0$. Moreover
```math
G_s=2288
\iff
T^s(z)=\frac{X_s-205}{286}\in\mathbb Z
\quad\text{and}\quad T^s(z)\bmod4\in\{2,3\},
```
where $T$ is the [checkpoint polynomial](ProductRuns.md#3-an-integer-test-using-only-the-endpoint).

**Proof.** The shift 224 is a multiple of 16 and equals $-205$ modulo 143. Also $2288=16\cdot11\cdot13$. If $`v_p(X_s)<0`$, monicity gives $`v_p(Q(X_s))=2v_p(X_s)<0`$ and all subsequent denominators have negative valuation at $p$. Thus neither side of the product identity contains $p$. For inputs integral at $p$, reduction works directly.

* Modulo 13 the quadratic is $(X_s-10)^2$. This vanishes exactly when $X_s+16$ does, giving $r_{0,s}$.
* At 2, $`13(D_{8s+1}+11)=X_s^2+16X_s+143\equiv Q(X_s)\bmod16`$. The factor 13 is odd. The gcd with 16 is 1 at even $X_s$, 16 at $X_s\equiv\pm1\bmod8$ and 8 otherwise. This gives $r_{1,s}$.
* Modulo 11 the quadratic is $(X_s-7)^2$. For $s\ge1$, let $w=D_{8s-1}\bmod11$ which exists by persistence of negative valuations. Then $X_s=9w(w+13)$, $`Y=D_{8s+1}=6X_s(X_s+16)`$ and $D_{8s+2}=9Y(Y+11)$ in the field. Checking $w=0,\ldots,10$ gives $D_{8s+2}=3$ exactly when $X_s=7$, both exactly when $w=4$ or 5. By (1) this is the test for $r_{2,s}=11$. The predecessor condition is needed for this calculation.

Theorem 1 proves divisibility starting at $s=1$. Initially $G_0$ equals 2288 for $z\equiv2,3\bmod4$ and 1144 otherwise. In the latter case $`v_2(D_1+11)=3`$, so $`v_2(D_2)=-1`$ and $G_1$ is odd. This proves divisibility also at the first step.

The maximal value forces $X_s$ integral at all three primes and hence an ordinary integer. The two odd residues and oddness give $X_s\equiv205\bmod286$. For $X_s=205+286v$ the condition $X_s\equiv\pm1\bmod8$ is exactly $v\equiv2,3\bmod4$. All implications reverse. $\square$

### 3.2. Exact distribution of the first decrease

Put $M=2^{10}11^2 13^2=20939776$. The number of classes of $z\bmod 4M^s$ with $G_s=2288$ is exactly $2\cdot512^s$. More precisely, **each** such class has exactly 512 maximal extensions among its $M$ lifts modulo $4M^{s+1}$. Hence for any fixed $s\ge0$ the natural density of starts with no deficit through period $s$ is
```math
\frac{1}{2\cdot40898^s}.
```

**Proof.** At depth zero the allowed classes are 2 and 3 modulo 4. In each, $X_0$ ranges over a fixed class $\pm1\bmod8$, $7\bmod11$ and $10\bmod13$, with every refinement attained by varying $z$. At a maximal endpoint all preceding periods are genuine by the [endpoint theorem](ProductRuns.md#3-an-integer-test-using-only-the-endpoint), so the regular branches suffice.

Inductively within each maximal class, the map to $X_s$ reaches all refinements of its three indicated residues bijectively at matching local precision. At 11 and 13 a return to the anchor selects 8 and 4 classes respectively at the next two digits, each mapping onto the anchor with an exact loss of two digits of agreement. At 2 we have a prescribed sign modulo 8. Exactly one of $\pm7\bmod16$ has this sign, fixing the first binary branch. The other three pairs have two branch choices each. The final residue modulo 8 has two possible signs. Thus there are $1\cdot2^3\cdot2=16$ lifts at the next ten binary digits. Each branch maps onto its prescribed output sign with an exact loss of ten digits. These are the [one-period lifting laws](ProductRuns.md#2-computing-one-period), with the two extra binary digits retained at both ends. They prove the induction for the next maximal classes. The Chinese remainder theorem multiplies the three counts, giving $16\cdot8\cdot4=512$ and $M/512=40898$. $\square$

This gives the precise limitation of the density argument. Inside each maximal class write its least representative as $u_s\in[0,4M^s)$. Its 512 maximal children have least representatives $u_s+4M^s k$ for 512 distinct digits $`0\le k\lt M`$. For a fixed nonnegative integer to survive, the digit $k=0$ must remain available and be taken forever from some point on. A zero extension keeps the ordinary representative unchanged. The count alone gives no bound on the length of such a sequence.

## 4. Powers that disappear on doubling the return length

The previous test fixes a phase and advances a period at a time. A different question is how much of a single return numerator divides the numerator for twice as many periods. Set
```math
H_{i,s}=\frac{U_{i,s}}{\gcd(U_{i,s},U_{i,2s})}.
```
Say a **drop at $p$** occurs at $(i,s)$ if $p\mid H_{i,s}$. This compares ordinary integers and only uses the prescribed recurrence.

**Theorem 2.** The following table applies separately at each prime. A period $j$ contains the eight starting indices $8j,\ldots,8j+7$.

| Prime | Lags $s$ used | Width in periods |
|---|---|---:|
| 2 | 1, 2 | 4 |
| 11 | 1, 2, 4 | 10 |
| 13 | 1, 2 | 4 |

If $p$ survives, **every** block of the stated width contains a starting index with a drop at $p$ at some listed lag. If $p$ fails, then eventually there are no drops at $p$ at **any** lag. In particular an infinite repetition is equivalent to
```math
286\ \bigg|\ \prod_{i=8j}^{8j+79}\ \prod_{s\in\{1,2,4\}} H_{i,s}
\quad\text{for arbitrarily large } j. \qquad (5)
```
In that case (5) holds for every $j$. The prime factors may come from different terms. The bounds concern the starting indices of comparisons, which may use data beyond the block.

### 4.1. Two expressions for the same loss

With $k=8s$ one has the exact identity
```math
H_{i,s}=\frac{U_{i,s}}{\gcd(U_{i,s},U_{i+k,s})}
\quad\text{and}\quad
H_{i,s}\mid \prod_{t=i}^{i+k-1}r_{t,s}\mid 335036416^s. \qquad (6)
```
Indeed $`E_{i,2s}=E_{i,s}+(1+E_{i,s})E_{i+k,s}`$. At a prime of $U_{i,s}$ the factor $1+E_{i,s}$ is a unit. Thus the two gcds have the same valuation, including when the second summand has a pole. The net loss of valuation is at most the sum of the one-step losses, giving the divisibilities by (1), since $`\prod_{i=0}^7a_i=2^{14}11^2 13^2`$.

This proves the failed-prime assertion directly. For every $t$ after the first failure at $p$, the factors $r_{t,s}$ are prime to $p$ for **all** $s\ge1$. This is immediate at an odd prime, and at 2 any possible return to a unit is over by $f_2+6$, before $t+8s$. Thus a drop at $p$ requires $`i\lt f_p`$ if $f_p$ is finite.

### 4.2. Recovering the local choices

Suppose now $p$ survives. Write
```math
h(j,s,t)=v_p(U_{8j+t,s})=v_p(D_{8(j+s)+t}-D_{8j+t}),\qquad 0\le t<8.
```
The equality follows from the unit hypothesis. By (6) a drop in period $j$ at lag $s$ means $`h(j+s,s,t)\lt h(j,s,t)`$ for at least one $t$.

For a period let $`d_t=D_{8j+t}`$. The following observations encode its local row. The [one-period calculation](ProductRuns.md#2-computing-one-period) gives the possible inputs and regularity. We give the residue details to specify how the comparisons read the choices.

* At 2 use the four residues $`d_0,d_2,d_4,d_6\bmod4`$. Each is 1 or 3. On a pair with $e=16$ the allowed inputs are $\pm7\bmod16$, and with $e=8$ they are $\pm1\bmod8$. Thus the bit distinguishes the two branches in each pair.
* At 13 use $`d_1\in\{6,9\}`$ and $`d_5\in\{4,11\}`$ modulo 13. The entire row modulo 13 is $`(10,d_1,8,1,5,d_5,1,11)`$.
* At 11 use $`d_3\in\{1,3,6,8\}`$ and $`d_7\in\{4,5\}`$ modulo 11. The row is $`(7,9,3,d_3,d_4,d_5,6,d_7)`$. The pair $`(d_4,d_5)`$ is $(10,2)$ for $`d_3\in\{1,8\}`$ and $(6,9)$ for $`d_3\in\{3,6\}`$. In particular $d_5$ identifies which pair of possibilities contains $d_3$.

For the odd primes these lists follow by substituting the eight and four continuing input residues of [§2.1](ProductRuns.md#21-odd-primes) into the recurrence, retaining $p^3$ at entry and dropping a digit at each division by $p$. The inputs have the required anchors even under survival at just this prime. The initial value has them by definition and subsequent ones by the local divisions and the immediately preceding step. Each displayed combination occurs.

Two facts now control the argument.

1. **Propagation.** For any one of the displayed observations at phase $t$, equality of its values in periods $j,j+s$ is exactly $h(j,s,t)\ge b$, where $b=2$ for the binary bits and $b=1$ at odd primes. If there is no drop in period $j$ at lag $s$, equality therefore implies equality in periods $j+s,j+2s$.
2. **Repeated blocks.** If the $s$ consecutive rows starting at $j$ agree with the next $s$ rows, then
   ```math
   h(j+s,s,0)=h(j,s,0)-s\lambda_p,\qquad
   (\lambda_2,\lambda_{11},\lambda_{13})=(10,2,2). \qquad (7)
   ```
   In fact for a step $F(x)=x(x+b)/a$ we have $F(x)-F(y)=(x-y)(x+y+b)/a$. At both odd primes agreement of the rows makes $x+y+b$ a unit at every step by the regularity calculation in the [local tables](../../lean/OddGreedy/ProductRuns.lean). There are two divisions by $p$ per period. At 2, corresponding odd inputs to a pair agree modulo 4, so the first factor $x+y+e$ has valuation one. The analogous factor at the next step is odd. The net loss is $\ell-1$ per pair. All differences are nonzero by strict real growth. Thus (7) forces a drop in period $j$ at lag $s$.

### 4.3. A short combinatorial argument

Consider five observations $A,B,C,D,E$ equally spaced by $s$ periods. Suppose at least two of $A,B,C$ coincide. Assume propagation for lag $s$ at each of the first three positions and for lag $2s$ at the first. Then **$C=E$**. Indeed $A=C$ suffices by the double lag. Otherwise $A=B$ or $B=C$, forcing $B=C=D=E$ by propagation. In particular this applies to any binary observation.

At 2 or 13 suppose that periods 0 through 3 have no drops at lags 1 and 2, relabelling from an arbitrary block. Apply the preceding argument to each bit with $s=1$ starting at periods 0 and 1. It gives row 2 equal to row 4 and row 3 equal to row 5. Equation (7) forces a drop at period 2 with lag 2.

At 11 suppose periods 0 through 9 have no drops at lags 1, 2 and 4. The same binary argument applied to $`d_5,d_7`$ shows their values in periods $j$ and $j+2$ agree for $2\le j\le9$. Propagation at lag 2 then continues this agreement from $j=8,9$ to $j=10,11$. In particular $d_7$ agrees four periods apart for $6\le j\le9$.

For each $k=0,1,2,3$, consider $d_3$ at periods
```math
k+2,\quad k+4,\quad k+6,\quad k+8,\quad k+10.
```
The first three have equal $d_5$, so their $d_3$ values lie in the same two-element set. The argument with $s=2$ implies equality at $k+6,k+10$. This gives two adjacent identical four-row blocks beginning at period 6. Equation (7) forces a drop there at lag 4, a contradiction. This proves Theorem 2. $\square$

### 4.4. Why the four-period lag matters at 11

For each of the following patterns, set $d_7=4$ and repeat the indicated $d_3$ column. Prescribe as many whole periods as desired and leave additional periods for the comparisons. [Free lifting of rows](ProductRuns.md#23-joining-the-periods) realizes each finite prescription by ordinary starts, with arbitrary compatible choices at the other primes.

| Repeating $d_3$ at 11 | Lags with no drops in the prescribed interior |
|---|---|
| $1,1,3,3,8,8,6,6$ | 2, 4 |
| $1,3,1,3,8,6,8,6$ | 1, 4 |
| $1,3,8,6$ | 1, 2, 3 |

For each listed lag $s$ and every period, the two $d_3$ residues being compared differ. For $`d_4,d_5`$ they either agree in every comparison at this lag or differ in every comparison, as seen from the two pairs in §4.2. All other phases agree. From any phase the first unequal residue is therefore at a fixed offset independent of the period, at most seven steps ahead. The valuation of the difference there is zero. Working backwards by the difference identity through the agreeing phases, every numerator factor is a unit and the valuation at the original phase is the number of divisions by 11 before that first difference. It depends only on the phase and lag. Thus $h(j,s,t)=h(j+s,s,t)$ whenever the prescribed rows cover both comparisons and the next period.

The last example defeats all positive lags below 4 simultaneously for arbitrarily many periods. The other two show that neither 1 nor 2 can be deleted from the stated set $`\{1,2,4\}`$. This is a limitation of these valuation comparisons at 11. We do not claim minimal block widths.

## 5. A sharp finite bound for the first failure

**Theorem 3 (computer-assisted).** In the inclusive interval $0\le z\le10^{38}$ the maximum possible first nonunit index $f$ is **68**. Exactly two starts pass through 67. Both fail at 68. Exactly eight have $G_8=2288$, and none has $G_9=2288$. The maximum first adjacent divisibility index $j$ in (4) is **60**, attained four times.

The following table lists every start in the interval with $G_8=2288$. Indices start at zero at the first 13. All eight starts have a genuine prefix through 64. The third column concerns the rational continuation.

| $z$ | First nonunit $f$ | $G_9$ | First divisibility $j$ |
|---:|---:|---:|---:|
| 736986124252773359536260150589877443 | 68 | 1 | 60 |
| 5493679919465845739193228980775290603 | 66 | 1 | 60 |
| 17194224967565453232536265086616272139 | 66 | 1 | 59 |
| 28259254589399154042991031199236320451 | 66 | 1 | 59 |
| 52447090437004999029310962002950551066 | 66 | 1 | 59 |
| 61574759787239690617856801650501543659 | 66 | 13 | 59 |
| 75012275407244732464755023057498535066 | 66 | 1 | 60 |
| 99175679879643136993493709267588134435 | 68 | 1 | 60 |

The first nonunit need not mark an invalid greedy choice. In rows
2 and 7 the [direct choice replay](../../scripts/audit.cjs) gives
$13\mid q_{65}$, $2\nmid q_{65}$ and $11\nmid q_{65}$.
Since $D_{65}$ is a unit at all three primes, the odd choice with
$`16q_{65}-D_{65}=11`$ is greedy and the numerator 11 survives
reduction. The new denominator fails the 13-unit test at index 66.

The two longest examples have a common obstruction. In the first and last rows, $D_{67}\equiv3\bmod16$, so the prescribed choice $`q_{67}=(D_{67}+13)/8`$ is even. In table order the gcds of these two choices with 286 are 2 and 22. This is the first invalid choice in each run. Lean checks the two gcds. JavaScript independently checks the residues of $D_{67}$.

**Why the table suffices.** Passing through 67 implies $`r_{0,8}=13,\ r_{1,8}=16,\ r_{2,8}=11`$ by (1), using the updates at 64, 65 and 66. Thus it implies $G_8=2288$. If $`G_8<2288`$, a missing odd prime or a missing factor 2 gives $r_{56,1}=1$, $r_{58,1}=1$ or $r_{57,1}=1$. The remaining possibility is that the binary factor is 8. Then $D_{65}$ is a unit at 2 and $`v_2(D_{65}+11)=3`$, so $D_{66}$ has negative valuation, giving $r_{59,1}=1$. Thus every start omitted from the table has $f\le67$ and $j\le59$. On the eight listed starts $f$ and $j$ are checked individually. Monotonicity excludes a maximal $G_9$ for all omitted starts as well. This proves the claims once the enumeration is justified.

Compared with the [previous bound of 85](JointPrimes.md#1-definitions-and-results), this determines the maximum and its multiplicity. In particular the [prime product gap](PrimeGap.md#1-what-is-being-measured) now gives $`R_i<2^{-80}`$ at some $i\le68+127=195$ throughout this interval. All these bounds use the checkpoint coordinate $z$. They do not bound the length of the entire odd greedy expansion after it leaves the prescribed word.

### 5.1. Exhaustive enumeration

Use the two [joint search algorithms](JointPrimes.md#3-two-exhaustive-enumerations) in their **RETURN_EIGHT** mode. The new target is a maximal eighth checkpoint. By Corollary 2 and the endpoint theorem this is equivalent to the following local conditions.

* At 2, all 32 binary pairs must give odd outputs and $D_{64}\equiv\pm1\bmod8$. The forward program tests the sign directly. The audit tests $D_{64}^2+143\equiv0\bmod16$.
* At 11, require units through step 64 and $D_{64}\equiv7\bmod11$.
* At 13, require the 16 half-periods ending with $D_{64}\equiv10\bmod13$. In the [inverse branch coordinates](JointPrimes.md#2-three-necessary-tests) this asks for $x_k$ integral for $0\le k\le16$. The first 16 values must belong to the corresponding pairs of nonzero simple roots modulo 13, giving precisely the continuing unit rows. Equivalently each consecutive pair of half-periods gives the four continuing rows of [§2.1 of the local calculation](ProductRuns.md#21-odd-primes). The last $x_{16}$ need only be integral.

The initial binary sieve uses 24 pairs, hence $P=2^{60}$ for the modulus on $z$. The odd moduli are $H=11^8$ and $Q'=13^{16}$. Set $L=HQ'$ and $Z=10^{38}$. Both programs first enumerate the compatible representatives in $`[0,Z]`$ at these three precisions. At 11 the high block is now modulo $K=11^4$, so the table for each allowed $u\bmod H$ tests the lifts $u+Hj$ through six periods for $`0\le j\lt K`$. The forward program checks the intermediate fifth-period condition first. The audit tests every lift directly.

In detail, each odd pair gives a least simultaneous representative $w\bmod L$. Each compatible $z$ is $w+Lt$, where
```math
0\le t\le (Z-w)/L<2^{40}\lt P.
```
For an allowed binary residue $x\bmod P$ the only possible $t$ is $(x-w)L^{-1}\bmod P$. The [forward program](../../experiments/OddGreedy/jointSieve.c) bins $xL^{-1}$ with width $2^{40}$ and takes the two cyclic bins starting with the one containing $wL^{-1}$. It tests the exact upper bound, then looks up $(\lfloor w/H\rfloor+Q't)\bmod K$. The [audit](../../experiments/OddGreedy/jointAudit.c) constructs both large lists backwards, sorts transformed classes and applies the independent cyclic scan of [the earlier audit](JointPrimes.md#32-backward-audit). It only skips a block of 256 or 16 sorted entries when the last of them is below the current start. The high lookup uses $\lfloor z/H\rfloor\bmod K$ directly. Both programs finish with the full binary and 11-adic checks.

| Stage | Forward | Backward |
|---|---:|---:|
| Binary classes modulo $2^{60}$ | 16,777,216 | 16,777,216 |
| Classes modulo $13^{16}$ | 65,536 | 65,536 |
| Classes modulo $11^8$ | 4,096 | 4,096 |
| Classes modulo $11^{12}$ | 262,144 | 262,144 |
| Joint interval count using $2^{60},13^{16},11^8$ | 2,738,481,004 | 2,738,481,004 |
| Also passing the $11^{12}$ filter | 11,971,260 | 11,971,260 |
| Also passing 32 binary pairs and the final sign | 1,436 | 1,436 |
| Also passing the $11^{16}$ filter | 8 | 8 |

The [earlier arithmetic checks](JointPrimes.md#33-arithmetic-bounds-and-results) apply with the following changes. The largest binary lifting modulus is $4P=2^{62}$. Unsigned wrap preserves the required low bits. The 32-pair test starts with 128 bits and retains at least $128-8\cdot14=16$, enough for the sign. At 13 the largest modulus is $`13^{17}<2^{63}`$, so direct products fit in 128 bits. At 11, $`16\cdot11^{17}<2^{64}`$. The forward inverse and high-block computations use $`2H^2<2^{64}`$ and $`2^{40}K+K^2<2^{64}`$. The exact interval operations have $`Z+2L<2^{128}`$. Loop counters for large interval totals are unsigned 64-bit. Neither program forms $PL$ in 128 bits. Lean checks these size inequalities.

### 5.2. Reproduction and verification boundary

The following commands run from the repository root in PowerShell with the project toolchain and a compiler supporting unsigned 128-bit arithmetic. The searches can take several minutes. The two executables run sequentially.

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/ReturnGcd.lean
if ($LASTEXITCODE -ne 0) { throw "Lean check failed" }
foreach ($name in @('jointSieve','jointAudit')) {
  .\.elan\bin\leanc -O3 -std=c11 -Wall -DRETURN_EIGHT "experiments/OddGreedy/$name.c" -o ".lake/$($name)8.exe"
  if ($LASTEXITCODE -ne 0) { throw "Compile failed" }
  & ".\.lake\$($name)8.exe" | Set-Content -Encoding ascii ".lake/$($name)8.txt"
  if ($LASTEXITCODE -ne 0) { throw "Enumeration failed" }
}
$src = Get-Content -Raw lean/OddGreedy/ReturnGcd.lean
$expected = [regex]::Matches($src,'[0-9]{30,}') | ForEach-Object { $_.Value } | Sort-Object
if ($expected.Count -ne 8) { throw "Check Lean inputs" }
$counts = @("16777216","65536","4096","262144","2738481004","11971260","1436","8")
foreach ($name in @('jointSieve8','jointAudit8')) {
  $rows = Get-Content ".lake/$name.txt"
  $found = $rows | Where-Object { $_ -match '^[0-9]{30,}$' } | Sort-Object
  $stats = $rows | Where-Object { $_ -notmatch '^[0-9]{30,}$' }
  if ($found.Count -ne 8 -or (Compare-Object $expected $found)) { throw "Mismatched candidates" }
  if (($counts -join ',') -ne ($stats -join ',')) { throw "Mismatched counts" }
  Write-Output "$name matched all counts and eight Lean inputs"
}
~~~

The [Lean file](../../lean/OddGreedy/ReturnGcd.lean) checks the eight inputs using **eight_replay** by kernel reduction. The first replay retains 2288 times the remaining divisors and tests the original choices through the first nonunit. The second carries a fraction $u/v$ locally at each prime, with $p\nmid v$, and divides the whole product $u(u+bv)$ by the $p$-part of the current letter. A nonexact division forces negative valuation forever. It evaluates the ninth quadratic as $(u+224v)^2+143v^2$ modulo the target prime power. The same method checks (1) from index 56 for the first divisibility. Indices below 56 are excluded by passage through 64. The exhaustive coverage relies on the two C programs and the written reductions. It is not formalized in Lean.

## 6. Checks and limitations

From the repository root in PowerShell run

~~~powershell
$env:ELAN_HOME="$PWD\.elan"
.\.elan\bin\lean lean/OddGreedy/ReturnGcd.lean
Get-Content -Raw experiments/OddGreedy/returnGcd.cjs | node -
~~~

[Lean](../../lean/OddGreedy/ReturnGcd.lean) proves the integer gcd calculation on genuine segments, the finite binary return check, the elementary truncation formula, the local congruences for $Q$, propagation and both width results for abstract heights with visible labels and expansion. The valuation analysis, lifting argument, link from the recurrence to these hypotheses, post-failure identity and infinite statements are written proofs.

The [JavaScript checks](../../experiments/OddGreedy/returnGcd.cjs) use exact integer arithmetic. They give the following results.

* Directly reducing full rationals through step 12 gives 2,284 adjacent gcd checks at $s=1$ over $z=0,\ldots,511$ and the 59 previous finalists. The product of the first three is checked against $G_1$ using the full numerator of the quadratic.
* Enumerating extensions from each passing local class at depths 0 and 1 gives respectively 16, 8 and 4 lifts at 2, 11 and 13 each time. The local class counts through depth 2 are $(2,32,512)$, $(1,8,64)$ and $(1,4,16)$. We also compare the quadratic at all 19 available endpoints of the shorter modular traces with the shifted adjacent losses.
* For $z=0,\ldots,8191$ and those same finalists, separate modular traces through step 160 give 10,495,272 prime-by-prime checks of (1) at lags 1, 2 and 4. The code forms the valuations from differences, tests (6), checks monotonicity and the lag shift, and tests (4). There are 230 starts with a brief binary return. The largest first divisibility index in this sample is 42.
* A further check on the eight starts of §5 recomputes $`f,G_8,G_9,j`$ independently of the Lean replay. It uses the valuations of the differences for $j$ instead of the endpoint expression in (1).
* The [8,206-step example](../../lean/OddGreedy/productStart.txt) starts three steps before this note's checkpoint. Replaying from the original start with a shrinking joint modulus leaves the following whole periods with all comparisons available. A hit means a period with at least one drop at an allowed lag. The maximum gap counts consecutive periods without a hit, including either end of the sample.

| Prime | Periods tested | Hits | Maximum gap |
|---|---:|---:|---:|
| 2 | 1,021 | 1,021 | 0 |
| 11 | 1,017 | 735 | 1 |
| 13 | 1,021 | 985 | 1 |

* A separate backwards construction lifts each example of §4.4 for 32 periods at 11. The first 20 periods have zero drops at the indicated lags. In table order the omitted lags 1, 2 and 4 give 80, 80 and 160 individual starting indices with drops. These numerical tests prescribe just the 11-adic component. The simultaneous construction follows from the lifting theorem.

The modular traces retain spare digits and reject an unresolved zero residue. A negative valuation is represented by a flag, since subsequent valuations decrease strictly and contribute zero to the reduced numerator exponents. The long replay checks each exact division and each unit condition and retains 160 digits at every prime. None of the sampling results is used to infer an infinite statement.

**Assessment.** The deductions here concern the specific word $W$. Priority has not been established. For background see [Erdős problem 282](https://www.erdosproblems.com/282) and Jukka Pihko's [Remarks on the “Greedy Odd” Egyptian Fraction Algorithm](https://www.fq.math.ca/Scanned/39-3/pihko.pdf), which studies prescribed initial numerator sequences. Our inputs are the explicit [local branch calculations](ProductRuns.md) and [binary failure analysis](PrimeGap.md#4-all-possible-local-failures). The sharp interval bound uses the new enumerations in §5.

The first test proves that even **one** adjacent divisibility suffices. The second proves that on a survivor the integer in (5) must keep all three primes in every block. Monotonicity by itself allows a constant maximal triple. Any prescribed finite number of successful comparisons is also possible for a suitably chosen start. A remaining target is a bound depending on the ordinary size of $z$ that forces a first deficit in (1). Even a very rapidly growing finite bound for each $z$ would suffice. The results above give no such general bound.
