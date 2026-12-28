# New primes at long reflected returns

[Odd greedy index](README.md) · [One-period factors](Polynomial.md) · [Prime delay](PrimeDelay.md) · [Finite checks](../../experiments/OddGreedy/longReturns.cjs)

## Statement

Use the [checkpoint recurrence](JointPrimes.md#1-definitions-and-results) for
$W$ with letters $(13,16,11,8,13,8,11,16)$ repeated, $D_0=205+286z$,
$z\ge0$ integral, $`q_j=(D_j+a_{j+1})/a_j`$ and $`D_{j+1}=D_jq_j`$.
Suppose all denominators are units at $`S=\{2,11,13\}`$. They are
then ordinary integers. Fix a step $i\ge0$, write $b=a_{i+1}$ and put
```math
N_{i,s}=D_{i+8s}+D_i+b,\qquad
V_{i,s}=\prod_{\substack{p\mid N_{i,s}\\p\notin S,\ p\nmid N_{i,1}}}
 p^{v_p(N_{i,s})}.
```

**Theorem.** For every fixed $i$, as $s$ tends to infinity through primes,
```math
\frac{\log V_{i,s}}{\log N_{i,s}}\longrightarrow1.
```
For prime $`s>2D_i+b`$, each prime $p$ in this product has
```math
3p+2\ge i+8s
```
and the orbit modulo $p$ first enters a nonzero cycle exactly at step
$i+1$. The cycle has length $8s$ when states include the phase. Hence
the products for **all** distinct eligible pairs $(i,s)$ are pairwise
coprime. They are also coprime to every $q_j$ and every one-period
factor $N_{j,1}$.

This uses one fixed start, varying the lag. The [one-period estimate](Polynomial.md#4-size-of-the-product-outside-the-exceptional-set)
instead varies the step with the lag fixed. The theorem concerns
logarithmic size with multiplicities. It does not claim that any
individual factor has many distinct prime divisors.

## Entry time and cycle length

Let $F$ be the composition of the eight consecutive maps starting at
$i$, each map at step $j$ given by $`x\mapsto x(x+a_{j+1})/a_j`$.
Reflection sends $D_i$ to $r=-D_i-b$ with the same next image, so
```math
N_{i,s}=F^s(r)-r.
```
Work modulo $p\notin S$. For prime $s$ a prime divisor of $V_{i,s}$
makes $r$ periodic with least period $s$ under $F$, since $F(r)\ne r$.
Thus $p\ge s$, and $r$ lies on a nonzero cycle of length $8s$ in
phase-labelled states. A return to its starting phase requires a multiple
of eight steps, and zero is absorbing for the numerical coordinate.

For any prime lag, assume $p\nmid 2D_i+b$. This holds automatically
for $`s>2D_i+b`$ since $p\ge s$. The two inputs $D_i,r$ are then
distinct modulo $p$.
Only one predecessor of their common successor can be periodic, and
$r$ is that predecessor. Thus the actual trajectory first enters the
cycle at step $i+1$. This proves uniqueness of both parameters.
A factor of $q_j$ would send the trajectory to zero. A factor of
$N_{j,1}$ would put it on a cycle of length eight by step $j+1$,
by the same reflection, even when the two inputs coincide.

The states from step zero through $i+8s$ inclusive are distinct and
nonzero. Apply the [two-step image bound](PrimeDelay.md#3-an-elementary-linear-bound)
for $W$, including its three-step check for exceptional primes.
That counting argument only needs distinct nonzero phase-labelled states
through the indicated index, since every state with at least $k$ preceding
steps lies in the corresponding $k$-step image. It gives the displayed
bound. These modular conclusions use only the indicated finite orbit
and the prescribed continuation modulo $p$.

## The size at a fixed step

Let $B$ consist of $S$ and the prime divisors of $N_{i,1}$. This is a
fixed finite set. For every $k\ge1$ clear denominators of
$F^k(X)-r$ by a positive integer $c_k$, obtaining an integer polynomial
$f_k$ of degree $n=256^k$. It has no multiple zeros. Indeed, by the chain
rule a multiple zero would pass through a critical input of some
constituent quadratic. In the normalized variable $y=-X/a_j$ at step
$j$, the map is $y\mapsto y-cy^2$ for $`c=a_j/a_{j+1}\in(1/2,2)`$.
Its critical input maps to $1/(4c)\in(0,1/2)$, and all later normalized
images remain there. The target $`-r/a_i=(D_i+b)/a_i`$ exceeds one.

For $`s>k`$ we have $`f_k(D_{i+8(s-k)})=c_kN_{i,s}`$.
Denote by $[u]_B$ the part of a positive integer supported on $B$.
By [Bugeaud, Evertse and Győry, Theorem 2.1(i)](https://arxiv.org/pdf/1708.08290#page=3)
with $\epsilon=1/n$,
```math
[N_{i,s}]_B\le [c_k N_{i,s}]_B\ll_{i,z,k} N_{i,s}^{2/256^k}.
```
First let $s$ increase for fixed $k$, then let $k$ increase. Since
$N_{i,s}$ tends to infinity and $`V_{i,s}=N_{i,s}/[N_{i,s}]_B`$,
this gives the limit, even along all integral lags. Primality is used
to identify the cycle length. The estimate is ineffective. For just
eventual existence of at least one prime in the product,
[Theorem 2.2 of the same paper](https://arxiv.org/pdf/1708.08290#page=3)
at $k=1$ gives an effective power saving depending on the start and $i$.
We do not evaluate that threshold.

## Every fixed lag on long finite runs

Fix **any** integer $s\ge2$, including composite lags. Allow a different
checkpoint start for each $i$, requiring only passage through $i+8s$.
Let $T_{i,s}$ be the part of $N_{i,s}$ supported on primes outside $S$
for which the phase-labelled orbit first enters a nonzero cycle at
$i+1$ and has cycle length $8s$. Uniformly over these segments as
$i\to\infty$,
```math
\log T_{i,s}=(d_s+o(1))\log D_i,\qquad
d_s=\sum_{e\mid s}\mu(s/e)\,256^e,
```
where $\mu$ is the Möbius function. For instance $d_2=65280$ and
$d_4=256^4-256^2$. Thus each fixed lag eventually supplies a prime,
with disjoint supports across distinct pairs on one trajectory.
The threshold may depend on the lag.

### Multiplicities over the complex numbers

Zero is a double root of $F^s(X)-X$. In normalized coordinates every
map is tangent to the identity with negative quadratic coefficient,
and these coefficients add under composition.

Every nonzero root $\alpha$ is simple. Indeed all finite critical
values of all positive iterates of $F$ lie on finitely many tails
converging to zero. By the chain rule each comes from one of eight
quadratic critical inputs. From the first image onwards the normalized
coordinate lies in $(0,1/2)$ and decreases to zero since each decrement
is at least half its square. None of these images is periodic. Thus
a fixed disk about $\alpha$ avoids all these critical values.

Suppose $G=F^s$ has derivative one at $\alpha$. In coordinates centered
there write $G(z)=z+c z^m+O(z^{m+1})$ with $m\ge2$, $c\ne0$.
For every $n\ge1$ the inverse branch of $G^n$ fixing $\alpha$ extends
over the disk. A polynomial is proper, so over a disk without critical
values it gives an unbranched covering, trivial since the disk is
simply connected. All these inverses are bounded by an escape radius
enclosing the disk, beyond which $`|G(z)|>|z|`$ in the original coordinate.
But their centered coefficients of degree $m$ are $-nc$ by composition,
contradicting Cauchy's coefficient estimate on a fixed smaller disk.

### Isolating exact periods

For each divisor $e$ of $s$ take the primitive integral polynomial
$P_e$ with positive leading coefficient and simple roots precisely the
nonzero points of least period $e$ under $F$. Each such root set is
stable under Galois conjugation. Thus
```math
F^s(X)-X=C_s X^2\prod_{e\mid s}P_e(X)
```
with a nonzero rational constant $C_s$. We have $\deg P_1=254$.
Möbius inversion gives $`\deg P_s=d_s`$ for $`s>1`$, positive since
the sum of $256^e$ over proper divisors is below $256^s$.

Exclude a fixed finite set $E_s$ of primes, taking the union over
phases. Include $S$, numerator and denominator primes of $C_e$
for $e\mid s$, and primes dividing pairwise resultants among
$X,2X+b$ and the $P_e$ for $e\mid s$. The resultants do not vanish
since the critical input $-b/2$ is not periodic. Outside $E_s$ a prime
of $P_s(r)$ gives exact period $s$ for $r$ because it divides no
factor of $F^e(r)-r$ for any proper divisor $e$. It also separates
$D_i$ from $r$. The entry argument above therefore applies with
the full multiplicity in $N_{i,s}$. Conversely any prime counted in
$T_{i,s}$ outside $E_s$ divides $P_s(r)$, since any other factor
would put the common successor on a shorter cycle or at zero.
For sufficiently large $i$ no prime of $E_s$ contributes to $T_{i,s}$
since the orbit needs $i+1+8s$ distinct states among at most $8p$.

### Size outside the fixed set

Pull $`P_s(-D_i-b)`$ back through $m\ge1$ preceding individual maps
to an argument $Y=D_{i-m}$. Clearing denominators gives an integer
polynomial of degree $n=d_s2^m$ with simple roots. Indeed the outer
polynomial has simple roots. A critical input during the pullback
would have a strictly decreasing positive normalized tail, yet the
step after reaching $-\beta-b$ for a root $\beta$ of $P_s$ has the
same image as that periodic root, a contradiction.

Apply Theorem 2.1(i) above with $\epsilon=1/n$ to this polynomial.
For fixed $m,s$ only eight phases occur, so
```math
\log [|P_s(-D_i-b)|]_{E_s}\le 2\log Y+O_{m,s}(1)
\le 2^{1-m}\log D_i+O_{m,s}(1).
```
The last step follows by iterating $`D_{j+1}\ge D_j^2/16`$.
Since $D_i$ grows uniformly from $D_0\ge205$, first sending $i$
and then $m$ to infinity gives the claim using
$`\log|P_s(-D_i-b)|=d_s\log D_i+O_s(1)`$. This gives no numerical cutoff.

## A finite gap for powers of two

The following bound requires no external theorem or infinite orbit.
Suppose the denominators through $8t$ are odd integers. At $i=0$ put
$`X_u=D_{8u}`$, $`N_u=X_u+X_0+16`$, $`m_u=v_2(N_u)`$. For integers
$1\le s\lt t$ put $g=\gcd(s,t)$. Then
```math
\boxed{\min(m_s,m_t)\le m_g+10(t-g)\le\log_2 N_g+10(t-g).}
```
In particular distinct prime lags use only $m_1$. For multiples we
also have the exact rule
```math
s\mid t,\quad m_s>10(t-s)\quad\Longrightarrow\quad m_t=m_s-10(t-s).
```
If both $`m_s\ge\epsilon\log_2 N_s`$ and $`m_t\ge\epsilon\log_2 N_t`$
for two distinct prime lags $s\lt t$ and $`\epsilon>0`$, then
$`t\ge(\epsilon/20)\log_2 N_s`$ once $s$ is sufficiently large
in terms of the start and $\epsilon$. Indeed
$\log N_s$ is of order $256^s$ for a fixed start by
$`D_j^2/16\le D_{j+1}\le D_j^2`$ and $`D_0>16`$. This applies to
finite segments.

**Proof.** For any $h,u\ge1$ with $h+u\le t$,
```math
v_2(N_{h+u}-N_u)=v_2(X_{h+u}-X_u)\ge m_h-10u.
```
At the first step the difference of the two updates is
$`(X_h-X_0)N_h/13`$. Subsequent steps multiply the difference by
an integer divided by the current letter, and all letters together
over $u$ periods cost $14u$ binary digits. We recover one bit
from $`X_h-X_0`$ and at least one at each of the $4u-1$ later steps
whose next letter is even, since the numerator multiplier is the
sum of two odd denominators and that even letter.

Set $`F_j=m_j+10j`$. Taking $h=a,u=b-a$ for $a\lt b$ gives
$`F_{b-a}\ge\min(F_a,F_b)-10a`$ by the valuation inequality for sums.
Replace the larger index by the difference until both equal $g$.
Each subtraction reduces the index sum by $a$ and the minimum of
the two $F$ values by at most $10a$. Thus
```math
\min(m_s,m_t)+10s\le\min(F_s,F_t)\le F_g+10(s+t-2g),
```
which proves the bound.

For the exact rule suppose $m_h\ge10u$. Then $`X_h-X_0`$ has valuation
one since the inputs are odd and their sum is divisible by four.
The difference valuations after the eight successive steps in period
$j$, starting at $j=0$, equal $m_h-10j$ plus the offsets
```math
(1,-3,-2,-5,-4,-7,-6,-10).
```
Indeed the first step uses the factor $N_h$. At all later steps
the multiplier numerator is odd for an odd next letter and has
valuation one for an even next letter, since the inputs agree
modulo four and that letter is 8 or 16. Inductively the displayed
offsets give valuation at least three before each such even-letter
step, justifying the agreement. Thus $`v_2(N_{h+u}-N_u)=m_h-10u`$.
Equality $m_h=10u$ is impossible since the endpoints are odd.

For $t=ks$ take $h=s,u=(k-1)s$. Induction starting at $k=1$
gives $`m_{(k-1)s}=m_s-10(k-2)s`$ for $k\ge2$ under the stated
hypothesis. This exceeds the valuation of the difference, proving
the rule by the strict minimum property.
$\square$

## When two large valuations determine each other

Keep the odd-integer hypothesis through step $8t$ and set $g=\gcd(s,t)$
for $1\le s\lt t$. We have the equivalence
```math
\begin{aligned}
&m_s>10(t-g)\quad\text{and}\quad m_t>10(s-g)\\
&\hspace{22mm}\Longleftrightarrow\\
&m_g>10(s+t-2g).
\end{aligned}
```
Whenever they hold, $m_g$ determines **both** values by
```math
\boxed{m_s+10s=m_t+10t=m_g+10g.}
```
Thus for coprime lags the two large valuations must lie on the
same line determined by the first return. This improves the preceding
gcd inequality in the large-valuation range.

**Proof.** The second condition gives the displayed equalities by
the exact rule for multiples, and hence the first condition.
Conversely induct on the sum of the two lags, allowing equal lags
as the trivial base case. The difference estimate above gives
```math
m_{t-s}\ge\min(m_t,m_s-10(t-s))>10(s-g).
```
Also $`m_s>10((t-s)-g)`$. The lags $s,t-s$ have the same gcd and
satisfy the induction hypotheses, in either order. Hence
$`m_g=m_s+10(s-g)>10(s+t-2g)`$, as required. $\square$

### Predicting returns after a record

Still assume only an odd-integer segment through step $8t$.
The following implication reaches two units lower in each valuation
than the strict thresholds above. Recall $`F_j=m_j+10j`$.
```math
m_s\ge10(t-g)-1,\quad m_t\ge10(s-g)-1
\quad\Longrightarrow\quad F_s=F_t=F_g.
```

First, $m_h=10u-1$ is impossible if $h+u\le t$ and $h,u\ge1$.
Indeed the offset calculation above still works. Before each step
after the first with an even next letter, the input difference
has valuation at least two, enough for agreement modulo four.
The predicted final valuation would be $-1$, impossible for integers.

Induct on $s+t$. If $g=s$, this exclusion and the earlier parity
argument with $h=s,u=t-s$ force $`m_s>10(t-s)`$, so the exact rule
for multiples applies. Otherwise,
```math
m_{t-s}\ge\min(m_t,m_s-10(t-s))\ge10(s-g)-1.
```
Since $m_s\ge10((t-s)-g)-1$, the smaller pair $s,t-s$ satisfies
the two hypotheses in the appropriate order. Its indices are distinct
because $s\nmid t$. Thus $`F_s=F_g`$, giving
$`m_g\ge10(s+t-2g)-1>10(t-g)`$ since $`s>g`$. The exact rule applied
to $g,t$ finishes the induction.

In particular if $`F_t>F_s`$, then $m_s\le10(t-g)-2$, since otherwise
$`F_t>F_s\ge10(s+t-g)-1`$ would force equality. Thus a new record
must wait until
```math
t\ge g+\left\lceil\frac{m_s+2}{10}\right\rceil.
```

For a fixed start, suppose $F_s$ is a strict record among positive
lags through $s$. Whenever $`t>s`$ and $m_s\ge10(t-g)-1$ we can predict
the exact value from the first $s$ returns as follows.
```math
m_t=
\begin{cases}
m_s-10(t-s), & s\mid t,\\
m_{t\bmod s}, & s\nmid t.
\end{cases}
```
The divisible case follows from the base case above. Otherwise
$`F_g\lt F_s`$, so $m_t\le10(s-g)-2$. The difference estimate gives
```math
v_2(N_t-N_{t-s})\ge m_s-10(t-s)\ge10(s-g)-1>m_t.
```
Consequently $`m_{t-s}=m_t`$. Repeat while the larger lag exceeds
$s$, since subtracting $s$ preserves the gcd and weakens the
required lower bound on $m_s$.

### The exact next record index

Suppose the denominators are odd integers through $8T$ and
$`F_s=m_s+10s`$ is a strict record among the positive lags through
$s\le T$. Using only those first $s$ values, start with
$b=\lfloor F_s/10\rfloor+1$. Take $b$ and the following candidates,
and let $j$ be their minimum.

```math
r+\frac{F_s-F_r}{10},\qquad
1\le r\lt s,\qquad F_r\equiv F_s\pmod{10s}.
```

**If $j\le T$, the next strict record is exactly at $j$.** Otherwise
there is no later record through $T$. Even the intervening valuations
are determined. For $s\lt t\lt j$ with $t\le T$, put $R=F_s-10t$ and
$r=t\bmod s$. Then $m_t=R$ if $r=0$, and $`m_t=\min(m_r,R)`$ otherwise.

**Proof.** At any $s\lt t\le T$ with $t\ge b$ we have $`F_t>F_s`$.
For $t\lt b$, $R\ge0$, and equality is impossible by the parity
argument with $h=s,u=t-s$. If $r=0$, the exact rule for multiples
gives $m_t=R$. For $`r>0`$, telescope $`N_t-N_r`$ in strides of $s$.
The last difference has valuation $R$ by exact propagation, and
each earlier one has strictly larger valuation. Thus
$`v_2(N_t-N_r)=R`$. When $m_r\ne R$ we get the stated minimum and
$`F_t\le F_s`$. When $m_r=R$, adding two odd parts gives $`m_t>R`$,
so $`F_t>F_s`$. This tie is equivalent to $`10(t-r)=F_s-F_r`$.
The congruence and strict record assumption give exactly the
listed candidates, each strictly between $s$ and $b$. The first
exceedance is the next record. $\square$

### Sharpness on genuine finite runs

For every $s\lt t$ with $s\nmid t$, there are arbitrarily long genuine
finite runs with
```math
m_s=10(t-g)-2,\qquad m_t>10(s-g),
```
and also runs with
```math
m_s>10(t-g),\qquad m_t=10(s-g)-2.
```
In either case the displayed equalities for the three shifted values
fail. These are the nearest attainable misses once the prefix extends
through step $8(s+t-g)$. The construction uses the period threshold
from [Fine and Wilf](https://doi.org/10.1090/S0002-9939-1965-0174934-9).
We give the binary argument directly.

Write one bit for each even-index denominator, recording its residue
modulo four. Flip only the initial bit. This gives the sign word $y$
of the trajectory starting from $-X_0-16$, since reflection preserves
the first output. Its shift by $4j$ starts at $X_j$, so their initial
difference has valuation $m_j$. By the [binary pair law](ProductRuns.md#22-the-prime-2),
each matching bit costs the corresponding weight in the repeating list
$(3,2,2,3)$, while a first mismatching bit means valuation one there.
Thus $m_j$ is one plus the total weight before that mismatch. Agreement
for $4k$ bits gives $m_j\ge10k+1$. A mismatch among these bits gives
at most $10k-2$, with equality at the last bit.

Put $`p=4s,\ q=4t,\ d=4g`$ and $n=p+q-d-1$. We construct a word
on positions $0,\ldots,n-1$ having periods $p,q$ but with different
bits at $n-p$ and $n-q$. Connect positions at distances $p$ or $q$.
It suffices to separate the two positions into different connected
components, since one can assign a constant bit on each component.

Both positions have residue $d-1$ modulo $d$. On that residue class
write the indices as $d-1+dk$, with $0\le k\le A+B-3$,
$A=s/g$ and $B=t/g$. The edges are differences $A,B$.
This graph is the cycle with step $A$ modulo $A+B$, with its last
two numbered vertices removed. Indeed $\gcd(A,B)=1$, and steps
$\pm A$ modulo $A+B$ give precisely the indicated differences.
The two removed vertices are nonadjacent since $A,B\ge2$.
The neighbors of the removed vertex $A+B-2$ are $A-2,B-2$,
now in different components. These represent $n-q,n-p$.

Set the next bit $y_n$ to either of these two bits. One period
extends by one position while the other fails there. Thus one
comparison matches its entire required prefix, and the other
misses at its last bit. This proves both claims by the weight rule.
Any additional bits may be prescribed. Undoing the initial flip and
using [free lifting at all three primes](ProductRuns.md#23-joining-the-periods)
realizes each finite choice by a genuine run, with a potentially
different start for each length.

## Verification and limits

Run `node experiments/OddGreedy/longReturns.cjs` from the repository
root. The script checks cycle entries by explicit orbit tracing and
the binary comparison on a constructed near reflection at 2.
Over primes below 300 outside $S$ the script traces 8,249 trajectories,
testing lags from 2 through $p-1$ and discarding returns at proper
divisors. It finds 4,272 prime-lag hits and 2,054 composite-lag hits,
of which 3,399 and 1,618 respectively have distinct reflected inputs.
The binary test uses an initial denominator satisfying
$m_1=96$ locally and checks the next six exact valuations.
For every $1\le s\lt t\le12$ the script lifts a prescribed sign word
backwards and replays the denominator recurrence at 2. It checks
66 synchronized pairs and 86 sharp misses, two per non-divisor pair.
The test constructs the latter by searching the connected components
of the full position graph.
It also exhausts the first 20 reflected bits followed by a one
and 20 zeros. Comparing these words with their shifts tests the
stronger implication and the record rule for all ten lag pairs
through five. It checks 4,037,461 next-record predictions starting
at records before lag five, including 66,648 new records earlier
than $b$ within the test horizon and 46,333 predictions beyond
that horizon. For the latter it verifies absence through lag five.
This additional test uses the sign formula directly.
These are finite tests. [Lean](../../lean/OddGreedy/LongReturns.lean)
checks the subtractive induction giving the strict gcd threshold and
the two exact values under the comparison and multiples hypotheses. Run
`lean lean/OddGreedy/LongReturns.lean` from the repository root.
The valuation inputs, strengthened implication, record predictions,
sharpness construction and prime estimates are written proofs.
No priority claim is made. Large new prime factors are
compatible with rapid denominator growth, so this does not force a
failure of the three local conditions.
