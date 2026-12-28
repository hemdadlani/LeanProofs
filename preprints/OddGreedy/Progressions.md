# A uniform bound for every progression

[Joint sieve](JointPrimes.md) · [Local class counts](Fourier11.md) · [Lean arithmetic](../../lean/OddGreedy/Progressions.lean)

**Theorem.** In any progression $z=z_0+ht$ of $X\ge2$ nonnegative integers with positive step $h$, at most
```math
17 X^{0.26959}
```
starts can pass forever, in [checkpoint notation](JointPrimes.md#1-definitions-and-results). There is no coprimality requirement. Put
```math
a=v_{13}(h),\quad b=v_2(h),\quad n=\lceil\log_{13}X\rceil,\quad
Q=13^n,\quad \delta=1/1152,
```
```math
u=\lceil(5/4)\delta\log_2 Q\rceil,\quad
r=\max(0,\lceil(b+u-2)/10\rceil),\quad
T=\max(4(a+n)+1,8r+2).
```
The same bound holds for passage through index $T$, hence also for starts keeping $R_i\ge2^{-80}$ through $T+127$ by [separation](PrimeGap.md). For steps coprime to 26 we have $T=4n+1$, since $u\le n$ and $8r+2\le4n+1$. This improves the earlier $300X^{0.26960}$ bound for ratio avoidance through $4n+138$ with step coprime to 286.

## Conditioning on the step

At 13, [the inverse tree](Fourier13.md#2-inverse-branches-over-the-13-adic-integers) requires $17+22z$ to lie among its depth $a+n$ residues. Its first $a$ digits are fixed. If inadmissible the proof is complete. Otherwise these digits determine a unique prefix. Subtract $17+22z_0$, divide by $13^a$, and multiply by the inverse of $22h/13^a$ modulo $Q$. This gives $2^n$ allowed index residues modulo $Q$. Their uniform law $\mu$ satisfies at nonzero integer frequencies
```math
|\widehat\mu(j)|\le (7/6)Q^{-\delta}13^{\delta w(j)},\qquad
w(j)=\min(n,v_{13}(j)).
```
Indeed the [conditional decay proof](FixedStarts.md#2-fourier-decay-survives-conditioning) applies with a prefix of length $a$ and $n$ fresh bits. The original lengths $2r,2n$ specify the prefix and available bits. The contraction cancels exactly $13^a$ in the expansion, and the normalized derivative of the prefix followed by $m$ fresh bits divides by $13^{a+m}$. Two such compositions differing in the fresh bits still have the same common inner suffix length as those bits alone. Separation holds in both phases and the digit moment is phase independent. Thus the same proof uses $n-w(j)$ significant bits, including the trivial estimate for zero significant bits. Translation and unit scaling preserve the bound.

At 2, passage through $8r+2$ forces the binary checkpoint condition through period $r$, since each pair starting a period requires input $\pm7$ modulo 16 and hence $\pm1$ modulo eight. Project to $b+u$ bits of $z$. The first $b$ bits are fixed, leaving, if admissible, exactly
```math
B=2^{f(b+u)-f(b)},\qquad
f(e)=\#\{1\le i\le e:i\bmod10\in\{1,4,6,8\}\}
```
index residues modulo $P=2^u$, by [binary branching](Fourier11.md#counting-classes-at-unequal-local-depths) and the odd step after division by $2^b$. Since $-1\le 5f(e)-2e\le4$ by checking one cycle, $B\le2P^{2/5}$.

## A shorter Fourier estimate

Combine the two uniform laws independently modulo $N=PQ$ by the Chinese remainder theorem. Write $\sigma$ for the result and $\nu$ for the contribution supported on multiples of $Q$ from the binary coordinate alone. At nonzero frequencies the transform of $\sigma$ is bounded by the preceding 13-adic estimate times $|\widehat\nu(j)|$, since the CRT multiplier at 13 is a unit.

Take $I=[0,Q)$ and $J=[0,2Q-1)$ in integer residues. Each point of $I$ equals $y-x$ modulo $N$ for at least $Q$ pairs in $J\times I$. With $S_K$ the unnormalized character sum over $K$, orthogonality and Cauchy–Schwarz give
```math
\sigma(I)\le 2/P+\frac{7Q^{-\delta}}{6Q}
\left(\frac1N\sum_{0\lt j\lt N}13^{2\delta w(j)}|S_I(j)|^2\right)^{1/2}
\left(\frac1N\sum_{0\le j\lt N}|\widehat\nu(j)S_J(j)|^2\right)^{1/2}.
```
The first normalized sum is at most $13Q/11$. For $d=13^i$ with $0\le i\le n$, the unweighted contribution of nonzero multiples of $d$ is $(v-v^2/(N/d))/d$ where $v=Q\bmod(N/d)$, by orthogonality after removing full periods. This is at most $Q/d$. Sum over $i$ with weights $13^{2\delta i}$ using $`13^{2\delta}<2`$.

The second sum is the squared norm of $`\nu*\mathbf1_J`$. The convolution has mass $2Q-1$ and maximum at most $2/B$, since each translate of $J$ meets at most two multiples of $Q$. Hence the sum is at most $4Q/B$. Using $`(7/6)\sqrt{52/11}<8/3`$, multiply the probability bound by the number $2^n B$ of equal atoms. All surviving indices lie in $I$, so their count is at most
```math
2^n\left(2B/P+(8/3)Q^{-\delta}\sqrt B\right).
```
Now $`Q^{5\delta/4}\le P<2Q^{5\delta/4}`$. Thus $B/P\le2Q^{-3\delta/4}$ and $Q^{-\delta}\sqrt B\le2^{7/10}Q^{-3\delta/4}$. With $`2^{7/10}<5/3`$, $`Q<13X`$ and $`\log_{13}2<237/877`$, the result is less than
```math
17 X^{\log_{13}2-1/1536}<17 X^{0.26959}.
```

## An obstruction to short averages

The same conditional tree gives a restriction even on sets too small for the numerical bound to help.
Suppose $`z_1,\ldots,z_k`$ are nonnegative checkpoint starts, repetitions allowed, with integer average $y$, where $2\le k\le12$. Unless all equal $y$, put
```math
a=\min_{i:z_i\ne y} v_{13}(z_i-y).
```
**At least one of the starts or their average fails by index $4(a+1)+1$.** In particular the infinite survivors could contain no nonconstant three-term arithmetic progression.

Indeed, suppose all pass through this index. The [inverse tree at 13](Fourier13.md#2-inverse-branches-over-the-13-adic-integers) fixes a common prefix of length $a$ since all inputs agree modulo $13^a$ and $17+22z$ has unit slope. There are only two possible next digits. Subtracting $y$ and dividing by $13^a$ therefore gives residues either zero or a single nonzero $d$ modulo 13. At least one is nonzero by the choice of $a$. If $m$ of the residues are nonzero, summing gives
```math
0=\sum_i(z_i-y)/13^a\equiv md\pmod {13}.
```
This is impossible for $1\le m\le k\le12$. The argument ceases to contradict the congruence when $m=13$. It gives no example of thirteen surviving starts.

## Differences across unrelated prefixes

**Leading digit law.** Let $d=z-z'\ne0$ and $a=v_{13}(d)$. If both starts pass through index $4(a+1)+1$, then
```math
\frac{d}{13^a}\equiv \pm 3\cdot7^{\lfloor a/2\rfloor}\pmod{13}.
```
In particular the two possible leading digits depend only on the valuation, even when comparing pairs from different parts of the tree.

**Proof.** Use the [forward polynomials and root table](Fourier13.md#2-inverse-branches-over-the-13-adic-integers) and write $`\Delta_k=x_k(z)-x_k(z')`$, so $\Delta_0=22d$. Whenever $13\mid\Delta_k$ with $k\lt a$, the polynomial difference quotient gives
```math
13\Delta_{k+1}=\Delta_k U_k,\qquad
U_k\equiv H'_{k\bmod 2}(x_k(z))\equiv
\begin{cases}
\pm9 & k\text{ even},\\
\pm6 & k\text{ odd}
\end{cases}\pmod{13}.
```
Indeed the two roots in each phase have opposite derivatives modulo 13. Each $U_k$ is a unit, so induction gives $`v_{13}(\Delta_k)=a-k`$ through $k=a$. At that point the roots differ, giving $\Delta_a\equiv\pm1$ in even phase and $\pm4$ in odd phase. Dividing by the accumulated units proves the law since $22^{-1}\equiv3$, $(9\cdot6)^{-1}\equiv7$ and $4/9\equiv-1$ modulo 13. This includes $a=0$ with an empty product.

**Consequences.** Let $S$ be the set of starts passing forever and $`D=(S-S)\setminus\{0\}`$. Then the six sets $D,2D,3D,4D,5D,6D$ are pairwise disjoint. Indeed $id=je$ for $d,e\in D$ and $1\le i,j\le6$ forces equal valuations and then $i\equiv\pm j\pmod{13}$, hence $i=j$.

The law also controls three differences at once. The map
```math
S^3\longrightarrow\mathbb Z,\qquad (x,y,z)\longmapsto x+2y+4z
```
is injective. For two distinct triples take $a$ minimal among the valuations of their nonzero coordinate differences. Divide the difference of their images by $13^a$ and reduce modulo 13. The law gives a common nonzero factor times a signed sum of a nonempty subset of $1,2,4$. The largest included weight exceeds the sum of the smaller ones, so the absolute value of this signed sum is between 1 and 7. Thus the image difference has valuation exactly $a$. The same proof works for finite passage through $4(a+1)+1$, since differences of higher valuation contribute zero without using the law.

## Verification and limits

[The direct recurrence check](../../experiments/OddGreedy/fourier13.cjs) tests the predicted digit at every split through depth 12. Run `node experiments/OddGreedy/fourier13.cjs` from the repository root. This tests the local tree at 13 alone.

The [Lean file](../../lean/OddGreedy/Progressions.lean) checks the binary discrepancy, constants, coprime horizon bound and modular obstruction for short averages. Run `lean lean/OddGreedy/Progressions.lean` at the repository root. The Fourier proof, the reduction to two digits and the leading digit law with its consequences are written arguments. These bounds still permit isolated survivors and do not settle termination.
