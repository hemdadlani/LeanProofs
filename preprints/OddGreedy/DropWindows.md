# Sharp windows for a drop in a return numerator

[Return gcds](ReturnGcd.md#4-powers-that-disappear-on-doubling-the-return-length) · [Finite witnesses](../../experiments/OddGreedy/dropWindows.cjs)

## Statement

Use the recurrence and notation of [ReturnGcd](ReturnGcd.md). Put $`U_{i,s}=\operatorname{num}(D_{i+8s}/D_i-1)`$ in lowest terms. A drop at $p$ at starting index $i$ and lag $s$ means
```math
v_p(U_{i,2s})<v_p(U_{i,s}).
```
As before, period $j$ contains starting indices $8j$ through $8j+7$. Some of the data used in the comparison lie beyond the window.

**Proposition.** For each prime, if the local unit condition holds indefinitely then every block of the following width contains a drop at a listed lag.

| Prime | Lags | Previous width | Width here |
| --- | --- | ---: | ---: |
| 2 | 1, 2 | 4 | 4 |
| 11 | 1, 2, 4 | 10 | 7 |
| 13 | 1, 2 | 4 | 4 |

All three widths are sharp for arguments using arbitrarily long genuine finite prefixes with the indicated lags. More precisely, the upper bounds also hold on blocks with at least 12 further complete continuing rows available. There are genuine prefixes of arbitrarily large length with one fewer period free of drops in the indicated comparisons, simultaneously for all three primes.

In particular [equation (5)](ReturnGcd.md#4-powers-that-disappear-on-doubling-the-return-length) can use **56 starting indices**. A simultaneous survivor exists exactly when there is a fixed start for which
```math
286\mid\prod_{i=8j}^{8j+55}\prod_{s\in\{1,2,4\}}\frac{U_{i,s}}{\gcd(U_{i,s},U_{i,2s})}
```
for arbitrarily large $j$. This uses the earlier result that a failed prime eventually never drops. Even if all three lags are used at all primes, six periods cannot force the factor 11 on long finite prefixes. Existence of an infinite survivor remains unresolved.

## Seven periods suffice at 11

Assume, after shifting period numbers, no drop at 11 begins in periods 0 through 6 at any of the three lags. Write $`A_j,B_j,C_j`$ for the residues of phases 3, 5, 7 in period $j$ modulo 11. By [the local row calculation](ReturnGcd.md#42-recovering-the-local-choices), $B,C$ are binary, $B$ is determined by $A$, fixing $B$ leaves only two possibilities for $A$, and $(A,C)$ determines the whole row.

For a sequence $X$ of any of the three residues, equality $`X_j=X_{j+s}`$ propagates to $`X_{j+s}=X_{j+2s}`$ when $0\le j\le6$ and $s=1,2,4$. Two adjacent identical blocks of $s$ whole rows starting at such $j$ are impossible. Indeed the valuation of the difference of the two starting denominators drops by $2s$ upon advancing $s$ periods, by [equation (7)](ReturnGcd.md#42-recovering-the-local-choices). These statements need only the finite rows being compared.

We use the [five-observation argument](ReturnGcd.md#43-a-short-combinatorial-argument). For equally spaced observations $a,b,c,d,e$, if some two of $a,b,c$ agree, then $c=e$ follows from propagation at the first three positions for the given spacing and at the first position for twice that spacing. Indeed $a=c$ gives the claim directly, and either adjacent equality propagates through the end.

Applied to $C$ at spacing one starting at $0,\ldots,4$, this gives $`C_j=C_{j+2}`$ for $2\le j\le6$. Propagation at lag 2 from $j=5,6$ extends this through $j=8$. Also $`C_7=C_{11}`$ by propagation at lag 4 from $`C_3=C_7`$. Thus $`C_j=C_{j+4}`$ for $4\le j\le7$.

**One more implication from phase 7.** We also have
```math
A_7=A_9\quad\Longrightarrow\quad A_9=A_{11}.
```
Write $`h(j,s,t)=v_{11}(D_{8(j+s)+t}-D_{8j+t})`$. Because $`C_6=C_8=C_{10}`$, the compared denominators agree modulo 11 at phases 7, 0, 1, 2 starting in each of periods 6 and 8. Advancing these four steps loses one digit at phase 2 and none elsewhere, by the regularity of corresponding equal residues. Hence
```math
h(6,2,7)=1+h(7,2,3),\qquad h(8,2,7)=1+h(9,2,3).
```
The second left side is at least the first by absence of a drop in period 6. This proves the implication.

**Case 1.** Some consecutive $B$ values in periods 0 through 7 agree. Let $j$ be the first index of such a pair. If $j\ge3$, alternation up to $j$ gives $`B_{j-3}=B_{j-1}`$, forcing $`B_{j-1}=B_{j+1}`$ by lag 2. This contradicts $`B_{j-1}\ne B_j=B_{j+1}`$. Thus $j\le2$ and propagation makes $B$ constant from 2 through 7. Apply the five-observation argument to $A$ with spacing one starting at 2 and 3. We obtain $`A_4=A_6`$ and $`A_5=A_7`$. The same equalities hold for $C$, forcing two identical blocks of length 2 at period 4.

**Case 2.** The $B$ values alternate from 0 through 7. For $k=0,1,2,3$, consider the observations of $A$ in periods
```math
k,\ k+2,\ k+4,\ k+6,\ k+8.
```
The first three share a value of $B$ and so two agree. Propagation at lag 2 is available through period 7 by the extra implication, and propagation at lag 4 is available at $k$. Thus $`A_{k+4}=A_{k+8}`$. Together with $C$ this forces identical blocks of length 4 starting at period 4. Both cases contradict absence of a drop. The other two primes use the previous width-four proof. $\square$

## Sharpness by finite examples

Prescribe any sufficiently long finite repetition of these patterns. All indices begin at zero. Use bits $b_j=j\bmod 2$ and $`c_j=\mathbf1_{j\equiv1\bmod4}`$.

* At 2 set the four signs in phases $0,2,4,6$ to $`(b_j,b_j,b_j,c_j)`$, with bits 0 and 1 denoting residues 1 and 3 modulo 4.
* At 13 choose phases 1 and 5 by bits $`(b_j,c_j)`$ in the ordered pairs $(6,9)$ and $(4,11)$.
* At 11 set $`C_j=4+b_j`$, $`A_{2k}=1+7b_k`$ and $`A_{2k+1}=3+3c_k`$. Use the associated full rows from [§4.2](ReturnGcd.md#42-recovering-the-local-choices).

The [free lifting theorem](ProductRuns.md#23-joining-the-periods) realizes these finite rows simultaneously by integer starts. There is no need for the same start at every depth.

Here are the complete lists of drops for all starting indices within the claimed widths. The short [checker](../../experiments/OddGreedy/dropWindows.cjs) computes them from the rows. Run it from the repository root with Node.js.

~~~sh
node experiments/OddGreedy/dropWindows.cjs
~~~

| Prime | Lag 1 | Lag 2 | Lag 4 |
| --- | --- | --- | --- |
| 2 | 29, 30 | none | unused |
| 11 | none | 52, 53, 54, 55 | none |
| 13 | 26, 27, 28, 29 | none | unused |

For an odd prime start at the compared phase and scan forward to the first unequal residue. Its difference valuation is zero. Going backwards adds one at each division by the prime, by the regularity of equal residues before that mismatch. At 2, different signs at an even index mean difference valuation one. An equal sign adds $\ell-1$ going backwards over a pair with middle letter $2^\ell$. From an odd index going backwards from the following even index adds $\ell$, since the sum of two odd inputs and the next odd letter is odd. Thus the computation gives exact valuations. The checker requires each scan to find a mismatch within 32 steps. Twelve extra periods cover the largest shift of eight periods and these scans. The lists show that the first drop can be postponed to the last period of each width. This sharpness statement concerns finite prefixes and the proof is computer-assisted. Priority has not been established.

## Formal verification

[DropWindows.lean](../../lean/OddGreedy/DropWindows.lean) proves the comparison of the shifted heights in **carry**. Its **seven** theorem takes the propagation laws and the extra phase-7 implication as hypotheses and forces adjacent identical blocks of length 2 or 4 at period 4. It splits directly on $`B_2=B_3`$. The valuation formulas establishing these hypotheses, the contradiction by expansion and the realization of finite witnesses remain written arguments.

~~~sh
lean lean/OddGreedy/DropWindows.lean
~~~
