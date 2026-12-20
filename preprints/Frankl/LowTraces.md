# Small average traces on eight points

[Statement and weight inequality](EightExterior.md) · [Exhaustive check](../../experiments/Frankl/lowTraces.cjs)

**Proposition 3.** In the notation of [Lemma 1](EightExterior.md#a-weight-inequality), if some outside trace family has mean below three, a point of $B\cup X$ is abundant.

Suppose all eleven points are rare. Choose an outside trace family $M$ of **minimum** mean $\mu$. It contains $X$, is union-closed, and satisfies
```math
m\in M,\ d\in D\quad\Longrightarrow\quad m\cup d\in M.
```
In particular a member of $D$ need not itself be a trace in $M$. The closure condition still forces many large traces if there are enough distinct members of one size in $D$.

## Finite lemma

Let $D$ have no three triples on at most five points, as follows from rarity and the cited configuration theorem in [the first part](EightExterior.md#known-configurations). The conditions on $M$ imply the following bounds on $t,u,v$, the numbers of triples, four-sets and five-sets in $D$.

| Hypothesis | $t$ | $u$ | $v$ |
|---|---:|---:|---:|
| $`\mu<3`$ | $\le2$ | $\le6$ | $\le4$ |
| $`\mu<73/28`$ | $\le2$ | $\le2$ | $\le1$ |

**Computer-assisted proof.** For $e=0$ or $11$ assign each trace $m$ cost $28(|m|-3)+e$. The two hypotheses say exactly that total cost is strictly negative for the corresponding choice of $e$. All traces of size at least three have nonnegative cost.

First generate the union closure of the top and **all** traces of sizes zero, one and two. Call this family $G$. Its cost must already be negative for $e=0$. Label the $s$ singleton points first. Start with the top and all nonempty subsets of those points, counting the top only once. All remaining possible pairs have at least one endpoint outside the first $s$ points. Choose a subset of these optional pairs in increasing order of larger endpoint, breaking ties by smaller endpoint. Adding a pair $a$ requires only $a$ and all $a\cup g$ for previous $g$, by union closure. No other pair is created.

* At a node with $b$ optional pairs still available, let $c$ be the sum of $|m|-3$ so far. Each future pair reduces this sum by at most one and the empty trace by at most three. Discard the entire subtree if $c\ge b+3$.
* Test both choices of the empty trace when they give negative cost. For these tests alone require nonincreasing degrees in the optional pairs within each of the two groups of points. Every completed graph admits such a labelling. Ties can cause repetitions. An unsorted graph can still have sorted extensions, so the degree test never cuts off recursion.

For each resulting $G$, try to choose the first forbidden number of distinct members of a single size from $D$. In turn, for each choice $d$, replace the current trace family $G'$ by
```math
G'\cup\{g\cup d:g\in G'\}.
```
Every forced trace belongs to $M$ and every new one has size at least three. Count each once. Stop a choice as soon as total cost becomes nonnegative. Try all choices in increasing mask order, skipping only triples of three-sets whose union has size at most five. A real violation would supply a choice surviving every step, since even the omitted traces have nonnegative cost.

The [checker](../../experiments/Frankl/lowTraces.cjs) visits 691,678 graph nodes and tests 245 bases. It finds no surviving violation. The following recursive call counts include the initial call for each base.

| $e$ | Member size | Number sought | Calls |
|---:|---:|---:|---:|
| 0 | 3 | 3 | 36,210 |
| 0 | 4 | 7 | 9,822 |
| 0 | 5 | 5 | 1,983 |
| 11 | 4 | 3 | 300 |
| 11 | 5 | 2 | 263 |

## Applying the bounds

If $\mu\ge73/28$, choose $k=13/2$ in Lemma 1. The required mean is exactly $73/28$. The coefficients of $w,p$ are negative. The first row of the table bounds the left side of (1) by
```math
(33/2)2+(13/2)6+(1/2)4=74<151/2=56+3k.
```
If $`\mu<73/28`$, choose $k=28/3$, valid by the universal mean bound of two in Lemma 1. The second row gives at most
```math
(58/3)2+(28/3)2+10/3=182/3<84=56+3k.
```
Both contradict (1). This proves Proposition 3. Together with [Proposition 2](EightExterior.md#the-case-of-means-at-least-three) this covers every family, including the case without outside traces.

## Reproduction and limits

Run both parts from the repository root with Node.js.

~~~sh
node experiments/Frankl/eightExterior.cjs
node experiments/Frankl/lowTraces.cjs
~~~

The proof relies on these finite computations and the cited configuration results. The searches use integer operations on small masks and counts. Neither the exhaustive reductions nor their implementations have been formalized in Lean. The bound concerns a triple with at most eight exterior points. The unrestricted conjecture and priority of this special case remain separate questions.
