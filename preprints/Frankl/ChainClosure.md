# Excluding excess one at overlap four

[Block deletion](BlockDeletion.md) · [Lean check](../../lean/Frankl/ChainClosure.lean)

**Theorem.** In a minimum-cardinality counterexample to Frankl's conjecture,
suppose a triple has exactly three collisions for one of its points and
the larger single-marker overlap is four. Then the only possibilities left
by this argument are

```math
(s,z,h)=(1,2,3)\quad\text{or}\quad(1,3,2).
```

In particular the high remainder of the collision family is unique.

## Setup

Use the [layer notation and hypotheses](BlockDeletion.md#result-and-hypotheses)
for the triple with markers $a,b,c$. In particular $D,B,C,V$ are the
remainders from the labels empty, $b$, $c$, and $bc$ respectively.
Write $K=D\cap C$, $H=\bigcup D$ and $W=H\setminus L$ for the nonempty
block in the earlier descent. Each member of $D$ contains $W$ (high)
or misses it entirely (low). Here $s$ counts the high members of $K$,
$z$ counts high members in the two single-marker overlaps with multiplicity,
and $h$ is the largest excess in the projected family. We use the
[three possibilities at overlap four](BlockDeletion.md#restrictions-at-the-next-overlap).

## Proof

Suppose $(s,z,h)=(2,3,1)$. The
[forced chain](BlockDeletion.md#a-forced-chain-when-the-excess-is-one)
and the [choice of side](BlockDeletion.md#which-side-carries-the-minimal-high-remainders)
give the following facts, after orienting the markers as there.

* There is a point $x$ present in every member of $B$ and absent from
  every low member of $D$. Indeed, fix a minimal high remainder from
  $D\setminus K$, which exists by the supply bound. Its deletion witness
  works because the proper low member of $K$ contains every low member
  of $D$ and omits the witness.
* Every inclusion-minimal high member of $D\setminus K$ belongs to $V$.
  The orientation is common to all choices since only one side carries
  a proper high overlap member.
* At least two members of $B$ lie outside $V$.

Choose any $Y\in B\setminus V$. Since $B\subseteq D\cup C$ and
$B\cap C\subseteq V$, we have $Y\in D\setminus K$. The point $x\in Y$
forces $Y$ to be high. By finiteness there is an inclusion-minimal high
member $Q$ of $D\setminus K$ contained in $Y$. Indeed minimize among
the candidates contained in $Y$, a nonempty family since it includes
$Y$ itself. Any proper subcandidate would still be contained in $Y$.

Now $Q\in V$. Adjoining the unlabelled member $Y$ to the $bc$ copy
of $Q$ produces the $bc$ copy of $Y$ by union closure. Thus $Y\in V$,
a contradiction. $\square$

The [Lean file](../../lean/Frankl/ChainClosure.lean) checks the final
implication from the layer hypotheses, using a finite list of high
remainders. The earlier structural deductions are written inputs.
This leaves two cases at overlap four and does not address larger overlaps.
