# Excess one at arbitrary overlap

The [subsequent argument](NoExcessOne.md) uses the witness below to exclude excess one at every overlap size.

[Block deletion](BlockDeletion.md) · [Overlap six](OverlapSix.md) · [Lean arithmetic](../../lean/Frankl/UniformExcess.lean)

**Theorem.** In the [three-collision setting](BlockDeletion.md#result-and-hypotheses)
of a minimum counterexample, fix any permitted trim. If the largest
excess $h$ in the projection is one, then
```math
s=3,\qquad 4\le z\le r-2.
```
Here $s$ counts high members of $K=D\cap C$ and $z$ counts high
copies in the two overlaps, counting $H$ twice. At $r=6$ only $z=4$
could remain. The [separate argument](SixSplit.md) excludes this too,
so **every trim at overlap six has $h\ge2$**.

## An excess-one witness

Use the [notation and bounds](BlockDeletion.md#inputs-from-the-first-descent)
of block deletion. Suppose $h=1$. We have
$s\ge2$ by [block deletion](BlockDeletion.md#consequences) and $z\le r+1-s$ by (1).
Since $d\ge t=|B|+v\ge2r$, inequality (2) gives
$`3n\ge1+d+l-2s-z\ge r+l-s>0`$.

For **each** minimal high $Q$ of $D\setminus K$, delete its copies
from $G$ by the [deletion lemma](BlockDeletion.md#deletion-lemma).
When balancing, prefer a minimal member of the opposite original
difference after trimming if available. This difference is a downset
in its single-marker layer since the partner is closed upwards there
by union with the corresponding original sets.

By minimality some $x\in L\setminus Q$ must violate the new threshold.
Its previous slack was at least its number of occurrences in $K$,
at least one. The threshold drops by at most two. Thus the drop is
two, $Q$ has a single-marker copy, the slack is one and no deletion
hits $x$. The original projection lost at least one occurrence from
$K$, two from $E$ and $r+1$ from the loss lists against a threshold
drop of $r+3$. Equality forces original frequency $k$ and only one
occurrence in $K$. By cross coverage one list contains $x$ only at
$H$ and the other throughout. Call their original sides $X,Y$,
respectively. Every member of $Y$ contains $x$. Write $`U_X,U_Y`$ for
their partners, $`u_X,u_Y`$ for the partner sizes and $`l_X,l_Y`$ for
the overlap sizes.

The two proper members of $K$ miss $x$, so their union is one of
them. Write $R\subsetneq J\subsetneq H$ for the chain. Since $s\ge2$,
$J$ is high. Adjoining its $D$ and $C$ copies to any member of the
$X$ loss list other than $H$ gives a high member of the $X$ overlap
containing $J$ and missing $x$. Thus $z\ge3$.

## Two high members of the chain

Suppose $s=2$. Every low member of $D$ lies in $R$ by union with $R$,
the only low member of $K$. If any member of $D\setminus K$ lies
outside the downset of $J$, choose a minimal such $S$. It is high.
Starting again from $G$, delete all copies of $S$ and balance as before.
Every remainder in $P$ contained in $S$ lies in $D\setminus K$,
since a contained member of $C$ would put $S$ in $C$ by union.
The surviving proper subremainders lie inside $J$ and cannot generate
$S$. Thus the deletion lemma's closure argument still works.

The marker, exterior and $W$ estimates are unchanged, and $H$ survives.
Points of $L$ in $S$ lose at least two occurrences. Any omitted point
of $L$ belongs to both $R,J$, since $S\cup R$ and $S\cup J$ belong
to $K$ and lie outside the downset of $J$, hence equal $H$. Its slack
is at least three. This gives a smaller counterexample.

Consequently every member of $D$ except $H$ lies inside $J$. As $x$
is absent there and present throughout $Y$, we get
$|Y|\le1+|C\setminus D|=\gamma-2$, contradicting
$`|Y|=t-u_Y\ge\gamma+u_X-2`$.

## Three high overlap copies

We now have $s=3$. Suppose $z=3$. As in the
[overlap-five comparison](ThreeHigh.md), the unique proper high
overlap copy $Z$ contains $J$ and fixes $X$ independently of $Q$.
Fix $y\in J\setminus R$. Adjoining $R$ to any member of either side
gives $Z$ or $H$, so all of $X,Y$ contain $y$.

Each of the $r-1$ members of the $X$ loss list other than $H$ supplies its
own label, $P$ and at least one of $D,C$ containing $y$ without $x$.
There must be at least as many occurrences of $x$ without $y$ since
$x$ has frequency $k$. Their remainders lie in $C\setminus D$, since
any member of $D$ missing $y$ is contained in $R$ by union with $R$.
Only $`C,P,U_Y,U_X`$ can contribute and the $X$ overlap is unavailable.
Thus
```math
3(r-1)\le3(\gamma-3)+u_X-l_X,\qquad
\gamma+u_X\ge r+2+l_X
```
using $`u_X\ge l_X`$. So $`t-u_Y-r\ge l_X>0`$ original difference
members remain on side $Y$ after trimming. If $Q$ had no copy on
that side, balancing there would hit $x$. Thus $Q\in U_Y$ since it
misses $x$. By union with unlabelled supersets every high member
of $D\setminus K$ lies in $U_Y$.

Choose $w\in W$ of frequency $k-\delta$, where $\delta\le r-5$ by (1).
Let $q_Y$ count copies in $U_Y$ containing $w$ without $y$.
There are at most $\gamma-2+q_Y$ such remainders, from $C\setminus D$,
$R$ and high members of $D\setminus K$. Counting $P,D,C$ with only
$R$ duplicated in $D,C$, then both partners, bounds their total
occurrences by $`2\gamma-3+3q_Y+u_X-l_X`$.

Only $H$ is high in $Y$, since any other high member outside its
overlap would belong to $D\setminus K$ and hence $U_Y$. High members
of $X$ other than $H,Z$ likewise lie in $U_Y$, outside the disjoint
groups of $l_Y$ overlap copies and $q_Y$ copies by $X\cap Y\subseteq E$
and the presence of $y$. Thus the low counts satisfy
```math
a\ge t-u_X-2-(u_Y-l_Y-q_Y)\ge\gamma+l_Y-4+q_Y,\qquad
b=t-u_Y-1\ge\gamma+u_X-3.
```
Three labels per low member of $X$ plus the separate $Y$ labels give
at least $3a+b$ occurrences of $y$ without $w$. These exceed the
reverse count by at least
```math
2\gamma+3l_Y+l_X-12\ge2\gamma+r-9>r-5\ge\delta
```
since $`l_X+l_Y\ge r+1`$, $l_Y\ge1$ and $\gamma\ge3$. This forces
frequency above $k$ for $y$, a contradiction. $\square$

The proof is written. Lean checks only the indicated numerical implications.
