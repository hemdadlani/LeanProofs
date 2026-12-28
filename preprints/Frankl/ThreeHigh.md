# Three high collisions at overlap five

[Block deletion](BlockDeletion.md) · [Overlap five](FifthOverlap.md)

**Theorem.** In the [three-collision setting](BlockDeletion.md#result-and-hypotheses)
for a minimum-cardinality counterexample, $r=5$ rules out $(s,z)=(3,3)$.
Together with the [earlier exclusions](FifthOverlap.md), this forces
$s=2$ and $z=3$ or $4$ at overlap five.

Suppose $(s,z)=(3,3)$. All three members of $K=D\cap C$ are high.
Only one of the two overlaps has a high member other than $H$.
By (1) of [block deletion](BlockDeletion.md#inputs-from-the-first-descent)
the excess $h$ is one, $\delta=0$ and every permitted trim is low.
Fix such a trim.

At least one of the two proper members of $K$ lies outside $A\cup B$,
since membership would put it in its own overlap by union with its
$C$ copy. Counting this extra member, the empty remainder and
$A\cup B$ in $P$ gives
```math
d+\gamma-3=p\ge2t-u-v\ge t+\gamma-2.
```
Hence $d\ge t+1\ge l+7$. By (2) there are $n$ high members of
$D\setminus K$ with $`3n\ge d+l-8\ge2l-1>0`$.

## A critical point fixes the orientation

Choose any minimal high $Q$ in $D\setminus K$. Delete all its copies
from $G$ by the [deletion lemma](BlockDeletion.md#deletion-lemma).
If a balancing deletion is needed, prefer a minimal member of the
opposite original difference after trimming whenever available.
These differences are downsets in the respective single-marker layers.

The threshold drops by $m\le2$. By minimality and the deletion lemma,
some $x\in L\setminus Q$ must violate the new threshold. Its slack
before this deletion was at least its number of copies in $K$, at
least one. Hence $m=2$, the slack is one, and no deleted member
contains $x$. In particular $Q$ has a single-marker copy in $G$.

Equality forces $x$ to occur exactly $k$ times in the original family
and only once in $K$. Indeed it lost at least one copy from $K$, two
from $E$ and six from the loss lists against the first threshold drop
of eight. The two loss lists contain $x$ exactly six times. By cross
coverage one list contains $x$ throughout and the other only at $H$.
Call the original family on the latter side $X$ and the opposite one
$Y$. Every member of $Y$ contains $x$.

The two proper members of $K$ miss $x$, so their union is one of
them. Write $R\subsetneq J\subsetneq H$ for this chain. Take any
member of the $X$ loss list other than $H$. Adjoining $J$ by its
$D$ and $C$ copies puts the result in the $X$ overlap. It is high,
omits $x$ and contains $J$. Thus the unique proper high overlap
member $Z$ lies on side $X$ and contains $J$. This identifies the
same orientation for every choice of $Q$.

## Comparing two points of the low block

Fix $y\in J\setminus R$. Adjoining $R$ to any member of $A$ or $B$
gives a high overlap member, either $H$ or $Z$. Thus all of $A,B$
contain $y$. Each of the four members of the $X$ loss list other
than $H$ supplies at least three occurrences of $y$ without $x$,
through its own label, $P$ and at least one of $D,C$.

Since $x$ is critical, at least twelve members contain $x$ without
$y$. None of their remainders can be in $D$. Adjoining $R$ to any
member of $D$ missing $y$ produces a member of $K$ missing $y$,
necessarily $R$, which misses $x$. Therefore the remainders lie
in $C\setminus D$, and only $C,P,U,V$ can supply copies since
$A,B,E$ all contain $y$. Thus $12\le4(\gamma-3)$, or $\gamma\ge6$.

Denote the partners of $X,Y$ by $`U_X,U_Y`$ in the corresponding
order of $U,V$. Write $`l_X,l_Y`$ for the overlap sizes. Since
$l_X\ge2$, the original difference on side $Y$ after trimming has
size
```math
t-|U_Y|-5\ge\gamma+|U_X|-7\ge1.
```
If $Q$ had no copy on side $Y$, the balancing deletion there
would therefore contain its witness $x$, impossible. Thus
$Q\in U_Y$, as $Q$ misses $x$. This holds for every minimal
high $Q$ in $D\setminus K$. By union with unlabelled supersets,
**every high member of $D\setminus K$ belongs to $U_Y$**.

## Comparing with a critical point of the high block

Choose $w\in W$ of frequency $k$, using $\delta=0$. Let $q$ count
remainders containing $w$ without $y$, and $`q_X,q_Y`$ count their
copies in $`U_X,U_Y`$. Among $K$ only $R$ qualifies. Outside $K$
these remainders are in $C\setminus D$ or high in $D\setminus K$,
so $q\le\gamma-2+q_Y$. The number of occurrences of $w$ without
$y$ is at most
```math
2q+1+q_X+q_Y\le 2\gamma-3+3q_Y+|U_X|-l_X.
```
Here $P$ and $D\cup C$ supply two copies per remainder, with an
extra copy for $R$. The $X$ overlap is disjoint from the $q_X$
copies since all of $X$ contains $y$.

Only $H$ can be high in $Y$. Indeed a high remainder there belongs
to $U_Y$ by its $C$ copy or by the preceding conclusion. In $X$,
each high member other than $H,Z$ belongs to $D\setminus K$, hence
to $U_Y$. It cannot occur in the $Y$ overlap by $X\cap Y\subseteq E$
and cannot be one of the $q_Y$ copies. The latter two groups are
disjoint. Thus the low counts satisfy
```math
\begin{aligned}
a_0&\ge t-|U_X|-2-(|U_Y|-l_Y-q_Y)\ge\gamma+l_Y-4+q_Y,\\
b_0&= t-|U_Y|-1\ge\gamma+|U_X|-3
\end{aligned}
```
for $X,Y$ respectively. Counting three labels per low member of
$X$ as before and the separate $Y$ labels gives at least $`3a_0+b_0`$
occurrences of $y$ without $w$. This exceeds the upper bound for
$w$ without $y$ by at least $`2\gamma+3l_Y+l_X-12>0`$, contradicting
criticality of $w$. $\square$

This written argument is one of the [three cases at overlap five](OverlapSix.md).
