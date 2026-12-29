# Excess two excludes a chain at every overlap size

Use the [three-collision setting and notation](BlockDeletion.md#result-and-hypotheses)
of a minimum counterexample. Fix any permitted trim with $s=h=2$.
Write $R$ for the low member of $K$ and $J,H$ for the two high
members, with $J\subsetneq H$.

**Theorem.** $R\cup J=H$. In particular at overlap six only the
incomparable case remains under these hypotheses.

Suppose $R\subseteq J$. All low members of $D$ lie inside $R$ by
union with $R$, since it is the only low member of $K$.

## Two remainders outside J

Choose a point of $H\setminus J$. It lies in $L$ since $J$ contains
$W$. By cross coverage one entire side $Y$ among $A,B$ contains
this point. Write $X$ for the other side and $`u_X,u_Y`$ for their
partner sizes. By the [block deletion corollary](BlockDeletion.md#consequences)
$u_X\ge l\ge2$. All of $Y$ lies in $P=D\cup C$. At most $\gamma-3$
members lie in $C\setminus D$ and only $H$ can lie in $K$.
Thus the number of members of $D\setminus K$ outside the downset
of $J$ is at least
```math
|Y|-1-(\gamma-3)=t-u_Y-\gamma+2\ge u_X\ge2.
```
All are high. Take the first two in an inclusion-respecting order
of this collection, calling them $`Q_1,Q_2`$.

## Deletion and slack

Delete all copies of both in $G$. For each $Q_i$, any subremainder
in $P$ belongs to $D\setminus K$, since a contained member of $C$
would force $Q_i\in C$ by union. Every surviving subremainder lies
inside $J$ by the order, so no union can regenerate $Q_i$.
This is the [deletion outside the intermediate member](TwoHigh.md#deleting-outside-the-intermediate-member)
with no restriction on partner membership.

Balance the losses as in the [deletion lemma](BlockDeletion.md#deletion-lemma).
The threshold drops by at most four. The marker, exterior and $W$
estimates apply unchanged and the unlabelled $H$ survives. Points
of $L$ in both chosen remainders lose at least four occurrences.

If $x\in L$ is missing from some $Q_i$, then $Q_i\cup R$ and
$Q_i\cup J$ are in $K$ and outside the downset of $J$, so both
equal $H$. Thus $x\in R$ and all three members of $K$ contain $x$.
By (1) of block deletion, $z+s(I)=r-2-\delta$. Each loss list has
size $r$, so each has a low member. Adjoining $R$ to such a member
using its $D$ and $C$ copies gives a low member of that side's
overlap containing $x$. Thus each list contains $x$ at least twice,
including $H$. Cross coverage puts $x$ throughout at least one list.

Consequently the projection lost at least $3+2+r+2$ occurrences
from $K,E$ and the two lists against a threshold drop of $r+3$.
The resulting slack of at least four suffices. This gives a smaller
counterexample, a contradiction. Union closure in $K$ now forces
$R\cup J=H$. $\square$

[Lean](../../lean/Frankl/ChainExcessTwo.lean) checks the numerical
implications only. The set arguments are written proofs.
