# A common layer for incomparable collisions

Fix a permitted trim in the [three-collision setting](BlockDeletion.md)
of a minimum counterexample, with $s=h=2$. By the
[chain exclusion](ChainExcessTwo.md), the low member $R$ and proper
high member $J$ of $K$ satisfy $R\cup J=H$. Let $M=H\setminus J$.
Write $\mathcal Q$ for the high members of $D\setminus K$.

**Theorem.** Every inclusion-minimal member of $\mathcal Q$ lies in
exactly one single-marker layer of $G$, the same one for all minima.
Call its original side $X$ and the opposite side $Y$, with partners
$`U_X,U_Y`$ of sizes $`u_X,u_Y`$. The entire collection $\mathcal Q$
lies in the projected layer on side $X$. If $`t-u_Y-r>0`$, then
$\mathcal Q\subseteq U_X$ and every member of $X$ contains $M$.

## What two deletions force

We have $l\ge2$ by [block deletion](BlockDeletion.md#consequences).
Equations (1) and (2) there give $z+s(I)+\delta=r-2$ and
$3|\mathcal Q|\ge d+l-2-z\ge r+l$, since $d\ge t\ge2r$.
Thus we can take the first two members of $\mathcal Q$ in any
inclusion-respecting order. Delete their copies and balance by the
[deletion lemma](BlockDeletion.md#deletion-lemma).

A point $x\in L$ missed by a chosen $Q$ lies in $R$ because
$Q\cup R=H$. Each loss list has a low member since their combined
high count is at most $r-2$. Adjoining $R$ to that member using the
$D,C$ copies puts a low member containing $x$ in the corresponding
overlap. Each list thus contains $x$ at least twice, including $H$,
and one contains it throughout by cross coverage. Together with
$R,H$ in $K$ and both members of $E$, this costs at least $r+6$
occurrences against a threshold drop of $r+3$.

By minimality, a point must violate the new threshold. Only such
an omitted $x$ can do so. Its slack is at least three and the
second drop is at most four. Thus the drop is four, no deletion
hits $x$, and $x$ has slack exactly three. In particular $x\notin J$
or its loss in $K$ would be larger. Both chosen remainders are
contained in $J$, since adjoining $J$ gives a member of $K$
missing $x$. One single-marker layer loses both chosen copies
before balancing.

## The common side

Any minimal $Q$ can come first, hence has a single-marker copy.
If it had both copies, delete just its four copies. Closure follows
as in the deletion lemma. Both markers lose two occurrences and
$W$ loses four against a threshold drop of two, enough even at
excess two. Points of $L$ in $Q$ lose four, the others have the
slack above, and exterior points have slack at least $d+l$.
This contradicts minimality.

Any two distinct minima can come first together, so their unique
sides agree. Union with unlabelled supersets in $G$ puts every
member of $\mathcal Q$ on that side. In particular
$|\mathcal Q|\le t-r$.

No minimal member of the opposite single-marker layer can be high.
Otherwise delete the three copies of a minimal $Q$, then balance
with that high member. Closure and the same estimates apply,
since $W$ again loses four and points in $Q$ lose at least three.

## When an original difference survives

Suppose $`e_Y=t-u_Y-r>0`$. This counts the remaining original
difference on side $Y$ after trimming. It is a downset in that
layer by union closure with partner copies. A minimal member $T$
of it is low by the preceding paragraph, since the difference
lies in $D$. Start with any minimal $Q$ and a second high member
as above. The $Y$ layer loses at most one chosen copy, so use
$T$ first when balancing. The witness misses $T$ and lies in $M$.
Since $T\cup J$ is in $K$ and misses the witness, $T\subseteq J$.
Thus all of $X$ contains $M$ by cross coverage, and $J$ lies in
the $Y$ overlap by adjoining it to $T$. Likewise $R$ lies there
since $T\subseteq R$ by union with $R$.

Every minimal $Q$ lies inside $J$, so its copy on side $X$ must
come from $U_X$. Union with unlabelled supersets now gives
$\mathcal Q\subseteq U_X$. Thus the original difference on side
$X$ is entirely low. $\square$

[Lean](../../lean/Frankl/CommonLayer.lean) checks numerical implications.
The structural arguments are written. The [frequency comparison](Incomparable.md)
uses these restrictions to exclude $z\le6$.
