# Erasing the high block

Use the [remaining nested case](NestedShort.md) in a minimum-cardinality
counterexample with three collisions at a marker of a triple and a
permitted trim of excess two. Use the
[eight layers](NoExcessOne.md#setup). In particular $W=H\setminus L$,
$M=H\setminus J$, every member of $X$ contains $M$, and the shorter
overlap $Y\cap U_Y$ is entirely high and contains $J,H$.

Write $\pi S=S\setminus W$ and let
$e(B)=|B|-|\pi B|$ count the losses on a family of remainders.
Put

```math
n=e(P),\qquad i=e(X\cup U_X),\qquad j=e(Y\cup U_Y).
```

In particular $j$ is measured **before** trimming.

**Theorem.** We have $n+i\ge6$. Thus $n\ge3$.
If $n=3$, then $i=3$ and some point $x\in M$ of original frequency
$k$ occurs in the shorter overlap only at $H$. All losses in $P$
apart from identifying $L,H$ miss this same $x$. Moreover

```math
e(U_X)=3,\qquad e(X)=1,\qquad
e(D)+e(C)\ge2.
```

Equality in the last inequality requires $e(Y)=3$, $e(U_Y)=0$
and $L\in D$.

## Restoring the shorter side

Write $r=|X\cap U_X|$, $b=|Y\cap U_Y|$ and $d=r-b$.
The [excess formula](NestedShort.md#which-points-can-obstruct-a-restoration)
gives $d\ge4$ and at least $b+3\ge5$ low members in the longer
overlap. Both $L,H$ lie in that overlap. Also $L\in Y\cup U_Y$.
Indeed $L\in D\cup C$, and adjoining a low member of $Y$ gives
the required copy. Thus $1\le i,j\le n$.

Suppose $n+i\le5$ or $n=i=3$.
In either case $n\le4$. No nonempty subset of $W$ belongs to $P$,
since adjoining it to each low member of the longer overlap would
give at least five distinct identifications.

Start with the [projection](BlockDeletion.md#inputs-from-the-first-descent)
before the $d$ trim deletions, still deleting the double-marker
empty remainder. Erase $W$. The two base layers lose $n$ members
each, since the empty remainder is alone in its fibre. The single
layers lose $i,j$ respectively. To balance them delete $d+i-j$
successive minimal members from the projected shorter side.
This number is nonnegative and equals its size surplus.

Prefer to delete images of the original trim $I$ that are absent
from $\pi((Y\cup U_Y)\setminus I)$. These form a downset in the
projected shorter side. Indeed the surviving single layer is closed
under adjoining members of $P$, hence its image is closed under
adjoining members of $\pi P$. There are at least $d-j$ such images.
Thus at most $\max(0,j-i)$ distinct trim images need be
restored. More precisely, if $j_0$ denotes the
loss on the trimmed single layer, the downset has size $d-j+j_0$,
so at most $\max(0,j_0-i)$ of its elements remain.

Relative to the trimmed projection $G$, the new size drops by
$2(n+i)$ and each marker count by $n+i$. The family is union-closed
by projection and minimal single deletions. The unlabelled $L$
survives and is nonempty since $M\subseteq L$.
Restorations add no exterior hits, and the
[exterior slack](BlockDeletion.md#deletion-lemma) is at least
$|D|+b\ge r+2b+1$ by the supply bound, enough for $n+i\le6$.

For $p\in L$ write $c_p$ for its hits in $K$, $h_p$ for its hits
in the shorter overlap besides $H$, and $d_p$ for its original
deficit below $k$. Count the shorter side directly before trimming.
If $p$ is common to $X$, its slack before the new losses, measured
against the threshold of $G$, is $d_p+c_p+h_p$ by the
[loss lists](NestedShort.md#which-points-can-obstruct-a-restoration).
Erasing $W$ costs another four hits from $L,H$ in the four layers.
Thus its credit against the drop $n+i$ is at least five.

If $X$ misses $p$, then $p\in J$ and all of $Y$ contains $p$.
Its slack in $G$ is at least three since $c_p\ge2$ and $L,H$
are in the longer overlap. Erasing $W$ from $G$ costs at least
three more hits from $L,H$, and a fourth unless $L\in I$.
If $L\in I$, then $j_0\le j-1$ because $H$ survives. Hence its
credit after restorations is at least
$6-\max(0,j-1-i)$ when $L\in I$, and at least
$7-\max(0,j-i)$ otherwise. Both bounds cover $n+i$ whenever
$n+j\le7$, since $n+i\le6$.

The only remaining numerical case is $n=j=4$, $i=1$. Here the
credit for a point omitted by $X$ is at least four against a drop
of five. A violation requires slack exactly three in $G$ and no
further base losses hitting $p$ beyond the pair $L,H$. Hence
only $L,H$ hit $p$ in the longer overlap, so choose a low member
there missing $p$. There is another nonsingleton fibre of $P$,
missing $p$, since the fibre of $L$ then has size two. Adjoin
the chosen low member to two distinct remainders in that other
fibre. Their different intersections with $W$ are unchanged and
both unions lie in $X\cup U_X$ by closure under adjoining $P$.
They still miss $p$, giving a second loss there, contrary to $i=1$.

Minimality now rules out $n+i\le5$. In particular
$n=3$ forces $i=3$. Then the only possible violation is at a
point common to $X$ with $d_p=0$, $c_p=1$, $h_p=0$ and no other
losses from erasing $W$ in $P$. This gives the asserted $x\in M$.

## Checking the original labels

Assume $n=3$. Equality $i=n$ means every nonsingleton fibre of $P$
is entirely in $X\cup U_X$, by counting the loss in each fibre.
The fibre of $L$ is exactly $L,H$ since all other losses miss $x$.
Every other nonsingleton fibre misses $x$, so lies entirely in
$U_X$ and avoids $X$. Thus $e(U_X)=3$ and $e(X)=1$.

In fact there are exactly two more pairs
$A,A\cup W$ and $B,B\cup W$, with $A\subsetneq B\subsetneq L$.
Adjoin any low member of $X$ to a nonsingleton fibre other than
the pair $L,H$. This preserves distinct intersections with $W$,
and the images hit $x$. They must therefore be exactly $L,H$.
Hence the original fibre is a low and a high member with the same
trace. The union of the two low traces is again such a trace
missing $x$, so it equals one of them. Likewise adjoining any
low member of $D$ missing $x$ to the pair at $B$ shows that it
is contained in $B$. In particular $B$ contains every point
of $L$ omitted by some member of $X$, by cross coverage with a
low trim member missing $M$.

Now erase $W$ directly in the original family. The pair $L,H$
loses six copies. Besides $P,E,X,U_X$ these are either $D,Y$
or $C,U_Y$, since $L\notin K$, the shorter overlap has no low
member and $H$ has every label. Put

```math
v=e(D)+e(C)-1,\qquad z=e(Y)+e(U_Y)-1.
```

Both are nonnegative. The total loss is $10+v+z$, with eight hits
lost on the $X$ marker, $5+z$ on the $Y$ marker and at least six
on the third marker $c$ (retained in this projection).
Every point of $L$ loses at least six hits. Exterior points have
original frequency at most $2(\gamma-3)+u_X+u_Y\le\gamma+t-4$,
whereas $k=|D|+\gamma+t-1$.

We have $z\le2$. Indeed in each remaining fibre the
intersection $Y\cap U_Y$ has at most one member since all are
high subsets of $H$, so the sum of the two losses is at most
the fibre size minus one. If $(v,z)=(0,0),(0,2)$ or $(1,1)$,
the threshold drops by $5,6,6$ respectively, leaving every
point rare. For $(v,z)=(0,1)$ or $(1,0)$ delete one minimal
$Y$ single after projection. Its only possible
single-layer operand in a generating union would be itself.
This gives a threshold drop of six and at least six losses on
each marker. In every case the unlabelled image of $H$ survives,
contradicting minimality. Hence $v\ge1$, with equality only if
$z=2$.

Suppose $v=1,z=2$. We lose thirteen members. If $c$ were already
at frequency at most $k-7$, delete a minimal projected $X$ single
as well. Both other markers now lose at least seven hits. Every
point of $L$ common to $X$ loses a seventh hit in this deletion,
and all others lost at least seven already by the pair at $B$
in $P$. This is impossible. Thus $c$ was critical and lost only
its six guaranteed copies from $P,U_X$. We get $e(C)=e(U_Y)=0$,
so $L\in D$ and $e(Y)=3$.

Both extra pairs therefore occur in $Y$, with their lows in $D$.
If $A\cup W$ were in $D$, so would $B\cup W$ by union with $B$,
contrary to $v=1$. Thus $A\cup W$ is in $C\setminus D$ and
$B\cup W$ is in $C$ as well. The one extra loss in $D$ now
requires $B\cup W\in K$, hence it equals $R$ or $J$. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the preservation
of a difference on $W$ and the arithmetic isolating the case
$n=j=4$, $i=1$. The erasure and label counts are written arguments.
Three losses on erasing $W$ remain possible under these tests.
