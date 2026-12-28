# Excluding excess three at overlap four

[Block deletion](BlockDeletion.md) · [Overlap four](BlockDeletion.md#restrictions-at-the-next-overlap)

**Theorem.** Under the [overlap-four hypotheses](BlockDeletion.md#restrictions-at-the-next-overlap)
the triple $(s,z,h)=(1,2,3)$ is impossible. Together with the exclusions
of [excess one](ChainClosure.md) and [excess two](ExcessTwo.md), this
forces the larger overlap $r$ to be at least five whenever there are
exactly three collisions in a minimum-cardinality counterexample.

Suppose to the contrary that $r=4$ and $(s,z,h)=(1,2,3)$. Write
$R,J$ for the two low members of $K$, ordered by inclusion. This
ordering exists because their union is again low in $K$. Every low
member of $D$ is contained in $J$ by union with $J$.

**Proposition.** Every inclusion-minimal member of $B\setminus V$
is low, and $J=L$. Thus $K$ consists of the chain
```math
R\subsetneq L\subsetneq H.
```

## A witness for every initial triple

Fix any permitted trim $I$. The supply bound (2) gives
$3n\ge d+l-1\ge8$, so $n\ge3$. Take any three initial high
remainders of $D\setminus K$ in inclusion-respecting order. After
the [deletion lemma](BlockDeletion.md#deletion-lemma), a point
violating the new threshold must lie in $L$ and be omitted by some
chosen remainder. Each such point $x$ belongs to all of $K$ since
$s=1$, and to both entire overlaps since $z=2$. Its original slack
in $G$ is therefore at least $l+2\ge4$. Since $m\le6$, losing even
two occurrences would suffice. Consequently $x$ is omitted by all
three chosen remainders and $m\ge5$. In particular at least two
of the three occur on a common single-marker side in $G$.

Some member of $I$ must omit $x$. Otherwise the full loss lists
contain it eight times, in addition to three occurrences in $K$
and two in $E$. The first threshold drop of seven would leave
slack at least six. Crossing that member of $I$ with $B$ shows
that every member of $B$ contains $x$. In particular **no initial
triple contains a member of $B$**.

## A shorter deletion

Suppose $S$ is inclusion-minimal in $B\setminus V$ and high.
This difference lies in $D\setminus K$. Start the order of high
remainders there with all those contained in $S$, ending that
segment with $S$. It has length at least four by the preceding
witness argument. None of the first three lies in $V$, since
union with the unlabelled $S$ would put $S$ in $V$. None lies
in $B$ either. Thus at least two occur on side $a$, and the first
two have between one and two copies on that side in total.

Delete all copies of just the first two, using the same closure
argument as in the deletion lemma. If there were $i$ copies on
side $a$, delete $i$ minimal single-marker members on side $b$,
starting with $S$. This is possible since $B\setminus V$ is a
downset in $B\cup V$, and both single-marker layers originally
had equal size. The threshold drop is $m=2+i\le4$, and the markers
lose $m$ occurrences each. Every point of $W$ loses at least
$4+i+1=m+3$ occurrences since $S$ is high. Points of $L$ in both
chosen remainders lose at least four occurrences, and all others
have slack at least four as above. Exterior points have slack at
least $d+l$. The unlabelled $H$ survives, contradicting minimality.
This proves the first assertion.

## Identifying the low maximum

The nonempty trim $I$ supplies a low member of $A$ in $D$,
so $J\in A$ by adjoining $J$. If $B\setminus V$ is nonempty,
its minimal members similarly force $J\in B$. Otherwise $B$
consists of $H$ and three low overlap members. Unless one of
these three belongs to $D$, all three belong to $C\setminus D$,
giving $\gamma\ge6$. But then
```math
|B\setminus V|=t-v-4\ge\gamma+u-6\ge2,
```
a contradiction. Again $J\in B$. Thus $J$ is the low member
of $E$ by taking the union of its two labelled copies. This proves
$J=L$. $\square$

## A frequency cost of the chain

Fix any critical point $w$ of $W$ in the original family, which exists
by the [overlap-four corollary](BlockDeletion.md#restrictions-at-the-next-overlap).
For every $x\in L\setminus R$ there are at least four distinct remainders
in $C\setminus D$ containing $w$ and omitting $x$. In particular $\gamma\ge7$.

Indeed, $L$ occurs in all eight layers. It belongs to $D,C,A,B$ by
the chain and the preceding proof, and taking unions gives the other
four labels. Thus at least eight members contain $x$ but omit $w$.
Since $w$ occurs $k$ times and $x$ at most $k$ times, at least eight
members contain $w$ but omit $x$.

No remainder $Y$ of the latter kind belongs to $D$. Otherwise $Y\cup R$
would be high in $K$, hence equal to $H$, despite missing $x$.
As every layer lies in $P=D\cup C$, all these remainders belong to
$C\setminus D$. None belongs to $A$ or $B$, since union with its
$C$ copy would put it in a single-marker overlap, whose only high
member is $H$. Here any member of $A$ or $B$ meeting $W$ is high.
Neither member of $E$ qualifies. Only $C,U,V,P$ remain, so each
remainder accounts for at most four occurrences.

## Six additional occurrences

The two loss lists
```math
M_a=(A\cap U)\cup I,\qquad M_b=B\cap V
```
each have size four and contain $H,L$. In each list the two remaining
remainders are low by $z=2$ and the trim restriction. Every cross pair
covers $L$, so for fixed $x\in L\setminus R$ at least one of these
two pairs has both its members containing $x$. Each such member
occurs in its own single-marker layer, in $P$, and in at least one
of $D,C$ because $P=D\cup C$. These are six distinct occurrences
outside the eight copies of $L$, all containing $x$ but omitting $w$.
Thus the required number of occurrences containing $w$ but omitting
$x$ rises to at least fourteen. The four-copy bound gives at least
four distinct remainders as claimed.

**Equality restriction (optional).** If $\gamma=7$, every member of $C\setminus D$
contains every critical point of $W$ and is disjoint from $L\setminus R$.
This follows by applying the bound to every such pair $w,x$, since
$|C\setminus D|=4$. In particular every low member of $A,B$ belongs
to $D$. For each $x\in L\setminus R$ at most two distinct low
remainders in $A\cup B$ other than $L$ can contain $x$, since three
would require at least $8+9=17$ occurrences against at most sixteen.

Now $`|B\setminus V|\ge\gamma+u-6>0`$. Its minimal member is low by
the proposition and distinct from both low members of $M_b$ outside
$L$. Thus some low member of $B$ omits $x$, forcing **every** member
of $A$ to contain $x$ by cross coverage. The two low members of $M_a$
outside $L$ exhaust the allowance. Since $A\cap B\subseteq E$, all
low members of $B$ other than $L$ omit $x$. Varying $x$ shows that
they are contained in $R$, and $A$ has precisely three low members
including $L$.

In fact $C\setminus D$ has maximum $R\cup W$. For any member $Y$
of this difference, $Y\cup L$ lies in $C$ and contains the nonempty
$L\setminus R$, so it belongs to $K$. It meets $W$ at a critical
point, hence equals $H$. Thus $W\subseteq Y\subseteq R\cup W$.
Taking the union with $R$ gives $R\cup W$ in $C$, outside $K$
since it meets $W$ and misses $L\setminus R$.

## Forcing two copies on side b

Return to arbitrary $\gamma\ge7$. Fix the trim $I$ and any initial
triple of high remainders in $D\setminus K$. Let $i,j$ count the
members of this triple occurring on sides $a,b$ respectively in $G$.
By the [witness argument](#a-witness-for-every-initial-triple) none
belongs to $B$. In particular $j$ counts exactly those belonging to
$V$. We claim that $j\ge2$.

Otherwise the same argument gives $i\ge2$, since $m=3+\max(i,j)\ge5$.
In the deletion lemma choose the $i-j$ balancing deletions on side
$b$ from $B\setminus V$. Indeed this downset is untouched by the
triple and has size
```math
|B\setminus V|=t-v-4\ge\gamma+u-6\ge3,
```
using $u\ge l\ge2$. Successively deleting minimal members of the
downset therefore suffices. The witness for **this choice** of
deletions belongs to every member of $B$ by the same trim argument.
Its slack before deletion was at least four and it loses at least
$i-j$ occurrences. Since $4+i-j\ge3+i=m$, it cannot violate the new
threshold. This proves the claim.

The high members of $D\setminus K$ outside $V$ form a downset among
these high remainders. Indeed any smaller member in $V$ would put the
larger one in $V$ by union with the unlabelled larger member. Ordering
this downset first now shows that **at most one high member of
$D\setminus K$ lies outside $V$**.

## Charging the copies in the two marked layers

Fix $w,x$ as in [the frequency count](#a-frequency-cost-of-the-chain).
Let $q$ be the number of remainders in $C\setminus D$ containing $w$
but omitting $x$, with $`q_U,q_V`$ counting those also in $U,V$
respectively. In the original family the number of occurrences of
$w$ without $x$ is
```math
2q+q_U+q_V\le 3(\gamma-3)+\min(q_U,q_V).
```
Indeed only the four layers $C,P,U,V$ can contribute, and $q\le\gamma-3$.

Every high member of $A$ or $B$ other than $H$ belongs to
$D\setminus K$, since a copy in $C$ would put it in its own overlap,
whose only high member is $H$. Thus $B$ has at most one such high
member, since it must be outside $V$. On side $a$, at most one is
outside $V$, and inside $V$ at most $v-4-q_V$ are possible. Indeed
the four members of $B\cap V$ and the $q_V$ counted remainders are
disjoint and unavailable, the latter being outside $D$.

Let $`a_0,b_0`$ count low members of $A,B$ respectively other than $L$.
Subtracting $H,L$ and the proper high members gives
```math
\begin{aligned}
a_0 &\ge t-u-2-(1+v-4-q_V)\ge\gamma-1+q_V,\\
b_0 &\ge t-v-2-1\ge\gamma+u-5\ge\gamma-3+q_U.
\end{aligned}
```
Here $t\ge\gamma+u+v-2$ and $`u\ge l+q_U\ge2+q_U`$ since the
counted remainders are absent from $A$.

Cross coverage forces either all of $A$ or all of $B$ to contain
$x$. Each low member counted on that side contributes at least three
occurrences of $x$ without $w$ as before, in addition to the eight
copies of $L$. Hence there are at least
```math
8+3\min(a_0,b_0)\ge8+3(\gamma-3)+3\min(q_U,q_V)
```
such occurrences. This strictly exceeds the upper bound for $w$
without $x$, contrary to criticality of $w$. $\square$

The [Lean checks](../../lean/Frankl/ExcessThree.lean) verify the supply
of balancing deletions, the numerical implication forcing $j\ge2$ and
the final frequency contradiction given the layer counts. The set
arguments are written proofs. Larger overlaps and families with more
than three collisions remain open here.
