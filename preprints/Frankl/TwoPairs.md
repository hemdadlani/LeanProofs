# The shape of five losses

Use the [five-loss setting](FiveLosses.md) with $n=5$ in a
minimum counterexample with three collisions and excess two.
Choose the trim inside $J$. Fix any point $p$ exceeding the
threshold after erasure and balancing. Thus $p\in M$.
Write $S$ for the image of the second pair through $p$,
besides $L,H$.

**Theorem.** Five base losses are impossible. Consequently
$n\ge6$ in the three-collision, excess-two setting.

We first show that $i=5$ is necessary. The five losses of $P$ all
come from pairs $A,A\cup W$ with distinct images
$A=L,S,T,B_1,B_2$ inside $L$. Moreover

```math
S\cup T=L,\qquad B_1,B_2\subseteq S\cap T,\qquad
B_1\subsetneq B_2
```

after numbering. There exists $q\in R\cap L$ with $q\in T\setminus S$
and $p\in S\setminus T$.

## Choosing images for deletion

We will delete $z=i-3$ images, one or two.
Consider the images of members of $D$ meeting $M$ other than
$L,H$. Each contains $H\setminus R$, hence $p$. Keep only
images whose entire fibre is in $D$. There are at least two
distinct retained images. Indeed if $L\in D$, the four or more
proper low longer overlap members lie in $D$, since a contained
$C$ member would put $L$ in $K$. If $L\notin D$ there are at
least three members of $X\cap D$ other than $H$ by the
[layer count](SevenLosses.md#three-deletable-remainders).
The only possible duplication or exclusion is at $S$, which
has just two lifts. Thus we lose at most one candidate.

For a retained image $A$, use a high lift if present. Otherwise
the only lift is low. In the high case any $U\in P$ with
$\pi U\subseteq A$ is contained in that lift. In the low case
$A\cup U$ belongs to the same singleton fibre, giving the
same containment. Thus $U\in D$, since a contained $C$ member
would put the lift in $K$. In particular every projected
submember meeting $M$ is itself retained.

Take the first $z$ retained images in inclusion order.
Surviving proper submembers miss $M$, so deletion of all copies
preserves closure. Any point of $L$ omitted by a chosen image
is omitted by a chosen low lift $V$. Indeed a high lift
contains a low member of $D$ meeting $M$ by the
[minimal-member argument](EraseHigh.md#a-low-member-for-a-second-deletion),
whose image is chosen, possibly equal to the original image.

By [balancing](SevenLosses.md#balancing-the-final-deletion)
the final drop is at most $2z$ and common points lose at least
$z$ hits beyond it, covering all violations. The exterior slack
is at least $14-(5+i)\ge4$ and the unlabelled $L$ survives.
Thus some omitted $q\in L$ must have slack strictly below $2z$
before this deletion. Fix a corresponding $V$ as above.
Since $V$ contains $H\setminus R$, we have $q\in R$.

## Forcing two further pairs

Write $u,v,w$ for the losses through $q$ in $P,\widehat X,\widehat Y$.
Its slack is at least

```math
4+2u+v+w-(5+i)
```

by [the original slack](NestedShort.md#a-restriction-on-high-predecessors)
and $j\le i$ from [five losses](FiveLosses.md), so no restorations
are needed. Here $w\ge1$, $v\ge u-(5-i)$ by inclusion.
If $u\ge3$ this gives at least four units. Thus $u=2$
by the five-loss theorem.

Adjoining $V$ to any nonsingleton fibre preserves distinct
intersections with $W$ and maps it into a fibre hitting $p$,
over $S$ or $L$. Hence all five losses are distinct pairs.
As $V$ misses $q$, every pair missing $q$ must map over $S$.
In particular $q\notin S$, and the second pair through $q$
has image $T$ missing $p$. Its image after adjoining $V$ must
be $L$, so $T\subseteq L$ and this pair is $T,T\cup W$.
Adjoining the low member $T$ to the pair over $S$ gives the
pair over $L$ since both $p,q$ are now present. Thus
$S\cup T=L$ and the pair over $S$ is $S,S\cup W$.

The other two pairs miss both $p,q$. Adjoining $V$ maps
them over $S$, so they too consist of a low and a high member
with image inside $S$. Adjoining $T$ maps them over $T$, as
the resulting pair still misses $p$. Joining either low member
to the other pair gives a pair missing both points, so their
images are comparable. This proves the asserted shape.

## The fourth loss forces the fifth

At least one of the pairs over $B_1,B_2$ occurs in full in
$\widehat X$, since at most one of the five pairs is missing
there. Adjoining $T$ to that pair puts both $T,T\cup W$ in
$\widehat X$ by closure under adjoining $P$. Hence $v=2$.
For $i=4$ the slack at $q$ is at least $4+4+2+1-9=2$,
contradicting the strict bound $2z=2$. Thus $i=5$.

In particular, for every low $U\in P$ the image $B_1\cup U$
is one of the five images, by adjoining $U$ to the pair over $B_1$.
Thus any two points of $L\setminus S$ have identical membership
in low sets of $P$, as do any two points of $L\setminus T$.

## A final deletion when the shorter side contains both pairs

Every point of $L$ hitting just two base losses lies in exactly
one of $S,T$. Indeed a point in both has at least three losses,
and their union covers $L$. Each such point hits both its pairs
in $\widehat X$ since $i=5$.

Suppose $\widehat Y$ contains both pairs over $S,T$.
Every violating point then loses one extra shorter single beyond
the loss at $L,H$. Its excess is at most one, since it starts
with slack at least one and loses at least $4+2+2$ hits for a
drop of ten. Repeat the deletion with just the first retained
image. An omitted point would have to lie in $R$, hit only two
base losses and have slack less than two. But its slack is at
least $4+4+2+2-10=2$, impossible.

Hence $j\le2$. Indeed three pairs in $\widehat Y$ would either
include both pairs over $S,T$ or include one over $B_1,B_2$.
In the latter case adjoining $S$ and $T$ to that pair puts both
pairs in $\widehat Y$.

## Choosing the balancing deletions

We may now choose the $5-j\ge3$ balancing deletions of projected
shorter singles afresh. The fibres and $j$ are independent of
these deletions. We will give slack at least four to every point
of $R\cap L$ missed by some member of $X$ and hitting exactly two
base losses. If there is no such point, use any balancing.

Otherwise fix one such point $x$. Every member of $Y$ contains it
by cross coverage. Consider the [surviving difference](ShortCoverage.md#the-projected-family)
$E'=(Y\setminus U_Y)\setminus I$. Its size is

```math
t-|U_Y|-r\ge |C|+|U_X|-2-r\ge7.
```

Indeed $|C|\ge3$ and $|U_X|\ge r+6$, since the three pairs
missing the original violating point $p$ belong to
$\widehat X\setminus X$. Discard from consideration low members
of $E'$ in nonsingleton fibres. There are at most two since they
hit $x$. At least five distinct images remain, since we never
keep both members of a pair.

For each remaining $A$, any $U\in\widehat Y$ with
$\pi U\subseteq\pi A$ satisfies $U\subseteq A$. This holds
because $A$ is high or its fibre is a singleton. Thus $U\in E'$
by the downset property, and it contains every point of $L$
missed by $X$. Take the first three minima for balancing in
the union of the downsets of these images within $\pi\widehat Y$.
These are also successive minima of the entire layer.
The three additional hits raise the required slack to at least
$4+4+2+1-10+3=4$. Complete the balancing arbitrarily.

## Using the trim

Apply the two-image deletion argument again to this balancing,
choosing a new violating point and naming the images afresh
as $S,T,B_1,B_2$ with witnesses $p,q$ as before. The omitted
$q$ with slack less than four must now be common to $X$.
Its [initial slack](NestedShort.md#which-points-can-obstruct-a-restoration)
is at least four plus its trim hits, using all three collisions
and $J$ in the shorter overlap. Thus it hits at most two trim
members, as the remaining slack is at least one plus its trim hits.

Choose a low trim member $U$ missing $q$ among the at least four
low trim members. It misses $p$ as well since $I$ lies inside $J$.
Adjoining $U$ to the pair over $S$ gives a pair hitting $p$ but
missing $q$, necessarily the same pair. Similarly it preserves
the pair over $T$. Thus both pairs lie in $Y\cup U_Y$, since
$U\in Y$ and $P=D\cup C$. Both lifts of $S$ survive trimming
as they contain $p$. Since $j\le2$, a lift of $T$ must be trimmed.

Every violating point lies in $S$, because the low lift $V$
used to force the shape contains $M$ and lies inside $S$.
Hence every violation has excess at most one by the extra
shorter loss over $S$. Delete just the first retained image.
As before any obstructing omitted point lies in $R$, hits
exactly two base losses and needs slack less than two.
It must be common to $X$ by our choice of balancing.
If it lies in $S$, the shorter loss over $S$ gives slack at
least two. Otherwise it lies in $T$, so it hits the trimmed
lift of $T$, again giving slack at least two. This contradiction
proves the theorem. $\square$

[Lean](../../lean/Frankl/NestedChain.lean) checks the arithmetic
for three or more losses, the incidence implication from the
five possible images, the supply bound and final slack estimates.
The structural proof, choice of balancing
and final deletion are written arguments.
