# A second high member at overlap five

[Block deletion](BlockDeletion.md) · [Overlap four](ExcessThree.md)

**Theorem.** Let a minimum-cardinality counterexample to Frankl's
conjecture contain a triple with exactly three collisions for one marker.
Use the [layer notation](BlockDeletion.md#result-and-hypotheses), with
overlaps $l\le r$. Then $s\ge2$ in either of these situations.

* $r=5$.
* $r\ge6$, $z=2$ and $l\ge r-3$.

Thus in both cases some member of $K$ other than $H$ contains the
full block $W$. The second case assumes that $H$ is the only high
member in either overlap.

## The loss lists

Suppose instead $s=1$. The two low members of $K$ are comparable
since their union is still low in $K$. Write them as
$R\subsetneq J\subseteq L$. Every low member of $D$ is contained in
$J$, by adjoining $J$.

Fix a permitted trim $I$ on side $a$. Write $\alpha,\beta$ for the
numbers of high members other than $H$ in $A\cap U,B\cap V$ respectively.
By [block deletion](BlockDeletion.md#consequences), $l\ge2$ and $h\ge2$.
Equation (1) there gives
```math
h=r-1-\alpha-\beta-s(I)-\delta.
```
In particular $l\ge r-3$ in both cases, $h\le r-1\le l+2$, and
$\alpha+\beta\le2$. If $h\ge4$ then necessarily $z=2$.
The two loss lists $`M_a,M_b`$ have $r-1-\alpha-s(I)$ and $r-1-\beta$
low members respectively, both at least $h+\delta$.

## Comparing two frequencies

Choose $x\in J\setminus R$ and $w\in W$ of frequency $k-\delta$ in
the original family. Write $N_{x,w}$ for the number of members containing
$x$ but omitting $w$, and define $N_{w,x}$ in reverse. Then
$`N_{x,w}\le N_{w,x}+\delta`$.

Every remainder containing $w$ but omitting $x$ belongs to $C\setminus D$.
Indeed every layer is in $P=D\cup C$, and such a remainder in $D$ would
be high, so adjoining $R$ would give $H$ despite missing $x$. Both
members of $E$ contain $x$. If a qualifying remainder occurs in $A$ or
$B$, its $C$ copy puts it in the corresponding overlap, and it is high
since it meets $W$. Let $q$ count the qualifying remainders and $`q_U,q_V`$
count those also in $U,V$ respectively. Counting labels gives
```math
N_{w,x}\le 2q+q_U+q_V+\alpha+\beta,\qquad q\le\gamma-3.
```

Every cross pair covers $L$, so one of $A,B$ contains $x$ throughout.
Each low member on this side gives at least three copies counted by
$N_{x,w}$, namely its own label, $P$, and at least one of $D,C$.

## Enough members for balancing

We show that $\gamma+v\ge r+2+h$ and $\gamma+u\ge r+2+h$, allowing
$\gamma+u\ge r+1+h$ when $h=2$.

**If $J$ is missing on one side**, no low member of that side belongs
to $D$, since adjoining the unlabelled $J$ to such a member would
place $J$ on that side. Thus its loss list gives at least $h$ low
members of $C\setminus D$ disjoint from the $q$ remainders. On the
side containing $x$ throughout we count at least three copies per low
member, plus the separate $E$ copy of $L$. Thus
```math
3(h+\delta)+1\le N_{x,w}\le 4q+\alpha+\beta+\delta.
```
For $r=5$ we have $\alpha+\beta\le4-h$, yielding $q\ge h$. For
$r\ge6$ we have $\alpha=\beta=0$, yielding $q\ge2$ since $h\ge2$.
In either case $\gamma\ge3+h+q\ge h+5$, enough since both $u,v\ge r-3$.

**Otherwise** $J\in A\cap B\subseteq E$, so $J=L$. All eight copies
of $L$ occur by unions of its $D,C,A,B$ copies. Thus
```math
5+3(h+\delta)\le N_{x,w}\le 3(\gamma-3)+q_U+\alpha+\beta+\delta.
```

* For $r=5$, use $q_U\le\gamma-3$ and $\alpha+\beta\le4-h$ to get
  $4(\gamma-3)\ge4h+1$, hence $v\ge5$ suffices. Also $q_U\le u-2$
  since neither $H$ nor $L$ qualifies. Using $\alpha+\beta\le4-h$
  and $u\ge2$ gives
  ```math
  3(\gamma+u)\ge4h+12+2u\ge4h+16.
  ```
  This gives $\gamma+u\ge11,10,8$ for $h=4,3,2$ respectively.
* For $r\ge6$, $\alpha=\beta=0$ gives
  $3(\gamma+q_U)\ge3h+14$, so $\gamma+q_U\ge h+5$.
  The $q_U$ remainders are disjoint from $A\cap U$ since that
  overlap has no high member other than $H$. Therefore
  $\gamma+u\ge\gamma+q_U+l\ge h+r+2$. Exchanging the roles of
  $U,V$ gives the bound for $\gamma+v$ in the same way.

In $G$ the available original differences after trimming have sizes
```math
|(A\setminus U)\setminus I|=t-u-r\ge\gamma+v-r-2,\qquad
|B\setminus V|=t-v-r\ge\gamma+u-r-2.
```
Both are downsets in their single-marker layers. Each has at least
$h$ members for $h\ge3$, and at least one for $h=2$.

## Bounding the exceptional high members

Let $(X,Y)$ be either ordering of $(A,B)$. We claim that at most
$h-1$ high members of $X$ lie outside **both** $U$ and $V$.

Every such member $S$ belongs to $D\setminus K$ since a $C$ copy
would put it in the corresponding overlap. Any high member $Q$ of
$D\setminus K$ contained in $S$ is outside both $U,V$ by union with
the unlabelled $S$. It is also outside $Y$ since otherwise union
with the $X$ copy of $S$ would put $S$ in $E$, whose only high member
is $H\in U\cap V$. Thus in $G$ the only possible single-marker copy
of $Q$ comes from $X$.

If there were at least $h$ such $S$, order the high members of
$D\setminus K$ with the union of their principal downsets first,
respecting inclusion. Apply the [deletion lemma](BlockDeletion.md#deletion-lemma)
to the first $h$ members. If these have $i$ single-marker copies in
$G$, all on side $X$, balance by deleting $i$ minimal members
successively on the opposite side. Take as many as possible from
its original difference after trimming, untouched by the selected
remainders. Then use any minimal members on that side. The two layers
had equal size before deletion, so this is possible.

The threshold drops by $m=h+i\le2h$. The markers, the points of $W$
and the exterior points stay rare by the lemma, using
$d+l\ge t+l\ge\gamma+v+u-2+l\ge2h$.
A point of $L$ in all chosen remainders loses at least $2h$ copies.
Any other point $y\in L$ has slack at least three in $G$ by the
lemma since $s=1$. When $h\ge4$ we have $z=2$, so the lemma gives
slack at least $l+2\ge h$.

If all $i$ single-marker copies contain $y$, these losses and the
slack suffice. Otherwise some member of $X$ omits $y$, so every
member of $Y$ contains it by cross coverage. Then the balancing
deletions give at least $i$ losses for $h\ge3$, and at least
$\min(i,1)$ losses for $h=2$. Even in the latter case
$3+\min(i,1)\ge2+i$ since $i\le2$. This leaves a smaller
counterexample with the unlabelled $H$, a contradiction.

## Counting low members

Let $`a_0,b_0`$ count **all** low members of $A,B$ respectively.
The proper high members of $A$ in $U$ number $\alpha$. Of those
outside $U$, at most $h-1$ are also outside $V$. The others belong
to $D\setminus K$ and cannot be in $B\cap V$ or among the $q_V$
remainders. These two unavailable groups intersect in at most
$\beta$ members. Applying the same argument on the other side gives
```math
\begin{aligned}
a_0&\ge t-u-h-\alpha-(v-r-q_V+\beta)
    \ge\gamma-1+\delta+q_V,\\
b_0&\ge t-v-h-\beta-(u-l-q_U+\alpha)
    \ge\gamma-4+\delta+q_U,
\end{aligned}
```
using $t\ge\gamma+u+v-2$, $h+\alpha+\beta\le r-1-\delta$ and $l\ge r-3$.

If all of $A$ contains $x$, then
```math
3(\gamma-1+\delta+q_V)\le N_{x,w}\le3(\gamma-3)+q_V+\beta+\delta,
```
which is impossible since $\beta\le2$.
If all of $B$ contains $x$, its $r-1-\beta$ low overlap members supply
extra $V$ copies, and $L$ has an $E$ copy. There is at least one
further copy from $J$, since $J\in D\cap C$ and the three copies
per low member count at most one of those two labels. Hence
```math
3(\gamma-4+\delta+q_U)+r+1-\beta
\le N_{x,w}\le3(\gamma-3)+q_U+\alpha+\delta.
```
This would require $\alpha+\beta\ge r-2+2q_U+2\delta$, impossible
since $r\ge5$ and $\alpha+\beta\le2$. Cross coverage exhausts the
cases. $\square$

The [Lean file](../../lean/Frankl/FifthOverlap.lean) checks the supply
inequalities in the two cases for $J$, the balancing arithmetic and
the final contradiction under the indicated counting hypotheses.
The layer and deletion arguments are written proofs.

## Both remaining cases need a further high overlap copy

**Corollary.** At $r=5$ we also have $z\ge3$. Thus at least one
of the two overlaps contains a high member other than $H$.

Suppose $z=2$. By the theorem $s=2$ or $3$. By (1) and (3) of
[block deletion](BlockDeletion.md#consequences), if $s=2$ then
$l\ge2$ and $h=3$, while if $s=3$ then $h=2$ and $l=1$.
In both cases $h=5-s$, $\delta=0$ and every permitted trim is low.
We have $n\ge h$ by (2), since
$3n\ge h+l+d-2s-2$ and $d\ge l+5+s$.

### A common side for every order

Fix a trim. Order the high members of $D\setminus K$ respecting
inclusion. Delete all copies of the first $h$ in $G$, balancing
as in the [deletion lemma](BlockDeletion.md#deletion-lemma).
Let $i,j$ count these remainders on sides $a,b$ before balancing.
The threshold drops by $m=h+\max(i,j)\le2h$. By minimality some
point $y\in L$ omitted by a chosen remainder violates the new
threshold. Indeed the lemma handles all other points, since
$d+l\ge2h$.

If all of $K$ contains $y$, the lemma gives slack at least
$l+2\ge h+1$ before deletion. Some member of the trim must omit $y$,
since otherwise the two full loss lists, $K$ and $E$ lose
$10+3+2$ occurrences against a threshold drop of eight. Thus every
member of $B$ contains $y$ by cross coverage. If some member of $K$
omits $y$, the lemma gives the same containment and slack at least
five. Hence always $\max(i,j)\ge2$, and **none of the chosen
remainders belongs to $B$**. Even one containing $y$ would lose
at least two copies, sufficient since $h+3\ge2h$.

No initial segment of length $h-1$ can have copies on both sides.
Otherwise delete that shorter segment and balance as before. With
side counts $i',j'\ge1$ the drop is $m'=h-1+\max(i',j')$.
Every point of $W$ loses at least $2(h-1)+i'+j'\ge m'+h$ copies.
Omitted points of $L$ have slack at least $h+1\ge m'$, and all
other points are handled as before. The unlabelled $H$ survives,
contradicting minimality.

Consequently exactly one side has at least two copies among the
first $h$, since that side must already occur among the first $h-1$.
This side is independent of the order. Swapping adjacent incomparable
members either preserves the first $h$ as a set or preserves the first
$h-1$, which already identify the side. To connect any two orders,
move the desired first member to the front across incomparable members
and repeat on the remaining list.

### Two frequency contradictions

Take a proper high member $J'$ of $K$, some $x\in H\setminus J'$
and a critical $w\in W$. Every member of $A,B$ contains $x$ since
adjoining the two copies of $J'$ gives a high overlap member, hence
$H$. Count the $q$ remainders with $w$ but without $x$, and their
$`q_U,q_V`$ copies as above. They are absent from $A,B,E$. Only
the $s-1$ proper high members of $K$ can supply duplicate $D,C$
copies, so
```math
N_{x,w}\le N_{w,x}\le2q+q_U+q_V+s-1.
```

**Side $b$.** Every first $h$ contains at least two members of $V$,
since none belongs to $B$. High members of $D\setminus K$ outside
$V$ form a downset by union with unlabelled members. Ordering them
first bounds their number by $h-2$. Thus
$`q\le(\gamma-3)+(s-1)+(h-2)+q_V=\gamma-1+q_V`$.
Proper high members of $A,B$ lie in $D\setminus K$ since a $C$
copy would put them in their own overlap. At most $v-5-q_V$ of
these in $A$ lie in $V$, excluding the disjoint $B\cap V$ and the
$q_V$ copies. None in $B$ lies in $V$. The low counts therefore obey
```math
a_0\ge t-u-1-(h-2)-(v-5-q_V)\ge\gamma+1+q_V,
\qquad b_0\ge t-v-1-(h-2)\ge\gamma+u-4.
```
Counting three labels per low member of $A$ and the separate $B$
labels gives $`N_{x,w}\ge3a_0+b_0>2\gamma+3q_V+u\ge N_{w,x}`$,
impossible.

**Side $a$.** Now $i\ge2$ and $j\le1$. If $|B\setminus V|\ge h-1$,
take as many balancing deletions as possible from this untouched
downset. At least $\min(i-j,h-1)\ge i-1$ of them contain the
resulting witness $y$, which already has slack at least $h+1$. This contradicts
the drop $h+i$. Hence $\gamma+u-7\le t-v-5\le h-2$.

High members of $D\setminus K$ missing $x$ and outside $U$ form
a downset with no side $a$ copy. It has size at most $h-2$.
Thus $q\le\gamma-1+q_U\le\gamma-1+u-l\le5$,
since $q_U$ excludes $A\cap U$ and $l\ge h-1$. Hence $N_{w,x}\le22$.
But the loss lists have four low members each and share at most
$L$. Their seven or more distinct low remainders contribute at
least three labels each, plus four extra $V$ copies on side $b$
and the $E$ copy of $L$. This gives $N_{x,w}\ge26$, the last
contradiction. $\square$

This leaves $(s,z)=(2,3),(2,4),(3,3)$ at overlap five by (1).
The [next argument](OverlapSix.md) excludes all three pairs.
The [Lean checks](../../lean/Frankl/FifthOverlap.lean) cover the
numerical contradictions. The common-side argument is written.
