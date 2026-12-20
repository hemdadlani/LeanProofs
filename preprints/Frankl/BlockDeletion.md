# Deleting several high remainders at once

[Three-collision descent](Descent.md) · [Lean arithmetic](../../lean/Frankl/BlockDeletion.lean)

## Result and hypotheses

Let $F$ be a minimum-cardinality counterexample to Frankl's conjecture.
Thus $F$ is finite, union-closed, has a nonempty member, and each point
occurs in at most $k$ of its $2k+1$ members. Fix a triple $`T=\{a,b,c\}\in F`$.
Write $D,A,B,C,E,U,V,P$ for the remainder families obtained by stripping
off the exact intersections $\varnothing,a,b,c,ab,ac,bc,abc$ with $T$,
respectively. Assume $K=D\cap C$ has size three.

By [the earlier descent](Descent.md), writing $H=\bigcup D$, we have
$`E=\{H,L\}`$ with $L\subsetneq H$. Put $W=H\setminus L$. Call a remainder
**high** if it contains $W$, and write $s(S)$ for the number of high
remainders in a family $S$. In $D,A,B$ every remainder is contained in
$H$ and either high or disjoint from $W$. Exchange $a,b$ to arrange
```math
l=|A\cap U|\le r=|B\cap V|.
```
The earlier argument gives $r\ge3$.

**Theorem.** In a minimum counterexample, three collisions for $c$
force $\max(|A\cap U|,|B\cap V|)\ge4$. This applies separately to
each ordering of any triple.

The proof gives a bound for arbitrary $r$. The key is that a whole
initial segment of high remainders can be removed from the projected
family with control of the losses at the other points.

## Inputs from the first descent

Set $d=|D|,\gamma=|C|,p=|P|,u=|U|,v=|V|,t=k-p-2$. We use the identities
and construction in [the previous proof](Descent.md#balancing-after-erasing-c).
In particular $H$ belongs to all eight layers, $P=D\cup C$ contains
every layer, $p=d+\gamma-3$, and
```math
|A|+u=|B|+v=t,\qquad \gamma+u+v\le t+2.
```
Every cross pair from $A,B$ covers $L$, and $A\cap B\subseteq E$.

Project away $c$, delete the member $`\{a,b\}`$, and discard the $a$ copies
of an arbitrary initial segment $I$ of length $r-l$ in an inclusion-respecting
order of $A\setminus U$. The resulting union-closed family $G$ has layers
```math
P,\quad (A\cup U)\setminus I,\quad B\cup V,\quad P\setminus\{\varnothing\}.
```
Both single-marker layers have size $t-r$. Each marker occurs exactly
$k'=d+\gamma+t-r-4=k-r-3$ times among the $2k'+1$ members.
The lists of lost remainders, with multiplicity across lists, are
$`K,E,M_a=(A\cap U)\cup I,M_b=B\cap V`$ and one empty remainder.
Only a point of $W$ can exceed $k'$ occurrences, and at least one must
do so by minimality. Set
```math
s=s(K),\quad z=s(A\cap U)+s(B\cap V),\quad
\delta=\min_{x\in W}(k-\operatorname{occ}_F(x)).
```
The largest excess in $G$ is exactly
```math
h=\max_{x\in W}\operatorname{occ}_G(x)-k'
  =r+2-s-z-s(I)-\delta\ge1. \tag{1}
```

## How many high remainders are available?

Let $n=s(D\setminus K)$. We have
```math
d\ge t\ge \gamma+l+r-2\ge1+l+r.
```
Indeed $P$ contains $A\cup B$ and the empty remainder, absent from
both as neither singleton belongs to $F$. Thus
$p\ge2t-u-v-1\ge t+\gamma-3$.
When $z=2$, the $s-1$ high members of $K$ other than $H$ are also
outside $A\cup B$, since $A\cap C\subseteq U$ and $B\cap C\subseteq V$.
Hence $d\ge l+r+s$ in this case.

For $x\in W$, the two layers coming from $P$ contribute at most
$2(n+\gamma-3+s)$ occurrences. In the other two layers the parts
$A\setminus U,B\setminus V$ lie in $D\setminus K$, and cannot share
a high remainder there since their intersection is contained in $E$.
They therefore supply at most $n$ occurrences together. Among $U,V$
at least $l+r-z$ copies omit $x$, by the low members of the collision
lists. Subtracting $k'$ and using the bound on $u+v$ gives
```math
h\le 3n+2s+z-d-l. \tag{2}
```

## Deletion lemma

If $n\ge h$, take the first $h$ high members of $D\setminus K$ in an
inclusion-respecting order. Delete every copy of these remainders in $G$.
Closure survives. For a chosen $Q$, every member of $P$ contained in
$Q$ lies in $D\setminus K$, since union of a contained $C$ remainder
with $Q\in D$ would put $Q$ in $C$. All surviving subremainders therefore
miss $W$, so their union cannot be $Q$.

This deletes $h$ unlabelled and $h$ double-marker members. If the
single-marker layers lost $i,j$ members, equalize the losses to
$b=\max(i,j)$ by deleting inclusion-minimal members in the larger
remaining layer successively. Each deletion preserves closure since
a union with a single marker requires a single-marker operand on that
side. Thus we delete $2m$ members altogether with $m=h+b\le2h$,
including $m$ occurrences of each marker. Each point of $W$ loses at
least $2h+i+j\ge m+h$ occurrences. The unlabelled $H$ survives.

Every point outside $H\cup T$ had frequency at most
$2(\gamma-3)+u+v-l-r\le k'-d-l$ in $G$, since the two overlaps
are inside $H$. For a point $x\in L$ contained in all chosen remainders,
at least $2h$ occurrences are deleted, enough to keep it rare.
For $x\in L$ omitted by a chosen $Q$, let $q$ count its occurrences in
$K$. The two lists $`M_a,M_b`$ together cover $x$ at least $r+1$ times
by the cross-pair property and the two copies of $H$. Both members
of $E$ contain $x$. Consequently $x$ has at least $q$ units of slack
below $k'$ in $G$.

* If $s=1$, then $q=3$. Indeed for each low $R\in K$ we have
  $Q\cup R\in K$ high, hence equal to $H$.
* If $z=2$, every member of $A\cap U$ and $B\cap V$ contains $x$.
  Adjoining $Q$ to any such member gives a high member in the same
  overlap, necessarily $H$. Thus slack is at least $q+l-1$.
  If $`q<3`$, choose $R\in K$ omitting $x$. Adjoining $R$ to any member
  of $A$ gives a member of $A\cap U$ by using its $D$ and $C$ copies
  separately. Thus every member of $A$ contains $x$, and likewise
  every member of $B$. The slack is then at least $q+r-1\ge r$.

## Consequences

If $s=1$ and $h=1$, (1) gives $z\le r$ and (2) forces $n\ge1$.
The deletion lemma with $m\le2$ now gives a smaller counterexample.
Thus $s=1$ requires $h\ge2$.

For **any** $r$ with $z=2$, we claim
```math
2h>l+2\quad\text{or}\quad (s>1\text{ and }2h>r). \tag{3}
```
Otherwise $2h\le l+2$. Equations (1) and (2) give
$h\le r-s$ and $3n\ge h+l+d-2s-2\ge 2h+2l-2$.
For $l\ge2$ this implies $n\ge h$, since $h\le(l+2)/2\le2l-2$.
For $l=1$ we have $h=1$ and $3n\ge2$, also sufficient.
The deletion lemma now keeps all points rare. Indeed $m\le l+2\le d+l$.
For omitted points in $L$ with $q=3$ the slack is at least $l+2$,
and $`q<3`$ requires $`s>1`$, giving slack at least $r\ge m$.
This contradicts minimality and proves (3).

Finally take $r=3$. Then $h\le 5-s-z$, with $s\ge1$ and $z\ge2$.
If $`s>1`$ then $h=1,z=2$, contradicting (3). If $s=1$ then
$h\ge2$, forcing $h=2,z=2,s(I)=\delta=0$. Equation (3) gives $l=1$.
Thus $`A\cap U=\{H\}`$. But $I$ contains two low members and $K$ contains
two low members. Choose $Q\in I$ and a low $R\in K$. Since $R$ has
both a $D$ and a $C$ copy, $Q\cup R$ lies in $A\cap U$. It misses
the nonempty block $W$, contradicting $Q\cup R=H$. This proves the
theorem.

## Restrictions at the next overlap

**Corollary.** For any $r$, if $`s<3`$ then $l\ge2$. At $r=4$ we have
$l\ge2$ unconditionally, and the only possible triples $(s,z,h)$ are
```math
(1,2,3),\qquad (1,3,2),\qquad (2,3,1).
```
At least one point of $W$ occurs exactly $k$ times in $F$, and every
allowed $I$ consists entirely of low remainders.

**Proof.** If $`s<3`$, choose a low $R\in K$. When $l=1$, the same
union argument with $R$ forces every member of $A$ to be high, as
$`A\cap U=\{H\}`$. Then $s(I)=r-1$ and (1) gives $h\le0$, impossible.

Now take $r=4$. If $s=3$, (1) forces $z=2,h=1$, contrary to (3).
Thus $l\ge2$. For $z=2$, (3) now forces $`2h>4`$, so (1) gives
$h=3,s=1$. For $z\ge3$, we have $s+z+h\le6$ and $s=1$ requires
$h\ge2$. These leave exactly the other two listed possibilities.
Each triple sums to six, so (1) gives $\delta=s(I)=0$ for every
allowed choice of $I$. $\square$

### A forced chain when the excess is one

Suppose $r=4$ and $(s,z,h)=(2,3,1)$. Write $`K=\{R,J,H\}`$ with $R$
low and $J$ high. Then $R\subsetneq J\subsetneq H$. Moreover, every
inclusion-minimal high $Q$ in $D\setminus K$ satisfies $Q\subsetneq J$
and occurs in at least one single-marker layer of $G$.

Indeed, (2) gives $3n\ge d+l-6\ge3$, so such a $Q$ exists. Apply the
deletion lemma with this $Q$ first. We have $m\le2$, and the new family
cannot be a smaller counterexample. The markers, the points of $W$,
the exterior points and the points of $L\cap Q$ all stay rare by the
lemma. Thus some $x\in L\setminus Q$ must have slack strictly below
$m$ in $G$. Its slack is at least $q$, the number of members of $K$
containing it, and $q\ge1$ since $x\in H$. Hence $m=2$ and $q=1$.
The former forces at least one single-marker copy of $Q$. The latter
means both $R$ and $J$ omit $x$. Now $Q\cup J$ and $R\cup J$ are
high members of $K$ omitting $x$, so both equal $J$. The inclusions
are strict since $Q\notin K$ and the three members of $K$ are distinct.

### Which side carries the minimal high remainders?

In the same case, after interchanging the sides if their overlaps
have equal size, every minimal high $Q$ above lies in $V\setminus B$.
Moreover $B\cap V$ has three low members in $C\setminus D$, so
$\gamma\ge6$.

To see this, fix any such $Q$. If it occurs in just one single-marker
layer, make the balancing deletion on the other side by choosing
a minimal remainder from $(A\setminus U)\setminus I$ or $B\setminus V$,
respectively, whenever possible. These differences are downsets
in their single-marker layers by union closure. If the relevant
difference is empty, use any minimal remainder.

Take the resulting witness $x$ above. Its slack is exactly one, and
it cannot occur in any deleted copy. Since $q=1$, equality in the
cross-pair estimate forces one loss list to contain $x$ only at $H$
and the other to contain it throughout. Call these the first and
second sides. Every member of the second original single-marker
family contains $x$ by the cross-pair property. On the first side
there is an overlap member other than $H$ since $l\ge2$. It omits
$x$, so adjoining $J\in D$ produces a high overlap member omitting
$x$. Thus the first side carries the unique proper high overlap
member, independently of the choice of $Q$ or balancing deletion.

All low members of $D$ lie in $R$, since adjoining $R$ gives a low
member of $K$. They therefore omit $x$. The trimming list $I$ consists
of low members of $D$, so the second side cannot be side $a$ unless
$I$ is empty. We may therefore label the second side $b$, exchanging
equal sides if needed. The three proper members of $B\cap V$ are
low and contain $x$, so they lie in $P\setminus D=C\setminus D$.
This gives $\gamma\ge6$, hence
```math
|B\setminus V|=t-v-r\ge\gamma+u-2-r\ge2.
```
Thus if $Q$ had no $b$ copy, our balancing deletion would have removed a member
of $B$ containing $x$, a contradiction. Since $Q$ omits $x$, it lies
in $V\setminus B$, as claimed.

At overlap four, [excess one](ChainClosure.md) and [excess two](ExcessTwo.md)
are now excluded. [Excess three](ExcessThree.md) requires a strict chain.
This case and larger overlaps remain open here.
The linked Lean file checks the arithmetic through the three parameter
triples. The forced chain, the choice of side, the deletion construction
and the earlier descent rely on written arguments. No claim of priority is made.
