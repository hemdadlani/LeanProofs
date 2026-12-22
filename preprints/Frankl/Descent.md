# Three collisions at a rare triple

[Two-collision reduction](OddTraces.md) · [Arithmetic checks](../../lean/Frankl/Descent.lean) · [Frankl overview](../../lean/Frankl/README.md)

Let $F$ be a finite union-closed family with a nonempty member. A counterexample
to Frankl's conjecture would have every point in strictly fewer than half of its
members. A counterexample of minimum cardinality has odd size. Otherwise deleting
an inclusion-minimal member preserves union closure and strict rarity, and some
nonempty member remains. Write the size as $2k+1$ and call frequency $k$ critical.

Fix a triple $`T=\{a,b,c\}\in F`$. A **collision** for $c$ is a pair of members
$`R,R\cup\{c\}`$ with $R\cap T=\varnothing$. Their number is the loss in image
size under adjoining $T$ to all members avoiding $a,b$. Let $H$ be the union
of the members disjoint from $T$.

**Theorem.** In a minimum counterexample, if there are exactly three collisions
for $c$, the only members meeting $T$ in exactly $`\{a,b\}`$ must be
```math
H\cup\{a,b\},\qquad L\cup\{a,b\}\qquad(L\subsetneq H).
```
Both $a,b$ must be critical. A further frequency test on $H\setminus L$ is given
below. The result applies separately to every ordering of a triple. Together
with the [two-collision theorem](OddTraces.md), this gives a lower bound of
four collisions whenever the two specified members do not have this form.

## Counting identities

For each label $\varnothing,a,b,c,ab,ac,bc,abc$ let $D,A,B,C,E,U,V,P$
respectively be the family of remainders after stripping that label from
members with that exact intersection with $T$. Write
```math
K=D\cap C,\quad J=P\setminus(D\cup C),\quad
(d,\gamma,e,u,v,p,\ell,j)=(|D|,|C|,|E|,|U|,|V|,|P|,|K|,|J|).
```
Every layer is contained in $P$ by union with $T$. Write
$`\delta_z=k-\operatorname{occ}_F(z)`$ for each point $z$. Summing the two
marker frequencies gives
```math
2k-\delta_a-\delta_b=2k+1-d-\gamma+e+p,
\qquad p=d+\gamma-\ell+j,
\qquad \ell=e+j+1+\delta_a+\delta_b.
```
In particular $D\cap C$ is nonempty. Permuting the markers shows that $D\cap A$
and $D\cap B$ are also nonempty. Union with $H\in D$ now puts $H$ in all eight
layers, so $e\ge1$ and $\ell\ge2$. No one- or two-point subset of $T$ is a
member. Adjoining such a member would inject members avoiding it into members
containing it, contradicting rarity of its point or the sum of its two
frequencies.

For $t=k-p-e$ we have
```math
|A|+u=t-\delta_a,\qquad |B|+v=t-\delta_b,\qquad
\gamma+u+v\le t+e.
```

## A separate deletion test

For any number of collisions, **if $e=1$ in a minimum counterexample then
$c$ is critical**. Indeed $`E=\{H\}`$, so every $R\in A,S\in B$ satisfies
$R\cup S=H$. For a point $x$ outside $H\cup T$ only $C,U,V,P$ can contribute.
Their total contribution is bounded by
```math
2(\gamma-\ell)+u+v+j\le \gamma+t+1+j-2\ell
= k-d-\ell<k.
```
Choose inclusion-minimal remainders in $A$ and $B$ and delete their two
labelled members. A union producing either would require an operand with the
same label and a contained remainder, so closure survives. Every point of
$`H\cup\{a,b\}`$ loses at least one occurrence. If $c$ were also below critical
frequency, the remaining $2k-1$ members, including $T$, would give a smaller
counterexample.

## Balancing after erasing $c$

Now assume $\ell=3$, so $`e+j+\delta_a+\delta_b=2`$. Define
```math
r_a=|A\cap U|,\qquad r_b=|B\cap V|,\qquad
r=\max(r_a+\delta_a,r_b+\delta_b).
```
Erase $c$ and merge duplicates. The four remaining layers are
$D\cup C,A\cup U,B\cup V,P$. Reduce each single-marker layer to size $t-r$.
For example, on side $a$ delete $`r-r_a-\delta_a`$ remainders from $A\setminus U$.
If this number is positive, then $`r=r_b+\delta_b`$ and
```math
t-u\ge\gamma+v-e\ge 1+r_b\ge r,
```
which suffices. The set $A\setminus U$ is a downset in $A\cup U$, since a
remainder in $A$ containing one in $U$ belongs to $U$ by union. Delete an
initial segment of an inclusion-respecting ordering of this downset. Closure
survives by the same operand argument as in the deletion test. Do likewise
on side $b$.

Delete the double-marker member $`\{a,b\}`$. It cannot be produced by the
remaining members since neither singleton is in the projection. If $j=1$,
we need to delete a second double-marker member.

**Extra deletion when $j=1$.** Here $e=1$ and $`\delta_a=\delta_b=0`$.
Since $`A\cap B=\{H\}`$ and $A\cup B\subseteq P$,
```math
t+\gamma-1\le 2t-u-v=|A|+|B|\le p+1=d+\gamma-1.
```
Thus $u+v\le d+1-\gamma\le d-2$. There exists an inclusion-minimal
nonempty $Q$ of $P$ absent from at least one of $A\cup U,B\cup V$.
Otherwise every such $Q$ belongs to $U\cup V$ because $`A\cap B=\{H\}`$
and $H\in U$. Each nonempty $R\in D$ contains such a $Q$, so union with
the unlabelled $R$ puts $R$ in $U\cup V$. This would force $u+v\ge d-1$.
Delete $`Q\cup\{a,b\}`$. To produce it from remaining members, each operand
carrying a marker would need remainder $Q$ by minimality and absence of
empty marked remainders. Both single-marker copies would be needed.

The resulting family $G$ has layer sizes $p-j,t-r,t-r,p-j-1$. Its size is
$2k'+1$ where
```math
k'=p-j+t-r-1=d+\gamma+t-r-4=k-(e+j+r+1).
```
Both markers occur $k'$ times. The nonempty $H$ survives in the unlabelled
layer, so minimality requires some other point to occur more than $k'$ times.

## Which points can gain a majority?

In going from $F$ to $G$, the losses on the single-marker sides are lists
$`M_a\subseteq A,M_b\subseteq B`$. They consist of the collisions $A\cap U$,
$B\cap V$ and the respective discarded initial segments. They have sizes
$`r-\delta_a,r-\delta_b`$ and each contains $H$. The unlabelled and
double-marker collisions lose one copy of each member of $K$ and $E$
respectively. Additional deletions can only decrease frequencies.

If $x\in H$ belongs to every member of $E$, every cross pair in
$`M_a\times M_b`$ covers $x$. Thus one whole list contains $x$ and the other
contributes at least once. Counting $H\in K$ too gives losses at least
```math
1+e+r-\max(\delta_a,\delta_b)+1\ge e+j+r+1=k-k'.
```
Here $`j+\delta_a+\delta_b\le1`$. Such a point stays rare.

If every member of $E$ is contained in $H$, then so are all remainders
in $A,B$, by taking unions with $H$ on the opposite side. For $x$ outside
$H\cup T$, at most $\gamma-3$ unlabelled and $\gamma-3+j$ double-marker
remainders contain $x$. Hence
```math
\operatorname{occ}_G(x)\le 2(\gamma-3)+j+u+v-r_a-r_b
\le\gamma+t+e+j-6-r_a-r_b\le k',
```
since $e+j\le2$, $`r\le r_a+r_b`$ and $d\ge3$. This settles $e=1$.

If $e=2$, write $`E=\{H,L\}`$. Closure makes these two sets comparable,
and $`j=\delta_a=\delta_b=0`$. Suppose first that $H\subsetneq L$. We
already controlled every $x\in H$. Exchange $a,b$ so $r_b=r$. Since
$P=D\cup C$ and $A\cap C\subseteq U$, we have $A\setminus U\subseteq D\setminus C$.
Likewise $B\setminus V\subseteq D\setminus C$. Thus
```math
d-3\ge |A\setminus U|=t-u-r_a\ge\gamma+r-2-r_a.
```
For $x$ outside $H\cup T$, all single-marker occurrences come from $U,V$.
At least $r_a-(\gamma-3)$ of the members of $A\cap U$ lie in $D$ and omit
$x$. Consequently
```math
\operatorname{occ}_G(x)\le 2(\gamma-3)+u+v-r_a+(\gamma-3)
\le 2\gamma+t-7-r_a\le k',
```
using $d\ge\gamma+1+r-r_a$. This excludes $H\subsetneq L$ and proves
the theorem.

## The remaining case

Let $L\subsetneq H$ and $W=H\setminus L$. Only points of $W$ can have
frequency above $k'$ in $G$. Every remainder in $D,A,B$ either contains
all of $W$ or misses it entirely, since union with the $ab$ copy of $L$
has remainder in $`\{H,L\}`$. For a family $S$ write
$`s(S)=|\{R\in S: W\subseteq R\}|`$. The exact loss at each $x\in W$ is
```math
1+s(K)+s(M_a)+s(M_b).
```
Indeed $H$ is the only double-marker collision containing $x$ and the
only other double-marker deletion has empty remainder. Since $k-k'=r+3$,
minimality forces
```math
\min_{x\in W}\delta_x+s(K)+s(M_a)+s(M_b)\le r+1.
```
This test must hold for **every** allowed choice of initial segments. In
particular $r\ge2$, since each of the three lists contains $H$.

### A second descent excludes $r=2$

We can in fact force **$r\ge3$**. Suppose $r=2$. The test gives
$`s(K)=s(M_a)=s(M_b)=1`$, so each point of $W$ occurs at most $k'+1$
times in $G$. The two members of $K$ inside $L$ are comparable since
their union lies in $K$ inside $L$. Denote the smaller by $R$.
Every $x\in R$ has frequency at most $k'-2$ in $G$. Indeed, all three
members of $K$ contain $x$, improving the cross-pair bound by two.
The same $k'-2$ bound holds outside $H\cup T$ by the exterior estimate
above, since $`d-r+r_a+r_b\ge3`$.

There must be a member of $D\setminus K$ containing $W$. Otherwise
only $H$ in $D$ meets $W$. Since $P=D\cup C$, for $x\in W$ at most
$1+\gamma-3$ members of $P$ contain $x$. Also $A\setminus U$ and
$B\setminus V$ are contained in $D\setminus K$. Hence
```math
\operatorname{occ}_G(x)\le 2(\gamma-2)+u+v\le\gamma+t-2\le k'.
```
Here $d\ge4$ follows from $`d-3\ge t-u-r_a\ge\gamma+r-2-r_a\ge1`$
after orienting the markers so $r_b=r$. This would leave $G$ a
counterexample.

Choose an inclusion-minimal $Q\in D\setminus K$ containing $W$. Any
member of $P$ contained in $Q$ lies in $D\setminus K$, since a member
of $C$ below $Q$ would put $Q$ in $C$ by union. Thus every proper
subremainder in $P$ misses $W$. Moreover $Q\cup R\in K$ contains $W$,
so $Q\cup R=H$ and $H\setminus R\subseteq Q$.

Delete **all** members of $G$ with remainder $Q$. This preserves closure
because two proper subremainders of $Q$ cannot cover $W$. There are
two, three or four such members, always including the unlabelled and
double-marker copies. If there are three, also delete an inclusion-minimal
member of the opposite single-marker layer. That layer still contains
its copy of $H$, and the minimal-member argument again preserves closure.

In total we deleted $2m$ members for $m=1$ or $2$, with exactly $m$
occurrences of each marker. Every point of $H\setminus R$, including
$W$, lost at least $m+1$ occurrences. Every other non-marker point
was already at frequency at most $k'-2$. The unlabelled $H$ survives
because $Q\notin K$. We have produced a smaller counterexample, a
contradiction.

The [follow-up argument](BlockDeletion.md) excludes $r=3$ by deleting
several remainders. The [last case at overlap four](ExcessThree.md)
is also excluded. The [overlap-five analysis](OverlapSix.md) raises
the lower bound to six.

The [Lean file](../../lean/Frankl/Descent.lean) checks the numerical
implications under their stated hypotheses. The constructions and their
set-theoretic justifications are written proofs. No priority claim or
proof of Frankl's conjecture is intended.
