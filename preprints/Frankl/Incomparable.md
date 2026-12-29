# Two high collisions and excess two require overlap at least nine

**Theorem.** Under the [three-collision hypotheses](BlockDeletion.md),
if $s=h=2$ for a permitted trim, then $z\ge7$ and $r\ge9$.
Together with [excess one](UniformExcess.md), this means that when
$s=2$ and $r\le8$, every permitted trim has $h\ge3$.

Use the [common layer](CommonLayer.md) and its notation. Denote the
overlap sizes by $`l_X,l_Y`$, and their high counts by $a,b$ respectively.
Thus $a+b=z$ and $a+b+\delta+2\le r$ by (1) of block deletion.
Each loss list contains at least three low members since the other
list has at least one high copy and the total high count is at most
$r-2$.

## Choosing a point

The low members of either side form a union-closed family since they
are disjoint from $W$. Remove their common intersection from every
member. This preserves distinctness and union closure and leaves a
nonempty member. The family is smaller than the original counterexample.
By minimality some point $p$ occurs in at least half its members.
This point lies in $L$ and is omitted by some low member of that side.
Every member of the opposite side contains $p$ by cross coverage.

Choose $w\in W$ of original frequency $k-\delta$. Write $N$ for the
number of original members containing $w$ without $p$, and $N'$ for
the reverse count. Then $N'\le N+\delta$.

## Empty remaining difference on Y

Suppose $t-u_Y=r$. Then $\gamma+u_X\le r+2$, so $`l_X\le u_X\lt r`$
and $l_Y=r$. All of $Y$ is its overlap. The trim on $X$ is low,
since a high trimmed member would belong to $\mathcal Q$ but be
absent from the common projected layer. Thus at least $r-a$ low
members occur on $X$.

Choose $p$ using the $r-b$ low members of $Y$. Each low member of
$X$ contributes its own label, $P$ and at least one of $D,C$.
Each low hit on $Y$ contributes those three labels and its partner.
Only $L$ can be shared, duplicating at most the two chosen labels
from $P$ and $D,C$. Add the $E$ copy of $L$. Hence
```math
N'\ge3(r-a)+2(r-b)-1.
```

Every remainder counted by $N$ lies in $C\setminus D$ or in $U_X$
outside the $X$ overlap. Indeed a qualifying member of $D$ is high
and cannot be $H$. Even $J$ belongs to the common projected layer
by union with a minimal member of $\mathcal Q$ contained in $J$.
All of $X$ contains $p$. Thus there are at most
$`\gamma-3+u_X-l_X`$ qualifying remainders. Count $P$, one of $D,C$
and possibly $U_Y$ per remainder, one extra for $J$, at most
$`u_X-l_X`$ for $U_X$ and at most $b-1$ for $Y$. Neither $E$ copy
qualifies. This gives
```math
N\le3(\gamma-3+u_X-l_X)+u_X-l_X+b.
```
Subtracting the bounds gives $0\ge N'-N-\delta\ge5+4l_X-2z$,
so $z\ge7$.

## Nonempty remaining difference on Y

Now suppose $`t-u_Y>r`$. Choose $p$ using the low members of $X$.
Let $`A_0,B_0`$ count low members of $X,Y$, and $q$ count copies
in $U_X$ outside $X$ containing $w$ without $p$. By the
[common layer result](CommonLayer.md#when-an-original-difference-survives),
all of $\mathcal Q$ lies in $U_X$. The same holds for $J$ by union.
Also $J\in Y$ and $J\notin X$ since $X\cap Y\subseteq E$.
Thus $J$ contains $p$ and uses a slot outside the $X$ overlap
distinct from the $q$ copies.

Every high member of $X$ lies in its overlap. Every high member
of $Y$ outside its overlap lies in $\mathcal Q$, so uses a slot
of $U_X$ outside $X$ distinct from $J$ and the $q$ copies.
Consequently
```math
A_0=t-u_X-a\ge\gamma+u_Y-2-a,\qquad
B_0\ge t-u_Y-b-(u_X-l_X-q-1)\ge\gamma+l_X+q-1-b.
```
Count three labels per low member of $Y$ and per low hit of $X$,
allowing a loss of three for a shared $L$, then add its $E$ copy.
This gives $`N'\ge3B_0+3A_0/2-2`$.

Remainders counted by $N$ lie in $C\setminus D$ or in $\mathcal Q$
since $J,H$ contain $p$. There are at most $\gamma-3+q+a-1$,
allowing all proper high overlap members on $X$. Each gives two
base labels from $P,D,C$. Allow $q+a-1$ partner copies on side $X$,
$a-1$ original copies there, and $`u_Y-l_Y`$ partner copies on side
$Y$. Neither $Y$ nor $E$ contributes. Hence
```math
N\le2\gamma-6+3q+4(a-1)+u_Y-l_Y.
```
Combining gives
```math
0\ge 2(N'-N-\delta)\ge
5\gamma+u_Y+6l_X+2l_Y+4-11a-6b-2\delta.
```
Using $\gamma\ge3$, $`u_Y\ge l_Y`$ and $\delta\le r-2-a-b$ gives
a lower bound $`23+6l_X+3l_Y-2r-9a-4b`$. If $r=l_Y$, this is at
least $23-3z$ since $l_X\ge a$ and $l_Y\ge b$. If $r=l_X$ it is
at least $23-5a-b$. For $z\le6$ both are positive since $b\ge2$
from $J,H$ in the $Y$ overlap. Thus $z\ge7$.
This proves the theorem. $\square$

[Lean](../../lean/Frankl/CommonLayer.lean) checks both arithmetic conclusions from the stated counts.
The family reductions and counts are written arguments.
