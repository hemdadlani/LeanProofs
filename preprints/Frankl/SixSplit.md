# Four high overlap copies at overlap six

[Excess one](UniformExcess.md) · [Block deletion](BlockDeletion.md)

**Proposition.** In the three-collision setting of a minimum
counterexample, $(r,s,z)=(6,3,4)$ is impossible.

Suppose otherwise. By (1) of [block deletion](BlockDeletion.md#inputs-from-the-first-descent),
$h=1$, the trim is low and $\delta=0$. In particular there is a
critical $w\in W$. Also $d\ge t=|B|+v\ge12$ since $|B\cap V|=6$.
Thus (2) gives $`3n\ge d+l-9>0`$.

Use the [excess-one witness](UniformExcess.md) for each minimal
high member $Q$ of $D\setminus K$. Write $R\subsetneq J\subsetneq H$
for the chain in $K$. The critical witness $x$ belongs to none of
$Q,R,J$. Name the sides $X,Y$ so that $x$
occurs only at $H$ in the $X$ loss list and throughout $Y$. Write
$`U_X,U_Y`$ for the partners, $`u_X,u_Y`$ for their sizes and $`l_X,l_Y`$
for the overlap sizes. At least one proper high overlap member on
side $X$ contains $J$.

Whenever $`e_Y=t-u_Y-6>0`$, the witness forces $Q\in U_Y$.
Indeed, $e_Y$ counts the remaining members of $Y\setminus U_Y$ after
trimming. If $Q$ had no copy on that side, a preferred balancing
deletion there would contain $x$. Since $Q$ omits $x$, its copy
cannot come from $Y$.

There are two high overlap copies besides the two copies of $H$.
Write $N_{p,w}$ for the number of original members containing $p$
but missing $w$, and similarly in reverse. For $p\in L$ we have
$`N_{p,w}\le N_{w,p}`$. Let $a,b$ count all low members of $X,Y$.

## Both proper copies on the same side

Here $X$ is fixed, $l_X\ge3$, and only $H$ is high in $Y$.
Indeed if $`e_Y>0`$, every high member of $D\setminus K$ lies in $U_Y$
by the preceding witness argument and union with unlabelled supersets.
If $e_Y=0$, every member of $Y$ outside its overlap is in the low trim.
In either case a proper high member of $Y$ is impossible, since
$Y\setminus U_Y\subseteq D\setminus K$.

Choose a low $S\in Y$ other than $L$, possible since
$|Y|\ge\gamma+u_X-2\ge4$, and choose $p\in L\setminus S$.
Every member of $X$ contains $p$ by cross coverage. Every high
member of $D$ also contains $p$ by union with $S$, which must give
$H$. Hence remainders containing $w$ without $p$ lie in $C\setminus D$
and have labels only in $`C,P,U_X,U_Y`$. If $q_Y$ counts those in
$U_Y$, then
```math
3a+l_X-2\le N_{p,w}\le N_{w,p}\le3(\gamma-3)+q_Y.
```
Each low member of $X$ supplies its own copy, $P$ and at least one
of $D,C$, with $l_X-3$ extra overlap copies and the $E$ copy of $L$.

If $e_Y=0$, then $\gamma+u_X\le8$, so $N_{w,p}\le4(\gamma-3)\le8$,
whereas $a\ge3$ from the loss list alone. If $`e_Y>0`$, every high
member of $X$ outside its overlap belongs to $U_Y$. None lies in
$Y\cap U_Y$ or among the $q_Y$ copies. The two exclusions are
disjoint, so
```math
a\ge t-u_X-3-(u_Y-l_Y-q_Y)\ge\gamma+l_Y-5+q_Y.
```
The resulting lower bound exceeds the upper by at least
$`3l_Y+l_X-8+2q_Y>0`$ since $`\max(l_X,l_Y)=6`$.

## One proper copy on each side

Fix $p\in J\setminus R$. For each orientation arising from a witness,
every member of $X$ contains $p$, since adjoining $R$ produces either
$H$ or the unique proper high overlap member containing $J$.
Any member of $D$ missing $p$ is contained in $R$ by union with $R$,
so it misses $x$ too.

Each of the five members of the $X$ loss list other than $H$ supplies
at least three occurrences of $p$ without $x$. As $x$ is critical
we need at least fifteen occurrences of $x$ without $p$. These are in
$C\setminus D$ with labels among $`C,P,Y,U_X,U_Y`$, and no $U_X$ copy
is in the $X$ overlap. Thus
```math
15\le5(\gamma-3),\qquad 15\le4(\gamma-3)+u_X-l_X.
```
Hence $\gamma\ge6$. If $e_Y=0$ then $\gamma+u_X\le8$, forcing
$\gamma=6$ and $`u_X=l_X=2`$, contrary to the second inequality.
Consequently every high member of $D\setminus K$ lies in
$U\cup V$, even if the orientation varies.

Now fix one orientation. Let $q$ count remainders containing $w$
without $p$ and $`q_X,q_Y`$ count those in the partners. Only $R$
qualifies in $K$, so $`q\le\gamma-2+q_X+q_Y`$. Every member of $Y$
missing $p$ is outside $D$ since it contains $x$. Thus it belongs
to its own overlap, with at most one such high member and at most
$l_Y-2$ such low members. Counting $P$ and $D\cup C$, the duplicate
at $R$, both partners and the possible extra high $Y$ copy gives
```math
N_{w,p}\le2q+2+q_X+q_Y\le2\gamma-2+3(q_X+q_Y).
```

Every high member of either side outside its own overlap lies in
$D\setminus K$, hence in the opposite partner. It cannot belong to
the opposite overlap by cross coverage and $X\cap Y\subseteq E$.
It cannot be among the counted $q$ remainders either, since those
on side $Y$ lie in its overlap. The $q_Y$ copies intersect the $Y$
overlap at most once and the $q_X$ copies avoid the $X$ overlap.
Therefore
```math
\begin{aligned}
a&\ge t-u_X-2-(u_Y-l_Y-q_Y+1)\ge\gamma+l_Y-5+q_Y,\\
b&\ge t-u_Y-2-(u_X-l_X-q_X)\ge\gamma+l_X-4+q_X.
\end{aligned}
```
The two low families share at most $L$. Counting three copies per
distinct low remainder containing $p$ and the $E$ copy of $L$ gives
```math
N_{p,w}\ge3(a+b-(l_Y-2)-1)+1
\ge6\gamma+3l_X-23+3(q_X+q_Y).
```
This contradicts the upper bound since $`4\gamma+3l_X>21`$.
The proof is written and uses the earlier deletion lemma. $\square$
