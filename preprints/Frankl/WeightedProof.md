# A third high overlap and multiple lifts

[Earlier bound](TraceRestriction.md) · [Extra copies](Blockers.md#counting-the-extra-copies) · [Lean](../../lean/Frankl/WeightedProof.lean)

Use the [three-collision hypotheses](Blockers.md#statement) in a
minimum-cardinality counterexample. Fix a permitted trim with two high
collisions and excess two. Write $d_0$ for the number of high members
of $Y\cap U_Y$ in $D$ other than $H,J$.

**Theorem.** For every overlap size we have $d_0\ge1$ and
```math
r\ge193.
```
The proof uses the weighted frequency argument on a larger trace family.
It leaves the proposed inequality on the original traces open.
A [second frequency comparison](Dominance.md) uses the lift estimates
below to improve the overlap bound to 3240.

## Lifts of a trace

Put $I_0=\bigcap X$, $S=L\setminus I_0$. Thus $M\subseteq I_0\subseteq L$
and all of $Y$ contains $S$. The low members of $X$ and the high members
of $X$ each project injectively to $S$. Write $\mathcal A,\mathcal T$
for their respective images, of sizes $A,a$. Here projection means
intersection with $S$ and both families contain $S$.

Consider the high remainders
```math
\mathcal R=\lbrace Q\in D\cap U_Y: W\subseteq Q\rbrace.
```
For $s\subseteq S$ let $n_s$ count its lifts in $\mathcal R$,
the members projecting to $s$. We claim
```math
n_s\le 1+2^{d_0}. \qquad (1)
```

First, every point $v\in I_0\setminus M$ is missed by some member
of $Y\cap D$. Suppose otherwise. As in the
[trace count](TraceCredit.md#counting-copies) choose a peak $w$,
write $N,N'$ for the counts of $w$ without $v$ and $v$ without $w$
and let $q$ count $U_X$ copies outside $X$ containing $w$ without $v$.
Write $B$ for the low count of $Y$. We have
```math
\begin{aligned}
B&\ge\gamma+r+q-1-b,\\
N&\le 2\gamma-6+3q+u_Y+b,\\
N'&\ge3A+3(B-\gamma+3)-2.
\end{aligned}
```
Indeed, the high members of $Y$ outside its overlap lie in $D$
and occupy $U_X$ slots outside $X$, distinct from $J$ and the $q$
slots since they and $J$ contain $v$. This gives the first line using
$|Y|\ge\gamma+u_X-2$. Neither $H$ nor $J$ contributes to $N$.
Qualifying remainders are in $C\setminus D$ or high in $D$ and
then among the $q$, since all high members of $D$ lie in $U_X$.
Count two base labels each, the $q$ copies, at most $u_Y$ partner
copies and at most $b$ from $Y$. For $N'$ count three labels per
low $X$ member and per low $Y$ member in $D$, losing at most two
labels at $L$. Using $u_Y\le A+a-\gamma+2$ and
$\delta\le r-a-b-2$ gives
```math
0\ge N'-N-\delta\ge2A+2r+10-3b-\gamma>0
```
by the [supply bound](Blockers.md#setup-and-supply)
$A\ge2\gamma+2(r-a)+2l_Y-1-b$. This proves the claim about $v$.

Every $Q\in\mathcal R$ contains all of $M$ or misses it entirely,
since $Q\cup J$ belongs to $K$. For every $Y_0\in Y\cap D$ the union
$Q\cup Y_0$ is high in $Y\cap U_Y\cap D$ by the $D,U_Y$ copies
of $Q$. If $Q$ contains $M$, this union must be $H$ by the
[second replacement test](Blockers.md#replacing-one-copy).
Indeed a maximal missing remainder exists by
[the choice](Blockers.md#two-close-frequencies) of $Z$, giving a
point of $M$ hit only at $H,L$ in the $Y$ overlap.
Thus $Q$ contains all of $I_0$ by the preceding paragraph, giving
at most one such lift. Otherwise the set of points of
$I_0\setminus M$ missed by $Q$ is the union of the sets missed there
by $Q\cup Y_0$ as $Y_0$ ranges over $Y\cap D$. Only the $d_0$ other
high overlap members can contribute nonempty sets. This gives at most
$2^{d_0}$ possibilities, proving (1).

## Enlarging the high family

Put $\mathcal H=\mathcal T\cup\lbrace Q\cap S:Q\in\mathcal R\rbrace$,
$|\mathcal H|=a+e$ and $m'=|\mathcal A\cap\mathcal H|$.
This family is union-closed and its cross unions with $\mathcal A$
belong to $\mathcal H$. Indeed $\mathcal R$ is union-closed and
union of a member of $\mathcal R$ with any member of $X$ is high
in $X$ by its $D$ copy.

The [tagged family proof](TraceCredit.md#a-point-in-the-trace-family)
therefore gives a point $p\in S$ with frequencies $i^+,f,j$ in
$\mathcal H,\mathcal A,\mathcal A\cap\mathcal H$ satisfying
```math
4i^{+}+2f-2j\ge2(a+e)+A-m',\qquad f\ge j\ge1. \qquad (2)
```
For clarity, use untagged $\mathcal A\cup\mathcal H$ and a tagged
copy of $\mathcal H$ if $`A>m'`$, so the tag is rare. Otherwise use
$\mathcal H$ alone. The tagged size $2(a+e)+A-m'$ is below $|F|$
since $X$ supplies $A+a$ members, $U_X$ supplies at least $a+e$
and $D$ supplies at least $e$. The $e$ extra traces have distinct
high representatives in $D$ outside $X$. Both applications retain
at least three distinct members after stripping the common intersection.

## Counting the unused partner slots

Write $i^+=i+i'$ with $i'$ counting the new hits outside $\mathcal T$.
Use $N,N',q$ as above with $p$ in place of $v$. Set
$`\rho=t+2-\gamma-u_X-u_Y\ge0`$, so $u_Y+\gamma+\rho=A+a+2$.
Keep the [extra copies](Blockers.md#counting-the-extra-copies) with
counts $c,x,y$, and $`c_0=b-2-d_0`$. That argument works at every
$p\in S$ as [previously shown](TraceRestriction.md#a-uniform-inequality).

Among $U_Y$ copies outside $Y$ unavailable for $N$, set aside
the $y$ copies and one representative of each of the $i'$ new
hits. These representatives lie outside $Y$ because all of $Y$
projects to $S\in\mathcal T$. They are in $D$, disjoint from the
$y$ copies in $C\setminus D$. Let $z$ count the remaining unavailable
copies. Each new hit also uses a distinct $U_X$ slot outside
$X$, the $q$ misses, the $x$ extra copies and the high members of
$Y$. Thus the earlier counts give
```math
\begin{aligned}
 B&\ge\gamma+r+q-1-b+d_0+x+i'+\rho,\\
 N&\le2\gamma-6-2c_0+3q+4(a-i)+u_Y-l_Y-2c-y-i'-z,\\
 N'&\ge3B+3f+l_Y-b+5.
\end{aligned}
```
Using $2c+3x+y\ge26$, $\delta\le r-a-b-2$ and $N'\le N+\delta$,
set $`D_\ast = 2\gamma+2(r-a)+2l_Y-b+d_0+30`$. We obtain
```math
4i^{+}+3f+D_\ast+4\rho+z\le2a+A.
```
Together with (2) this gives
```math
m'\ge D_\ast+4\rho+z+2e+f+2j. \qquad (3)
```

## Why many lifts are necessary

Among traces $s$ missing $p$, write $\theta$ for the number with
$`n_s>0`$ and $`\mu=\sum_{s:\,p\notin s}\max(0,n_s-2)`$. Then
```math
u_Y\le l_Y+z+i'+\gamma-3-c_0+2\theta+\mu. \qquad (4)
```
Indeed outside the overlap the unavailable copies number $z+i'+y$.
Of the available copies at most $\gamma-3-c_0-y$ are in $C\setminus D$.
All others belong to $\mathcal R$ and miss $p$.

Moreover,
```math
\theta\le a+e-i^+-(m'-j-z). \qquad (5)
```
To see this, suppose a repeated trace $s\in\mathcal A\cap\mathcal H$
missing $p$ has a lift $Q\in\mathcal R$. The lift lies in the projected
$Y$ layer through $U_Y$. Take a minimal member of this layer below
$Q$. It belongs to $D$ since $Q\notin K$ and any contained
$C$ remainder would put $Q$ in $C$. It is
[low](CommonLayer.md#the-common-side), and belongs to $U_Y$ since
it misses $p$. Thus it lies in $I_0\cup s$, the corresponding low
member of $X$. The latter also belongs to $U_Y$ by upward closure
in $P$. Indeed a superset in $P=D\cup C$ has a $D$ or $C$ label,
either of which preserves the $U_Y$ label under union. It misses $p$
so lies outside $Y$. This low copy is counted
in $z$, since the $y$ copies and the new representatives all meet $W$.
Distinct traces give distinct copies, proving (5).

Combining (2), (3) and (5) gives
```math
2\theta\le a-2D_\ast-4.
```
Substituting (5) into (4), then using (2), $i'\le e$ and (3), gives
```math
\begin{aligned}
\mu&\ge\tfrac32(A-m')+2(r-a)+l_Y+36+3\rho+2(m'-j-z)\\
&\ge 2(r-a)+l_Y+40+2D_\ast.
\end{aligned}
```
Here $m'-j-z\ge D_\ast+2$ by (3). Now $r-a\ge b+2$, $l_Y\ge b+1$,
$b\ge d_0+2$ and $\gamma\ge10$. Hence
```math
D_\ast\ge62+4d_0,\qquad
175+11d_0\le\mu\le(2^{d_0}-1)\theta,
```
with the upper bound from (1). In particular $d_0\ge1$.
We have $r\ge132+9d_0+2\theta$. For $d_0=1,2,3,4,5,6$ the respective
lower bounds on $\theta$ are $186,66,30,15,8,4$. These give
$r\ge193$, and $d_0\ge7$ gives $r\ge195$ directly. $\square$

[Lean](../../lean/Frankl/WeightedProof.lean) checks the arithmetic
implications. The trace construction, lift argument, use of minimality
and copy counts are written proofs.
