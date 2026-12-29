# Excess at most two forces three high collisions

[Three-collision setting](BlockDeletion.md#result-and-hypotheses) · [Trace comparison](TraceCredit.md) · [Common layer](CommonLayer.md)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
union-closed sets conjecture, fix a triple and a marker with exactly
three collisions. If one or two collisions are high, **every permitted
trim has excess at least three**, at every overlap size.

A collision is a pair of members differing only by the chosen marker
and avoiding the other two markers of the triple. Its remainder is
high if it contains the block $W$ defined below. After projecting away
the marker and balancing the two sides by a permitted trim, the
excess is the maximum frequency on $W$ minus the new threshold for
rarity. See [the projection and trim](BlockDeletion.md#inputs-from-the-first-descent)
for the exact construction. In that notation the conclusion is

```math
s\le 2\quad\Longrightarrow\quad h\ge 3.
```

For two high collisions the key is to apply minimality twice to
different families. The first application counts
high traces after projection. The second counts the actual high
members of the opposite partner, keeping all the distinct members
with the same trace. This bypasses the open
[weighted inequality](TraceRestriction.md#a-sufficient-inequality-for-all-overlaps)
for abstract trace families. The [one-high case](#one-high-collision)
uses only block deletion.

## Two high collisions

Suppose exactly two collisions are high. Excess is
[positive](BlockDeletion.md#inputs-from-the-first-descent)
and [cannot be one](UniformExcess.md). Suppose a permitted trim has
excess two. The [chain exclusion](ChainExcessTwo.md) leaves the
incomparable case. Use the block notation with $X$ the
[common side](CommonLayer.md) and $Y$ the other side.
The layers $`D,X,Y,C,E,U_X,U_Y,P`$ record exact intersections
with the triple, in order of labels
$\varnothing,\alpha,\beta,c,\alpha\beta,\alpha c,\beta c,\alpha\beta c$.
Their members are remainders outside the triple.

Write $H=\bigcup D$. By [block deletion](BlockDeletion.md) and the
[trace argument](TraceCredit.md#from-repeated-traces-to-the-overlap-bound)
we have $E=\lbrace L,H\rbrace$ and
$D\cap C=\lbrace L,J,H\rbrace$ with $L\cup J=H$.
Put $W=H\setminus L$, $M=H\setminus J$. Members of $D,X,Y$
are contained in $H$ and either high (contain $W$) or low
(disjoint from $W$). Every cross pair from $X,Y$ covers $L$
and $X\cap Y\subseteq E$. All layers are contained in $P=D\cup C$.

Both overlaps $`X\cap U_X,Y\cap U_Y`$ contain $L,H$, and the
second contains $J$. Their sizes are $r,l_Y$ respectively.
Their high counts are $a,b$, so $b\ge2$ and $l_Y\ge b+1$.
All high members of $X$ belong to its overlap. Write $A,B$
for the low counts in $X,Y$. Both $a$ and $A$ are at least
three by the trace argument.

By [nonempty difference](EmptyDifference.md) and the
[common side proof](CommonLayer.md#when-an-original-difference-survives),
every member of $X$ contains $M$ and every high member of $D$
belongs to $U_X$. This includes $J$ by union with a minimal high
member of $D\setminus C$ below it, and $H$ by the overlap.
[No minimal member](CommonLayer.md#the-common-side)
of the projected layer $\widehat Y=(Y\cup U_Y)\setminus I$
is high. Here $I$ is the trim in $Y\setminus U_Y$.

Write $\gamma=|C|$, $`u_X=|U_X|`$, $`u_Y=|U_Y|`$.
For $|F|=2k+1$ choose $w$ of maximum frequency on $W$ and
let $\delta$ be its deficit below $k$. The layer identities
and the [excess formula](BlockDeletion.md#inputs-from-the-first-descent)
give

```math
t=|X|+u_X=|Y|+u_Y,\qquad \rho=t+2-\gamma-u_X-u_Y\ge0,\qquad
r\ge a+b+\delta+2.
```

Finally the [two-deletion witness](CommonLayer.md#what-two-deletions-force)
gives $x\in M$ with slack exactly three in the projected family.
The projection lost two hits each from $D\cap C$ and $E$, and $r$
from the $X$ loss list. The $Y$ loss list contains at least $L,H$.
Since the threshold fell by $r+3$, equality forces original frequency
$k$ for $x$ and exactly the two hits $L,H$ on the $Y$ overlap.

These are all the previous results needed. In particular the argument
does not use the later replacement tests or numerical bounds on lifts.

## A pointwise estimate

Let $\mathcal R$ consist of the high members of $D\cap U_Y$,
and let $L_0$ count the members of $U_Y$ outside $Y$ disjoint
from $W$. Of the high members of $Y\cap U_Y$ other than $J,H$,
let $d_0$ lie in $D$ and $c_0$ in $C\setminus D$.
Thus $`d_0+c_0=b-2`$. Define

```math
D'=2\gamma+2(r-a)+2l_Y-1-b+d_0.
```

In the two frequency comparisons below, $s$ denotes a point.
For any $s\in L$ contained in every member of $Y$, let
$`i_s,f_s`$ count its high and low hits in $X$. Let $u_s$ count
its hits in $\mathcal R$ outside $X\cup Y$ and $t_s$ its hits
in $\mathcal R$ outside $Y$. We claim

```math
4i_s+3f_s+D'+4\rho+3u_s+t_s+L_0\le 2a+A. \qquad (1)
```

Indeed, write $N$ for the number of members of $F$ hitting $w$
without $s$, and $N'$ for the reverse count. Then $N'\le N+\delta$.
Let $q$ count $U_X$ copies outside $X$ hitting $w$ without $s$.
We refine the [basic comparison](TraceCredit.md#counting-copies).

```math
\begin{aligned}
B&\ge\gamma+r+q-1-b+d_0+u_s+\rho,\\
N&\le2\gamma-6-2c_0+3q+4(a-i_s)+u_Y-l_Y-t_s-L_0,\\
N'&\ge3B+3f_s+l_Y-b.
\end{aligned}
```

For the first line, every high member of $Y$ outside its overlap
lies in $D$, since membership in $C$ would put it in $U_Y$.
These high members occupy $U_X$ slots outside $X$. Other disjoint
slots there are $J$, the $d_0$ members, the $q$ misses and the $u_s$
hits. Use $|Y|=\gamma+u_X-2+\rho$.

For the second line, any contributing remainder lies in $C\setminus D$
or is high in $D$ and therefore in $U_X$. Neither $H$ nor $J$
qualifies. This leaves at most $`\gamma-3-c_0+q+a-i_s`$ remainders,
each with two base labels from $P$ and one of $D,C$.
Add at most $q+a-i_s$ copies from $U_X$ and $a-i_s$ from $X$.
In $U_Y$, the overlap, the $t_s$ hits and the $L_0$ copies are
disjoint and unavailable. Neither $Y$ nor $E$ contributes.

For the third line, count three labels per low member of $Y$ and
per low hit in $X$, using the original label and two base labels.
At $L$ use the same base labels on both sides, then recover both
duplicated counts with the other label from $D,C$ and the $E$ copy.
Add the low $Y$ overlap partner copies. Substitution using
$u_Y=A+a-\gamma+2-\rho$ and $\delta\le r-a-b-2$ proves (1).

Let $I_0=\bigcap X$, $S=L\setminus I_0$. Every member of $Y$
contains $S$ by cross coverage. A point common to $X$ and $Y$
would give $i_s=a$ and $f_s=A$ in (1), impossible since $`D'>0`$.
Since $L\in Y$, this proves $\bigcap Y=S$.

## Lifts containing the critical point

Every member of $D$ contains all of $M$ or misses it entirely,
by union with $J$ which gives $J$ or $H$. If $Q\in\mathcal R$
contains $x$, then adjoining any member of $Y$ gives a high member
of $Y\cap U_Y$ containing $x$, by the $D,U_Y$ copies of $Q$.
This must be $H$. Since $\bigcap Y=S$, it follows that
$Q$ contains $I_0$. Hence at most one such $Q$ lies over any
trace $Q\cap S$. Let $n_1$ count these members containing $x$.

Project onto $S$. Write $\mathcal A,\mathcal T$ for the images of
the low and high members of $X$ respectively. These have sizes $A,a$
as each projection is injective within its part. Both contain $S$.
Enlarge the high family to

```math
\mathcal H=\mathcal T\cup\lbrace Q\cap S:Q\in\mathcal R\rbrace,\qquad
|\mathcal H|=a+e,\qquad m=|\mathcal A\cap\mathcal H|.
```

Both $\mathcal A,\mathcal H$ are union-closed and their cross unions
lie in $\mathcal H$. Indeed $\mathcal R$ is union-closed and union
of a member of $\mathcal R$ with any member of $X$ lies in the high
part of $X$ by the $D$ copy.

By the [tagged family construction](TraceCredit.md#a-point-in-the-trace-family),
some $p\in S$ has frequencies $i+i',f,j$ in
$\mathcal H,\mathcal A,\mathcal A\cap\mathcal H$ satisfying

```math
4(i+i')+2f-2j\ge2(a+e)+A-m,\qquad f\ge j\ge1. \qquad (2)
```

Here $i=i_p$, $f=f_p$ and $i'$ counts the extra high traces hitting $p$.
To see (2) when $`A>m`$, take untagged $\mathcal A\cup\mathcal H$
and a tagged copy of $\mathcal H$. The family is union-closed,
and the tag occurs in less than half the members. The tagged size
$2(a+e)+A-m$ is below $|F|$, since $X$ supplies $A+a$ copies,
$U_X$ at least $a+e$ and $D$ at least $e$. Indeed the $e$ extra
traces have distinct high representatives in $D$ outside $X$.
Minimality gives the point after removing the common intersection,
and counting its occurrences yields (2). If $A=m$, use $\mathcal H$
alone after removing its common intersection. Then $2(i+i')\ge a+e$
and $f=j$. Both constructions retain at least three distinct members.

Each new trace hitting $p$ has a representative in $\mathcal R$
outside $X$ and outside $Y$, as $Y$ projects only to $S\in\mathcal T$.
Thus $`i'\le u_p\le t_p`$. Combining (1) and (2) gives

```math
m\ge D'+4\rho+L_0+t_p-i'+2e+f+2j,\qquad
A-L_0\ge D'+4\rho+3. \qquad (3)
```

Suppose a trace in $\mathcal A\cap\mathcal H$ missing $p$ has a
lift $Q\in\mathcal R$. Then $Q$ belongs to $\widehat Y$ through
$U_Y$. Take a minimal member of $\widehat Y$ below $Q$. It belongs
to $D$ since $Q\notin D\cap C$ and any contained $C$ remainder would
put $Q$ in $C$. It is low by the common side proof, and belongs
to $U_Y$ since it misses $p$. Thus it lies in the low member
$I_0\cup(Q\cap S)$ of $X$. This low member also belongs to $U_Y$
by upward closure in $P$ (use $P=D\cup C$). It misses $p$, so lies
outside $Y$ and is counted in $L_0$. Distinct traces give distinct
such low members.

Consequently at least $m-j-L_0$ of the traces missing $p$ have no lift.
The members of $\mathcal R$ containing $x$ and missing $p$ project
injectively, and those containing both points number at most $t_p+1$
since only $H$ qualifies inside $Y$. Hence

```math
n_1\le a+e-i-i'-(m-j-L_0)+t_p+1.
```

Using (2) and then (3) gives

```math
\begin{aligned}
2n_1&\le a+e-(A-m)/2+f+j-2(m-L_0-t_p)+2\\
&\le a-2D'-8\rho-3e+2i'-f-3j+2\\
&\le a-2D'-2.
\end{aligned}
```

## A point in the family of lifts

Among the $u_Y$ partner copies at most $\gamma-3$ lie outside
$D$. Those partner copies that are low and in $D$ are counted
in $L_0$ or among the
$l_Y-b$ low overlap members. Thus

```math
|\mathcal R|\ge a+A-2\gamma+5-\rho-l_Y+b-L_0. \qquad (4)
```

Subtract the bound on $2n_1$ and use (3) to get

```math
|\mathcal R|-2n_1\ge 3D'-2\gamma+10+3\rho-l_Y+b>2\gamma.
```

Let $v\in I_0\setminus M$ be omitted by some $Q\in\mathcal R$.
On each of $D,X,Y,E$, containing $x$ implies containing $v$.
For $D$, adjoin $Q$ to a member containing $x$. The result is
a lift containing $x$ and hence all of $I_0$. For $Y$, adjoining
$Q$ gives the high overlap member $H$. The assertion holds directly
on $X,E$.

Hence members of $F$ containing $x$ without $v$ have remainders
in $C\setminus D$, with possible labels $`C,P,U_X,U_Y`$. There are
at most $4(\gamma-3)$ such members. Since $x$ has frequency $k$,
the reverse count is at most as large. Each member of $\mathcal R$
containing $v$ without $x$ gives four such reverse hits through
$`D,P,U_X,U_Y`$. Thus $v$ occurs at most $n_1+\gamma-3$ times in
$\mathcal R$, strictly below half. Points of $M$ occur only $n_1$
times, and $W$ is common throughout.

The union-closed family $\mathcal R$ is smaller than $F$ and
contains the two distinct members $J,H$. Strip its common intersection.
By minimality there is a point in at least half its members, and
the preceding paragraph forces this point to be some $s\in S$.
All its hits in $\mathcal R$ are counted by $`i_s+u_s`$ except
possibly $d_0+1$ in $Y$, since $H$ is already counted in $X$.
Therefore

```math
2(i_s+u_s)\ge|\mathcal R|-2(d_0+1).
```

Now $`t_s\ge u_s`$ and $f_s\ge1$. Using (1), (4) and (3) in turn,

```math
\begin{aligned}
0&\ge 4(i_s+u_s)+3+D'+4\rho+L_0-2a-A\\
 &\ge A-L_0-4\gamma+9+2\rho-2l_Y+2b-4d_0+D'\\
 &\ge 4(r-a)+2l_Y-2d_0+10>0.
\end{aligned}
```

This excludes excess two when exactly two collisions are high.
The point $s$ need not coincide with the first witness $p$. $\square$

## One high collision

Return to the [notation of block deletion](BlockDeletion.md).
Suppose $s=1$, so $H$ is the only high member of $K=D\cap C$.
Excess is positive and [cannot be one](BlockDeletion.md#consequences).
If $h=2$, equations (1) and (2) there give

```math
z+s(I)+\delta=r-1,\qquad 3n\ge d+l-z.
```

Here $z$ counts high overlap copies, $s(I)$ counts high trimmed
members, $n$ counts the high members of $D\setminus K$, $d=|D|$,
and $l\le r$ are the overlap sizes. We have $l\ge2$ and
$d\ge t\ge2r$ since the side with overlap $r$ and its partner
each have size at least $r$. Thus $`3n\ge r+l+1>3`$.

Delete the first two high members of $D\setminus K$ and balance
as in the [deletion lemma](BlockDeletion.md#deletion-lemma).
The threshold drops by at most four. Only points of $L$ omitted by
at least one of the two chosen remainders need checking, since
$d+l\ge4$ and the lemma handles all other points.

Fix such a point $v$ and a chosen remainder $Q$ omitting it.
For either low member $R$ of $K$, the union $Q\cup R$ is high
in $K$, hence equal to $H$. Thus all three members of $K$ contain $v$.
Each of the two loss lists has length $r$ and their combined high
count is at most $r-1$. Pick a low member of each list. Adjoining
$R$ to it using the $D,C$ copies of $R$ yields a low member of
the corresponding overlap containing $v$. This works even if the
starting member was in the trim, since the union takes place in $F$.

One loss list contains $v$ throughout by cross coverage. The other
contains it at least at the low hit just obtained and at $H$.
Including $K$ and $E$, the projection therefore lost at least
$r+2+3+2=r+7$ hits against a threshold drop of $r+3$.
The resulting slack of at least four suffices for the deletions.
The surviving family retains the unlabelled $H$ and contradicts
minimality. $\square$

## Verification and scope

[Lean](../../lean/Frankl/LiftContradiction.lean) checks closure under
adjoining a member of $D$, the containment and frequency implications,
and the numerical contradiction from the stated counting inputs. It
also checks the deletion supply and slack arithmetic for one high
collision. The layer counts, construction of the witnesses, uses of
minimality and application of the earlier reductions are written
arguments. Run `lean lean/Frankl/LiftContradiction.lean`.

The theorem leaves the case of three high collisions and the cases
with larger excess unresolved in general. It does not settle Frankl's
conjecture.
