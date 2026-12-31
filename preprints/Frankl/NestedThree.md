# A forced extra hit in the nested case

[Point of slack two](NestedTwo.md) · [Three-high comparison](ThreeHighLifts.md) · [Projection and trim](BlockDeletion.md#inputs-from-the-first-descent)

Assume the [nested-chain hypotheses](NestedTwo.md) in a
minimum-cardinality counterexample to Frankl's conjecture. Thus a
marker of a three-element member gives exactly three high collisions
$R\subsetneq J\subsetneq H$, both overlaps contain $L$, and a permitted
trim gives excess two. Put $M=H\setminus J$.

**Reduction.** There is an orientation $X,Y$ with $X$ untrimmed,
$M\subseteq\bigcap X$ and $J\in U_X\cap Y\cap U_Y$. There is a point
$x\in M$ of original frequency $k$ and projected slack three whose
hits in the $Y$ loss list are exactly $L,H,Z$ with $Z$ high. The
extra hit $Z$ belongs to $Y\cap U_Y$.

## Finding a witness

By [the slack-two exclusion](NestedTwo.md) every point of $L$ has
slack at least three. Repeat the
[common side proof](ThreeHighLifts.md#a-common-side-without-a-trim).
The supply of at least two high members of $D\setminus K$ uses
only the block inequalities. Here $K=D\cap C=\lbrace R,J,H\rbrace$.
The first two in any inclusion-respecting order, deleted and balanced
as in the [deletion lemma](BlockDeletion.md#deletion-lemma), must
lower the threshold by four and miss some point of slack exactly
three in every deletion.

Thus each minimal high member of $D\setminus K$ has a single-marker
copy, and cannot have both by deleting its four copies alone. The
minima all have the same side $X$ since any two can be deleted first.
All high members of $D\setminus K$ then have a projected $X$ copy.
No projected $Y$ minimum can be high, since it could be deleted along
with the three copies of a minimal high member. If $X$ were trimmed,
its trim would be low, and restoring one maximal trimmed member before
deleting those three copies would give the same contradiction as in
the common side proof. Hence $l_X=r$.

The surviving part of $Y\setminus U_Y$ has size at least
$\gamma-2\ge1$. Choose a minimal member $T$ of that difference.
It is low, since the difference is a downset in the projected layer
and lies in $D$. Start a pair deletion with any minimal high $Q$
in $D\setminus K$. Use $T$ first when balancing, possible since at
most one of the two chosen remainders had a projected $Y$ copy.
The witness $x$ of slack three misses $Q,T$. Thus all of $X$
contains $x$ by cross coverage, and $Q\in U_X$ since $Q\notin X$.
Applying this to each minimum and taking supersets puts every
high member of $D\setminus K$ in $U_X$.

Fix one such deletion and witness. We have $x\notin R$ since points
of $R\cap L$ have slack at least four. If $x\in J\setminus R$,
the $Y$ list hits $x$ only at $L,H$, since $K$ costs two hits
and the $X$ list costs $r$. But $T\cup J$ is a member of the $Y$
overlap hitting $x$. Also $T\cup R$ is a collision missing $x$,
so it equals $R$. Hence $T\subseteq R$ and $T\cup J=J$, impossible.

Consequently $x\in M$. Adjoining $J$ to $T$ or $Q$ gives $J$,
so $J\in U_X\cap Y\cap U_Y$ and $M\subseteq\bigcap X$.
The $Y$ loss list hits $x$ at least twice. If $h_x$ is this hit
count and $d_x$ the original deficit below $k$, the losses from
$K,E$ and the two lists give

```math
3=d_x+h_x.
```

In particular $d_x\le1$.

## Why another high overlap hit is necessary

Suppose $H$ is the only high hit of $x$ in $Y\cap U_Y$. We apply
the [frequency comparison](NestedTwo.md#frequency-comparison)
and [lift comparison](NestedTwo.md#the-lift-comparison).
All high members of $X$ are in the overlap, by their $U_X$ or $C$
copies. All high members of $D\setminus K$ belong to $U_X$, so the
absentee indicators $\epsilon,\tau$ are zero. As $J$ is in the
$Y$ overlap and $U_X$, the number $e$ of proper collisions in that
overlap missing from $U_X$ is at most $k_0-1$. Thus (1) there holds
with

```math
\Delta=2\gamma+2(r-a)+2l_Y-7+k_0-b+d,
```

where $k_0,d$ count proper collisions and other high members of
$D\setminus K$ in the $Y$ overlap. We have $\gamma\ge3$,
$l_Y\ge b+1$, $b\ge2$, $k_0\ge1$ and $r-a\ge b+3$.
These suffice for $\Delta>0$. No estimate $\gamma\ge5$ is needed.

The only high overlap hit of $x$ being $H$, every lift containing
$x$ still contains $I_0=\bigcap X$ by adjoining members of $Y$.
The projected $Y$ layer has no high minimum. The tagged and
repeated-trace estimates therefore apply verbatim. With $n_1$ the
number of lifts containing $x$ and $\mathcal R$ the family of high
members of $D\cap U_X\cap U_Y$, they give

```math
|\mathcal R|-2n_1\ge3\Delta-2\gamma+6+3\rho-l_Y+b>2\gamma.
```

The sole change in the last comparison is that $x$ can have original
frequency $k-1$. For a varying point $v\in I_0\setminus M$, adjoining
a lift missing $v$ forces $x$ to imply $v$ on $D,Y$, as before.
The implication also holds on $X,E$. At most $4(\gamma-3)$ original
members hit $x$ without $v$, so at most $4(\gamma-3)+1$ hit $v$
without $x$. Each lift hitting $v$ without $x$ supplies four such
hits. Integrality still gives at most $\gamma-3$ such lifts.
The final positive margin
$4(r-a)+2l_Y-6-2k_0-2d+6\rho$ from the lift comparison is unchanged.
This contradiction proves that a second high overlap hit $Z$ exists.

Since $L$ also hits $x$, we have $h_x=3$ and $d_x=0$. This proves
the reduction. $\square$

## The remaining obstruction

Write $V=H\setminus Z$ and $S=L\setminus I_0$. Every member of
$Y$ contains $S$, so $V\subseteq I_0$. Adjoining $Z$ to any member
of $D$ or $Y$ gives a high member of $Y\cap U_Y$ containing $x$,
hence $Z$ or $H$. In particular every member of $D,Y$ either
contains all of $V$ or misses it entirely.

The pointwise comparison above still holds, so no point is common
to $X,Y$. Thus $\bigcap Y=S$. Any lift containing $x$ contains
$I_0\cap Z$ by adjoining members of $Y$. There are therefore at
most two such lifts per trace on $S$, differing by the block $V$.
If both occur, the smaller one contains $H\setminus R$ since it
belongs to $D$ and contains $x$. Hence in this case
$V\subseteq R\cap L$. The previous comparison uses injectivity and
a bound for varying points outside $S$. A second possible high
overlap hit obstructs both steps. The reduction alone does not
exclude this configuration.

## The extra hit belongs to the unlabelled layer

**Claim.** $Z\in D$, so $Z$ is itself a lift and
$\varnothing\ne V\subseteq R\cap L$.

First some lift containing $x$ must miss $V$. Otherwise all such
lifts contain $I_0$, restoring injectivity on $S$. In that case
$Z\notin D$, since if it were in $D$ it would be a high member
outside $K$ and therefore in $U_X$, making it a lift missing $V$.
Thus only $H$ is an $x$-containing lift in $Y$, as needed in the
[repeated-trace estimate](ThreeHighLifts.md#counting-the-lifts).
That estimate and the lower bound for the size of $\mathcal R$
apply as before.

For a varying point $v\in I_0\setminus M$, adjoining a lift missing
$v$ still forces every $D$ member hitting $x$ to hit $v$. If a $Y$
member hits $x$ without $v$, it therefore lies in $C\setminus D$,
so it is in the $Y$ overlap and can only be $Z$. Thus the forward
count in the last comparison is at most $4(\gamma-3)+1$, allowing
the extra $Y$ label. Since $x$ has frequency $k$, the reverse count
is no larger, and division by four gives the same contradiction
as above.

Fix a lift containing $x$ and missing $V$. It contains $H\setminus R$
by the collision rule, proving $V\subseteq R\cap L$. It remains to
find a member of $Y\cap D$ missing $V$, since adjoining it to this
lift gives a high hit of $x$ in $Y\cap U_Y$ missing $V$, necessarily
$Z$, and the union lies in $D$.

Suppose instead that every member of $Y\cap D$ contains $V$.
Fix $v\in V$. All of $X$ contains $v$. Use the notation of the
[frequency comparison](NestedTwo.md#frequency-comparison), taking
$N$ to count hits of $w$ without $v$, $N'$ the reverse and $q$
the contributions to $N$ from $U_X\setminus X$. We have

```math
\begin{aligned}
B&\ge \gamma+r-2-b+q,\\
N&\le 3(\gamma-3)+3q+u_Y,\\
N'&\ge 3A+3(B-\gamma+3)-1.
\end{aligned}
```

Indeed every high $Y$ member outside the overlap belongs to $D$
and uses a slot of $U_X$ outside $X$ distinct from the $q$ misses.
All collisions contain $v$. For $N$, each of at most $\gamma-3$
remainders in $C\setminus D$ can contribute two base copies and a
$Y$ copy. Every contributing high member of $D$ is in $U_X$ outside
$X$, so there are at most $q$ such remainders with two base copies.
Add the $q$ partner copies and allow all of $U_Y$. For $N'$ count
all low members of $X$ and all low members of $Y$ in $D$, with the
usual allowance for duplication at $L$ and its $E$ copy.

Using $u_Y\le A+a-\gamma+2$ and hence $\gamma\le A+a+2$ gives

```math
\begin{aligned}
N'-N-\delta&\ge 2A+3r-3b-a-2\gamma+9-\delta\\
&\ge 3(r-a-b)+5-\delta>0,
\end{aligned}
```

contrary to $N'\le N+\delta$. This proves the claim. $\square$

The lifts $Z,H$ now give two distinct representatives of the
same trace $S$. [Deleting the block](NestedPairs.md) forces at
least 19 pairs across the whole family of lifts. The
[Lean checks](../../lean/Frankl/NestedChain.lean) include the last
numerical comparison and the uniqueness of a lift given its trace
and its membership bit on $V$. The family constructions and
the deduction that $Z\in D$ are written arguments.
