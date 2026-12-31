# A nested chain with a point of slack two

[Layer notation](NoExcessOne.md#setup) · [Projection and deletion](BlockDeletion.md) · [Counting lifts](ThreeHighLifts.md)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture fix a three-element member and a marker with exactly three
collisions. Suppose the collisions are high and form a chain
$R\subsetneq J\subsetneq H$, and both overlaps contain $L$. If a
permitted trim has excess two, every point of $L$ has slack at least
three in the projected family.

This also applies when $L\in D$ and both overlaps have low members.
Adjoining $L$ to such a low member in both of its layers puts $L$ in
the overlap.

## A point of slack two

Use the [eight layers](NoExcessOne.md#setup) of the original family
$F$ of size $2k+1$. Put $K=D\cap C=\lbrace R,J,H\rbrace$,
$E=\lbrace L,H\rbrace$, $W=H\setminus L$, $M=H\setminus J$ and
$\gamma=|C|$. Both proper collisions contain $W$. A member of $D$
meeting $M$ contains all of $H\setminus R$ by union with $R$.

Write $X,Y$ for the two sides with partners $U_X,U_Y$ of sizes
$u_X,u_Y$ and projected layers $\widehat X,\widehat Y$. Their
overlaps $X\cap U_X,Y\cap U_Y$ have sizes $l_X,l_Y$ and high counts
$a,b$ respectively. Put $r=\max(l_X,l_Y)$. Write $I$ for the trim
and $s(I)$ for its high count. For excess two the
[block bounds](BlockDeletion.md#how-many-high-remainders-are-available)
give

```math
r=a+b+\delta+3+s(I),\qquad
3|\mathcal Q|\ge r+\min(l_X,l_Y)-1\ge6.
```

Here $\mathcal Q$ consists of the high members of $D\setminus K$ and
$w\in W$ has maximum original frequency $k-\delta$ on $W$.

By cross coverage each point of $L$ occurs throughout one loss list
and at least at $L,H$ on the other. It also loses two hits from $E$
and its hits from $K$. Against a threshold drop of $r+3$, this gives
slack at least **one plus its hits in $K$**, hence at least two.
Points in $R\cap L$ have slack at least four.

Suppose $x$ has slack two. Thus $x\in M$, its original frequency
is $k$ and one list hits it only at $L,H$. Call that side $Y$.
Every member of $X$ contains $x$. Every hit of $x$ in $Y$ contains
$H\setminus R$, since adjoining $R$ puts it in the high part of
the $Y$ overlap, where only $H$ contains $x$.

**We have $\gamma\ge5$.** Fix $v\in J\setminus R$. Since $x$ has
frequency $k$, there are at least as many hits of $x$ without $v$
as of $v$ without $x$. The former have remainders in $C\setminus D$
because all layers lie in $D\cup C$, and only labels $C,P,U_X,U_Y,X$
are available. Suppose $\gamma\le4$. At most five such hits are
possible. Of the $r-2$ members of the $Y$ list missing $x$, at least
one lies in $D$. It is contained in $J$, so adjoining $J$ puts $J$
in the $Y$ overlap. Thus $J$ alone gives five reverse hits. Equality
would require an $X$ member missing $v$, forcing all of $Y$ to
contain $v$. The $r-2\ge3$ list members missing $x$ then supply
additional reverse hits besides $J$, a contradiction.

## At most one absent high member

Delete all copies of the first two members of $\mathcal Q$ in any
inclusion-respecting order and balance by the
[deletion lemma](BlockDeletion.md#deletion-lemma). The threshold
drops by at most four. Neither chosen member can meet $M$. Indeed,
it would then contain $H\setminus R$, supplying at least two hits
there, while the remaining points of $L$ have slack at least four.
This would give a smaller counterexample. Throughout, exterior
points have slack at least $|D|+\min(l_X,l_Y)$, and the unlabelled
$H$ survives.

Suppose at least two members of $\mathcal Q$ are absent from
$\widehat X$. They form a downset in $\mathcal Q$ by upward closure
in the projected family. Choose the first two from this downset.
Let $j\le2$ be their total number of projected $Y$ copies and put

```math
e_X=t-u_X-r\ge\gamma+u_Y-2-r.
```

This counts the surviving original difference on side $X$.

* If $e_X\ge2$, balance with $j$ members of that difference,
  a downset in $\widehat X$. These are in $D$ and contain $x$, so
  all contain $H\setminus R$. The drop of $2+j$ is covered by
  slack two and these $j$ hits, or by slack four on $R\cap L$.
  This contradicts minimality.
* If $e_X\le1$, we have $r-l_Y\ge\gamma-3\ge2$, so $X$ is longer.
  The trim on $Y$ misses $x$ throughout. Its members lie in $D$
  and hence inside $J$. Thus all of $X$ contains $M$ and $J$ lies
  in the $Y$ overlap, so $l_Y\ge3$.

In the second case restore $j$ maximal trim members successively
instead of balancing by deletion. First remove the chosen remainders
from the untrimmed projection. Their surviving subremainders are
low, so no union recreates them. On the surviving remainders the trim
is still a downset, and at most $2-j$ of its members were removed.
This justifies the restorations as in the
[unlabelled case](LowUnlabelled.md#restoring-two-trimmed-members).

We lose four members net and two hits of each marker. Each point of
$W$ loses at least four hits net. Any point of $L$ common to $X$
has slack at least two plus its number of hits on the trim by
counting $L,H$ separately on the $Y$ list. Thus minimality requires
a point of $L$ omitted by some $X$ member with slack at most three.
It is outside $M$, so it must lie in $J\setminus R$ and have slack
exactly three. It occurs throughout $Y$ and hence only at $L,H$ in
the $X$ list. But the other $r-2$ members of that list must then
lie in $C\setminus D$, since every $X$ member in $D$ contains
$H\setminus R$. Thus $\gamma\ge r+1$, giving
$e_X\ge l_Y-1\ge2$, a contradiction.

We conclude that at most one member of $\mathcal Q$ is absent
from $\widehat X$. Every minimum of $\mathcal Q\cap\widehat X$
is outside $X$, since at most one high predecessor in $\mathcal Q$
is possible and neither of the first two can contain $x$. Hence
all such minima lie in $U_X$. By upward closure all of $\mathcal Q$
except the possible absentee lie in $U_X$. The absentee itself is
minimal in $\mathcal Q$ and outside $X$. Consequently all high
members of $X$ are in its overlap, using the $C$ copy for any
outside $\mathcal Q$.

At least one of $\widehat X,\widehat Y$ has no high minimum.
Otherwise take a minimal member of $\mathcal Q$ and delete all
its copies, filling in each missing single-marker copy by deleting
a high minimum on that side. The threshold drops by two and $W$
loses four hits, impossible by slack two.

## Frequency comparison

Adapt [the comparison for three high collisions](ThreeHighLifts.md#allowing-one-exceptional-collision).
Let $A,B$ be the low counts in $X,Y$, and $\mathcal R$ the high
members of $D\cap U_X\cap U_Y$. Put

```math
\rho=t+2-\gamma-u_X-u_Y\ge0,\qquad u_Y=A+a-\gamma+2-\rho.
```

Besides $H$, write the high part of the $Y$ overlap as $k_0$ proper
collisions, $d$ members of $\mathcal Q$ and $c$ members of
$C\setminus D$. Thus $b=1+k_0+d+c$. Let $e$ of those $k_0$
collisions lie outside $U_X$. Let $L_0$ count the members of
$U_Y\setminus Y$ disjoint from $W$.

For any $s\in L$ common to $Y$, write $i_s,f_s$ for its high and
low hits in $X$, and $u_s,t_s$ for its hits in $\mathcal R$ outside
$X\cup Y$ and outside $Y$, respectively. Let $N$ count hits of $w$
without $s$ in $F$, $N'$ the reverse, and $q$ the contributions
to $N$ from $U_X\setminus X$. Let $\epsilon$ indicate that the
possible absentee from $\widehat X$ lies in $Y$, and $\tau$ that
it misses $s$. Use zero if there is no absentee. Thus
$\epsilon+\tau\le1$.

```math
\begin{aligned}
B&\ge\gamma+l_X-2-b+q+u_s+d+k_0-e-\epsilon+\rho,\\
N&\le2\gamma-2c-3k_0+2\tau+3q+4(a-i_s)+u_Y-l_Y-t_s-L_0,\\
3B+3f_s+l_Y-b&\le N'\le N+\delta.
\end{aligned}
```

For $B$, use $|Y|=\gamma+u_X-2+\rho$. Each high $Y$ member outside
its overlap is in $\mathcal Q$. Count these members, the $d$ more
in $\mathcal Q$ and the $k_0-e$ proper collisions in $U_X$ against
the slots of $U_X$ outside $X$. Allow one loss if the absentee lies
in $Y$. The $q$ misses and $u_s$ hits use other slots.

For $N$, allow two base labels each for $\gamma-3-c$ remainders
in $C\setminus D$, three each for $2-k_0$ proper collisions,
and two each for at most $\tau+q+a-i_s$ members of $\mathcal Q$.
Add $q+a-i_s$ copies in $U_X$, $a-i_s$ in $X$ and at most
$u_Y-l_Y-t_s-L_0$ in $U_Y$. For $N'$ count three labels per low
$Y$ member and low $X$ hit. The two duplicate base labels at $L$
are recovered from $E$ and $U_X$. Add the low $Y$ overlap partner
copies.

Substituting and using $\delta\le r-a-b-3$ gives

```math
4i_s+3f_s+\Delta+4\rho+3u_s+t_s+L_0\le2a+A, \qquad (1)
```

where the constant before weakening is
$2\gamma+3l_X-r+2l_Y-2a-7+4k_0-b+d-3e-3\epsilon-2\tau$.
We may therefore take

```math
\Delta=2\gamma+3l_X-r+2l_Y-2a-10+k_0-b+d.
```

Apply [the tagged construction](TraceCredit.md#a-point-in-the-trace-family)
to the low members of $X$ and the traces of its high members obtained
by removing $W$. Write $m$ for the number of repeated traces. Here
$A\ge r-a\ge4$ since all high members are in the overlap. The
tagged family has size $2a+A-m$ strictly below $|F|$ since $L$
repeats, and when $A=m$ use the high traces alone. We obtain
$p\in L$ omitted by some $X$ member, hence common to $Y$, with

```math
4i_p+2f_p+m\ge2a+A+2j,\qquad f_p\ge j\ge1,
```

where $j$ counts its repeated hits. By (1), $m\ge\Delta+3$.
If $l_Y=r$, then $l_X\ge a+1$ gives $\Delta>a$, impossible.

Thus $l_X=r>l_Y$. The trim lies inside $J$ as before, giving
$M\subseteq\bigcap X$ and $J$ in the $Y$ overlap. Also $J\in U_X$,
since among the first two members of $\mathcal Q$ at least one is
in $U_X$ and both are inside $J$. In particular $e\le k_0-1$.
Henceforth take the stronger value

```math
\Delta=2\gamma+2(r-a)+2l_Y-7+k_0-b+d.
```

If $\widehat X$ has no high minimum, then
$m\le r-a+\gamma$ as in the
[unlabelled argument](LowUnlabelled.md#the-two-frequency-comparisons).
Indeed for a repeated low member $S$ with $S\cup W\in\mathcal Q$,
choose a minimum of $\mathcal Q\cap\widehat X$ below $S\cup W$.
That minimum is outside $X$, so a minimal member of $\widehat X$
below it is low, in $D$, and outside $X$ by union. It therefore
belongs to $U_X$ and is contained in $S$, putting $S$ in the
overlap. All other repetitions have their high member in $C$.
This contradicts $m\ge\Delta+3$. Consequently $\widehat Y$
has no high minimum.

## The lift comparison

We can now apply [the lift argument](ThreeHighLifts.md#counting-the-lifts).
For clarity, put $I_0=\bigcap X$, $S=L\setminus I_0$ and let $n_1$
count the lifts in $\mathcal R$ containing $x$. Equation (1)
excludes a point common to both sides, so $\bigcap Y=S$. As the
only high overlap hit of $x$ on side $Y$ is $H$, all $n_1$ lifts
contain $I_0$ by adjoining members of $Y$. The family $\mathcal R$
contains $J,H$ and is stable under adjoining members of $D$.

The tagged comparison after adding the lift traces thus gives

```math
A-L_0\ge\Delta+4\rho+3,\qquad 2n_1\le a-2\Delta.
```

Indeed all added traces have $D,U_X$ copies, and among repeated
traces missing the new tagged witness the only collision that
can provide a lift is $R$, since $J,H$ lie in $Y$. Every other
lift of such a trace has a low predecessor in $\widehat Y$ just
as in the cited proof. The absentee is outside $U_X$ and cannot
be a lift.

This time at most two high members of $D\cap U_Y$ lack a copy in
$U_X$, namely $R$ and the possible absentee. Subtracting also
$\gamma-3$ members outside $D$ and $L_0+l_Y-b$ low members from
$u_Y$ gives

```math
|\mathcal R|\ge a+A-2\gamma+3-\rho-l_Y+b-L_0,\qquad
|\mathcal R|-2n_1\ge3\Delta-2\gamma+6+3\rho-l_Y+b>2\gamma.
```

Every member of $D$ contains all of $M$ or misses it, and $x$
has frequency $k$. Thus the same four-label comparison bounds
every varying point outside $S$ by $n_1+\gamma-3$ hits on
$\mathcal R$. Minimality on $\mathcal R$ after stripping its
common intersection now gives $s\in S$ with
$2(i_s+u_s)\ge|\mathcal R|-2(k_0+d)$, allowing all the proper
high $Y$ overlap members in $D$. Using $t_s\ge u_s$ and $f_s\ge1$
in (1) yields

```math
\begin{aligned}
0&\ge4(i_s+u_s)+3+\Delta+4\rho+L_0-2a-A\\
 &\ge A-L_0-4\gamma+5+2\rho-2l_Y+2b-4(k_0+d)+\Delta\\
 &\ge4(r-a)+2l_Y-6-2k_0-2d+6\rho>0.
\end{aligned}
```

The last sign uses $k_0+d\le b-1$ and $r-a\ge b+3$. This
contradiction proves the theorem. $\square$

The [next reduction](NestedThree.md) uses this slack bound to force
a second high overlap hit. [Lean](../../lean/Frankl/NestedChain.lean)
checks the pointwise inequality, orientation and final numerical
contradiction given the stated inputs. The counting and minimality
arguments remain written.
