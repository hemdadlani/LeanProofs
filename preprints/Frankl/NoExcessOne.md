# Excess one is impossible at every overlap

[Three collisions](Descent.md) · [Block deletion](BlockDeletion.md) · [Earlier restriction](UniformExcess.md) · [Lean](../../lean/Frankl/NoExcessOne.lean)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
union-closed sets conjecture, fix a three-element member and a marker
with exactly three collisions. Every permitted trim has excess at least
two, regardless of the sizes of the overlaps.

The excess is the largest frequency on the block $W$ after projection
and balancing, minus the threshold for rarity in that smaller family.
Restoring one trimmed member will force all the high remainders outside
the collisions in $D$ into one partner layer. We can then compare
frequencies in the original family. The choice of a point for the
comparison depends on whether a projected layer has a high minimal member.

Together with [the result for one and two high collisions](LiftContradiction.md),
this leaves only three high collisions at excess two.

## Setup

Use the [projection and trim](BlockDeletion.md#inputs-from-the-first-descent).
The original family $F$ has size $2k+1$. Write $`D,X,Y,C,E,U_X,U_Y,P`$
for the remainders of its members with exact intersections
$\varnothing,\alpha,\beta,c,\alpha\beta,\alpha c,\beta c,\alpha\beta c$
with the triple. Here $c$ is the erased marker. A collision is a pair
differing only by $c$ and avoiding the other two markers, so
$K=D\cap C$ has size three. We can exchange sides $X,Y$.

Write $H=\bigcup D$, $E=\lbrace L,H\rbrace$ and $W=H\setminus L$.
The layers $D,X,Y$ consist of subsets of $H$ which are high (contain
$W$) or low (are disjoint from $W$). The family $P=D\cup C$ contains
all layers. Each cross pair from $X,Y$ covers $L$, and
$X\cap Y\subseteq E$. The overlaps are $X\cap U_X$ and $Y\cap U_Y$.
Writing $\gamma=|C|$, we have

```math
|X|+|U_X|=|Y|+|U_Y|=t,\qquad
\gamma+|U_X|+|U_Y|\le t+2.
```

Let $r$ be the larger overlap size. In the projected family $G$,
the two loss lists consist of the respective overlaps, with the trim
$I$ added to the list on the smaller side. Both lists have size $r$.
The unlabelled and double-marker layers are $P$ and its nonempty
members, respectively. Each marker occurs $k'=k-r-3$ times among the
$2k'+1$ members of $G$. The slack of a point in $G$ is $k'$ minus its
frequency. Points outside $H$ other than the markers have slack at
least two by the [deletion lemma](BlockDeletion.md#deletion-lemma).

Excess is positive. Suppose it is one. Choose $w\in W$ of maximum
original frequency $k-\delta$. By the [excess-one argument](UniformExcess.md),
all three collisions are high and form a chain

```math
K=\lbrace R,J,H\rbrace,\qquad R\subsetneq J\subsetneq H.
```

Put $M=H\setminus J$. With $z$ the number of high copies in the two
overlaps and $s(I)$ the number of high members of the trim, the
[excess formula](BlockDeletion.md#inputs-from-the-first-descent) gives

```math
z+s(I)+\delta=r-2. \qquad (1)
```

For every $v\in L$, the two loss lists cost at least $r+1$ hits by
cross coverage and the two copies of $H$. Add two losses in $E$ and
the losses in $K$. Thus slack is at least the number of hits in $K$,
hence at least one. Equality at one forces $v\in M$, one list hitting
$v$ only at $H$, and every member of the opposite original side
containing $v$.

The [deletion witness](UniformExcess.md#an-excess-one-witness) gives
such a point for **each** inclusion-minimal high $Q$ in $D\setminus K$.
There is at least one such $Q$. Each has a single-marker copy in $G$
and misses its witness. In particular $Q\subseteq J$, since adjoining
$J$ gives a member of $K$ missing the witness.

## The side with the shorter overlap

Every member of $D$ outside the downset of $J$ contains $H\setminus R$.
Indeed its union with $R$ lies in $K$ and must be $H$.

**Some low member of $D$ contains $M$.** Otherwise every member of $D$
outside the downset of $J$ is high. If one exists other than $H$,
choose a minimal such $S$. Every proper subremainder of $S$ in $P$
lies in $D$ since a contained member of $C$ would put $S$ in $K$.
All these proper subremainders lie in $J$ and cannot generate $S$.
Delete all its copies in $G$ and balance the single-marker layers as
in the deletion lemma. The threshold drops by at most two. The
marker, exterior and $W$ estimates of that lemma apply. Points of
$L$ in $S$ lose at least two copies. Those omitted by $S$ lie in $R$,
so they have slack at least three. The unlabelled $H$ survives,
contradicting minimality.

If only $H$ lies outside that downset in $D$, the original side
containing a witness throughout has size at most
$1+|C\setminus D|=\gamma-2$. Yet each original side has size at least
$\gamma-1$ by the layer identities and the opposite partner's copy
of $H$. This proves the assertion.

For a slack-one point in $L$, the overlap on the side hitting it only
at $H$ must be entirely high. Otherwise adjoining the low member of
$D$ just found to a low overlap member gives a low hit in the same
overlap. By (1), an entirely high overlap must be the shorter one,
and the longer one contains a low member. Thus **every** slack-one
point in $L$ gives the same orientation. Call the shorter side $X$,
and put

```math
a=|X\cap U_X|,\qquad r=|Y\cap U_Y|,\qquad
b=s(Y\cap U_Y),\qquad r\ge a+b+\delta+2.
```

Here $s$ counts high members. The projected single-marker layers are
$\widehat X=(X\cup U_X)\setminus I$ and $\widehat Y=Y\cup U_Y$.
The trim has size $r-a$ and contains at least $b+2$ low members by (1).
Fix one slack-one point $x\in L$. Every trim member misses $x$ and
lies in $D$, since a member of $X$ in $C$ belongs to $U_X$. Thus it
lies in $J$ by the property of $D$ above. Adjoining $J$ using its
$D,C$ copies gives $J\in X\cap U_X$. In particular $a\ge2$.

There is no low member of $D\cap U_X$. Its union with a low trim
member, using the original $X$ and $D$ copies of the latter, would
give a low member of $X\cap U_X$.

## Restoring one trimmed copy

We claim that every high member of $D\setminus K$ belongs to $U_Y$.
Take a minimal high $Q$ there. It misses $x$ since $Q\subseteq J$,
so it is absent from $Y$. If also absent from $U_Y$, it has exactly
three copies in $G$, unlabelled, single on side $X$, and double.

Restore the $X$ copy of an inclusion-maximal member of $I$. The
remaining trim is still a downset in $X\setminus U_X$, preserving
closure. The restored member differs from $Q$ since $Q$ already has
its projected $X$ copy. Now delete the three copies of $Q$. Every
proper subremainder in $P$ lies in $D\setminus K$ and is low, so
no surviving union can recreate $Q$.

The net loss is two members and one occurrence of each marker.
Every point of $W$ loses at least two hits net. All points of slack
one in $L$ miss the restored member. Every other point in $L$ or
outside $H$ apart from the markers has slack at least two and gains
at most one. The resulting family has threshold $k'-1$ and retains
the unlabelled $H$, a contradiction. This proves the claim for minima.
Union with supersets in $D$ proves the rest.

Consequently all high members of $Y$ are in its overlap, by their
$C$ copy or the claim. There are exactly $b$ of them. Denote the
numbers of low members in $X,Y$ by $A,B$, respectively.

## A frequency comparison

For any $p\in L$ omitted by some member of $Y$, every member of $X$
contains $p$. In particular $J,H$ contain it. Let $i,f$ count the
high and low hits of $p$ in $Y$. Let $q$ count members of $U_Y$
outside $Y$ containing $w$ without $p$, and let $u$ count such hits
in all of $U_X$. Write $N$ for the number of members of $F$ containing
$w$ without $p$, and $N'$ for the reverse. Then

```math
\begin{aligned}
A&\ge\gamma+r-2-a+q,\\
3A+3f-1&\le N'\le N+\delta,\\
N&\le2\gamma-3+3q+4(b-i)+u,\\
u+a&\le |U_X|\le B+b+2-\gamma.
\end{aligned}
\qquad (2)
```

Every high member of $X$ outside its overlap lies in $D\setminus K$,
hence in $U_Y$. It avoids the $Y$ overlap by $X\cap Y\subseteq E$,
and avoids the $q$ misses. Thus $|X|-A\le a+|U_Y|-r-q$, proving the
first bound. Each low $X$ member and each low hit in $Y$ gives its
own label, $P$ and at least one of $D,C$. Only $L$ can duplicate the
two base labels. Add its $E$ copy. The upper bound for $N'$ follows
from the frequency of $w$.

For $N$, the possible remainders are in $C\setminus D$, at $R$, or
high in $D\setminus K$. The last group is in $U_Y$, with at most
$q+b-i$ choices. The base labels $P,D,C$ therefore contribute at
most $2(\gamma-3)+3+2(q+b-i)$. Add $q+b-i$ partner copies on side
$Y$, $b-i$ original copies there and $u$ partner copies on side $X$.
Neither $X$ nor $E$ contributes. The last line follows from exclusion
of the $X$ overlap and the layer identities.

## If a minimal member of the projected Y layer is high

No minimal member of $\widehat X$ can be high as well. Otherwise
delete these two single-marker copies. Each deletion preserves closure
by minimality in its layer. Each marker loses one hit, $W$ loses
two, and the remaining points have slack at least one. This again
contradicts minimality of $F$.

Hence $u\le\gamma-2$. Indeed a contributing remainder in
$D\setminus K$ would contain a minimal member of $\widehat X$.
Every such subremainder lies in $D$ and misses $p$, so is in $U_X$
and must be high since $D\cap U_X$ has no low member. This is
impossible. Only $C\setminus D$ and possibly $R$ remain.

If $b\ge2$, remove the common intersection from the high members of
$Y$. They are union-closed, remain distinct and contain a nonempty
member. By minimality of $F$ there is a varying point $p$ hitting
at least half of them. It lies in $L$ since $W$ was common. If $b=1$,
take a point of $L$ omitted by a low member of $Y$, possible since
$r-b\ge a+2$. The sole high member $H$ contains it. Thus $2i\ge b$
in both cases. Now (2) yields

```math
N'-N\ge 3(r-a)-2b-2\ge b+3\delta+4>\delta,
```

a contradiction.

## If no minimal member of the projected Y layer is high

Let $\mathcal A$ consist of the low members of $Y$ and $\mathcal T$
of its high members with $W$ removed. These have sizes $B,b$.
Write $m=|\mathcal A\cap\mathcal T|$. We claim

```math
m\le r-b+\gamma-2. \qquad (3)
```

Suppose a repeated low member $S$ has $S\cup W\in D\setminus K$.
Choose a minimal high $Q$ of $D\setminus K$ inside $S\cup W$.
It lies in $U_Y$ and inside $J$. A minimal member below it in
$\widehat Y$ lies in $D$, hence is low by the case assumption.
It misses $x$, so it belongs to $U_Y$. Being low, it lies in $S$.
Adjoining $S$ with its original $Y$ label puts $S$ in $U_Y$.
This accounts for at most $r-b$ repeated traces. The other high
members producing repetitions lie in $C\setminus D$ or at $H$,
since $R,J$ miss $x$ and all of $Y$ contains $x$. This proves (3).

Apply the [tagged family argument](TraceCredit.md#a-point-in-the-trace-family)
to $\mathcal A,\mathcal T$. More explicitly, take the untagged union
of these two families and a tagged copy of $\mathcal T$. This is
union-closed by the original unions in $Y$. Its size $2b+B-m$ is
less than $|F|$, since $Y,U_Y$ together supply at least $B+b+r$
copies. If $`B>m`$, the tag occurs in less than half the members.
Remove the common intersection and use minimality. If $B=m$, use
$\mathcal T$ alone with its common intersection removed. In both
cases at least $r-b\ge a+2$ distinct low traces are present.

We obtain a point $p\in L$ omitted by some member of $Y$. If $j$
counts its hits in the repeated traces, then

```math
4i+2f+m\ge2b+B+2j.
```

Indeed the tagged frequency is $2i+f-j$, and the second construction
gives $2i\ge b$ with $f=j$. Therefore (2) and (3) give

```math
\begin{aligned}
N'-N-\delta
&\ge 2\gamma+3r-6-2a-3b-m-\delta\\
&\ge \gamma+2(r-a-b)-4-\delta\\
&\ge \gamma+\delta>0.
\end{aligned}
```

This final contradiction excludes excess one. $\square$

## Verification and limits

[Lean](../../lean/Frankl/NoExcessOne.lean) checks closure implications
for restoration and deletion, the change in frequencies and the
numerical contradictions from the counting hypotheses. The original
family reductions, construction of the modified families, derivation of
the counts and applications of minimality are written arguments.
Run `lean lean/Frankl/NoExcessOne.lean` from the repository root.

The result assumes exactly three collisions at a chosen marker of a
triple in a globally smallest counterexample. It leaves excess two
with three high collisions and higher excess unresolved in general.
