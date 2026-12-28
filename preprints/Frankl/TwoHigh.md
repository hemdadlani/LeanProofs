# Excluding excess two with two high shared remainders

[Overlap five](FifthOverlap.md) · [Deletion lemma](BlockDeletion.md#deletion-lemma)

Assume the [three-collision hypotheses](BlockDeletion.md#result-and-hypotheses)
in a minimum counterexample with $r=5$, $s=2$, $z=3$ and $h=2$.
Write $K$ as one low member $R$ and two high members $J,H$ with
$J\subsetneq H$. By (1) in the linked note, $\delta=0$ and the chosen
trim $I$ is low. Write $X$ for the side among $A,B$ with two high
overlap members, $Y$ for the other side, and $`U_X,U_Y`$ for their
respective partners among $U,V$.

**Theorem.** These hypotheses are impossible.

## The chain case

**Claim.** The low member $R$ is not contained in $J$.
In particular $R\cup J=H$ by union closure.

Suppose $R\subseteq J$. Every low member of $D$ is contained in $R$,
since its union with $R$ is low in $K$. On the other hand, for any
member of $Y$, adjoining $J$ using its two copies in $D,C$ produces
a high member of $Y\cap U_Y$, necessarily $H$. Thus every member of
$Y$ contains $H\setminus J$. No low member of $Y$ belongs to $D$.
In particular $Y$ cannot be trimmed, since its difference outside
$U_Y$ lies in $D$. Its overlap therefore has size five, and the four
low members there lie in $C\setminus D$, giving $\gamma\ge7$.

### Deleting outside the intermediate member

Consider the members of $D\setminus K$ **not contained in $J$**.
They are high, and at least two lie outside $U_Y$. Indeed
```math
|Y\setminus U_Y|=t-|U_Y|-5\ge\gamma+|U_X|-7\ge2
```
by $l\ge2$, and these members all contain $H\setminus J$.
Those outside $U_Y$ form a downset in this order by union with
the unlabelled larger remainder. Order them first, respecting
inclusion, and take the first two, $`Q_1,Q_2`$.

Delete all copies of $`Q_1,Q_2`$ in $G$. For each $Q_i$, every
subremainder in $P$ lies in $D\setminus K$, since a contained
$C$ member would give $Q_i\in C$ by union. All surviving
subremainders lie inside $J$ by the order. Thus their union
cannot give $Q_i$, even if some are high.

As in the deletion lemma, balance the single-marker losses to
their maximum $b$ by successive minimal deletions. The threshold
drops by $m=2+b\le4$. The markers, the points of $W$, exterior
points and points of $L$ in both remainders remain rare by the
same counts, with the unlabelled $H$ surviving.

For any point $y$ of $L$ missed by some $Q_i$, both $Q_i\cup R$
and $Q_i\cup J$ are high in $K$ and not contained in $J$, hence
equal $H$. Thus $y$ occurs in all of $K$, so it has slack at
least three in $G$. Moreover all members of $Y\cap U_Y$ contain
$y$ by adjoining $Q_i$, since $H$ is their only high member.
These five members form the whole loss list on side $Y$. If all
of the other list also contained $y$, its slack would be at least
$3+2+10-8=7$. Hence any violating point belongs to every member
of $Y$ by cross coverage.

A violation would require $b=2$ and no deleted copy containing
the witness. In particular neither $Q_i$ could belong to $Y$.
As neither belongs to $U_Y$, both balancing deletions would then
be on side $Y$. In this event choose both from the untouched
downset $Y\setminus U_Y$, possible by the size bound. This choice
rules out every witness, giving a smaller counterexample. $\square$

## Incomparable shared remainders

Now $R\cup J=H$. Write $`u_X,u_Y`$ for the partner sizes and $`l_X,l_Y`$
for the overlap sizes. Both overlap sizes are at least two since
$s=2$. By (2) of [block deletion](BlockDeletion.md#how-many-high-remainders-are-available),
the number $n$ of high members of $D\setminus K$ satisfies
$3n\ge d+l-5\ge5$, so there are at least two.

### What every initial pair must miss

Order these high members respecting inclusion. Apply the deletion
lemma to the first two, balancing as before. If $i,j$ count the
copies on sides $X,Y$ in $G$, the threshold drops by
$m=2+\max(i,j)\le4$. Some point $y\in L$ omitted by a chosen
remainder $Q$ must violate the new threshold. Since $R\cup J=H$,
we have $Q\cup R=H$ (the union is high in $K$ and contains $R$).
Thus $y\in R$ and its slack in $G$ is at least two. Both chosen
remainders omit $y$ since even one containing it would lose at
least two copies.

Every member of $Y$ contains $y$. This holds if $y\notin J$ by
adjoining $J$. If $y\in J$, then all of $K$ contains $y$, as does
$Y\cap U_Y$ by adjoining $Q$. Were any member of $Y$ to omit $y$,
cross coverage would put $y$ in all of $X$. Its slack would be
at least $3+2+5+l_Y-8\ge4$, impossible. Thus neither chosen
remainder belongs to $Y$. This argument works for every choice
of balancing deletions, though the witness may vary.

### The available balancing deletions

The original difference $Y\setminus U_Y$ after trimming is a
downset in the corresponding single-marker layer of $G$. Its size is
```math
e=t-u_Y-5\ge\gamma+u_X-7.
```
If $e\le1$, both sides have a low member in $D$. Indeed a side
without one cannot be trimmed since the trim is low and in $D$.
It therefore has overlap size five and all its low overlap members
in $C\setminus D$. On side $X$ this would give $u_X\ge5,\gamma\ge6$,
and on side $Y$ it gives $\gamma\ge7,u_X\ge2$. Either contradicts
$\gamma+u_X\le8$. Adjoining $R$ to the two low members puts it in
both overlaps, since all low members of $D$ lie in $R$. Then
$R=L$ by $X\cap Y\subseteq E$. In particular $l_X\ge3$, and
each violating $y$ above has slack at least three. Indeed the $X$
loss list contains $L,H$ and the entire $Y$ list contains $y$.

Suppose $e\ge1$. High members of $D\setminus K$ outside $U_Y$
form a downset by union with unlabelled supersets in $D$. If
there are at least two, order them first. Neither of the first two
belongs to $Y$ by the initial-pair argument, so $j=0$. Thus $m=2+i$.
Take as many as possible of the $i$ balancing deletions from the
untouched original difference on side $Y$ after trimming. The
resulting witness loses at least $\min(i,e)$ copies. For $e\ge2$
its slack of at least two suffices, while for $e=1$ its slack of
at least three suffices, since $i\le2$. This contradiction proves
that at most one such high member lies outside $U_Y$.

### The low members on opposite sides

In all cases **only $H$ is high in $Y$**. Any other high member
would be outside the overlap, hence in $D\setminus K$ and outside
$U_Y$. When $e\ge1$ it would then be the unique such member and could
be ordered first, contrary to the initial-pair argument. When $e=0$,
all members of $Y$ outside the overlap are in the low trim.

Since $`|Y|=t-u_Y\ge\gamma+u_X-2\ge3`$, choose a low member $S$
of $Y$ other than $L$ and a point $p_0\in L\setminus S$. Every
member of $X$ contains $p_0$ by cross coverage. Every high member
of $D$ also contains $p_0$, since its union with $S$ is high in
$Y$, hence $H$.

Take a critical $w\in W$ using $\delta=0$. Let $q$ count remainders
containing $w$ but omitting $p_0$, and $q_Y$ count those also in
$U_Y$. All of them belong to $C\setminus D$ and are unavailable
in $X,Y,E$. Only $`C,P,U_X,U_Y`$ remain. Let $a_0$ count all low
members of $X$. Each supplies at least three copies containing $p_0$
but omitting $w$, via $X,P$ and at least one of $D,C$. Count also
the $E$ copy of $L$. Since $w$ is critical, at least this many
members contain $w$ but omit $p_0$. Thus
```math
3a_0+1\le3q+q_Y\le3(\gamma-3)+q_Y.
```

If $e=0$, then $\gamma+u_X\le7$ and $`u_X\ge l_X\ge3`$, so
$4q\le4(\gamma-3)\le4$. This is impossible since the $X$ loss
list alone supplies three low members.

If $e\ge1$, each high member of $X$ outside its own overlap lies
in $D\setminus K$. At most one lies outside $U_Y$ by the downset
argument. Inside $U_Y$ there are at most $`u_Y-l_Y-q_Y`$ available,
since such a member cannot belong to $Y$ by $X\cap Y\subseteq E$
and cannot be among the $q_Y$ copies. The two excluded groups are
disjoint. Subtracting also the two high members of the $X$ overlap,
```math
a_0\ge t-u_X-3-(u_Y-l_Y-q_Y)\ge\gamma+l_Y-5+q_Y.
```
This exceeds the allowed count since $l_Y\ge2$ gives
$`3a_0+1\ge3(\gamma-3)+3q_Y+1`$. This proves the theorem. $\square$

The arguments are written proofs.
