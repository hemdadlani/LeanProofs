# Three high collisions with a shared low remainder

[Setup](BlockDeletion.md#inputs-from-the-first-descent) · [Two high collisions](LiftContradiction.md) · [Lean](../../lean/Frankl/LiftContradiction.lean)

**Theorem.** In a minimum-cardinality counterexample to Frankl's
conjecture, suppose a marker of a triple has exactly three collisions,
all high. If the two proper collisions are incomparable and both
overlaps contain $L$, every permitted trim has excess at least three.
There is no bound on the overlap sizes in this assertion.

Here $L$ is the smaller remainder in the double-marker layer $E$.
In particular, if $L\in D$, it suffices that each overlap contain
some low member. Adjoining $L$ to that member in both of its layers
puts $L$ in the overlap.

## A common side without a trim

Use the [notation for the eight layers](NoExcessOne.md#setup).
Write $H=\bigcup D$, $E=\lbrace L,H\rbrace$, $W=H\setminus L$ and
$K=D\cap C$. The two proper members of $K$ have union $H$ by
incomparability and union closure. Every point of $L$ therefore
occurs at least twice in $K$.

Excess is positive and [cannot be one](NoExcessOne.md). Suppose a
permitted trim gives excess two. Write $l\le r$ for the overlap sizes,
$z$ for their combined number of high copies, and $n$ for the number
of high members of $D\setminus K$. The
[block inequalities](BlockDeletion.md#how-many-high-remainders-are-available)
and $d=|D|\ge t\ge2r$ give

```math
z+s(I)+\delta=r-3,\qquad
3n\ge d+l-4-z\ge r+l-1.
```

Here $s(I)$ counts high trimmed copies and $\delta$ is the smallest
original deficit on $W$. We have $r\ge5$ and $l\ge2$, hence $n\ge2$.
Every point of $L$ occurs throughout one loss list by cross coverage,
and at least at $L,H$ in the other. Counting also $K,E$, it loses at
least $r+6$ hits against a threshold drop of $r+3$. Its slack in the
projected family $G$ is at least three.

Take the first two high members of $D\setminus K$ in any order
respecting inclusion. Delete their copies and balance as in the
[deletion lemma](BlockDeletion.md#deletion-lemma). Only a point of
$L$ can violate the new threshold, which drops by at most four.
Minimality therefore forces a drop of four and a point $x\in L$
of slack exactly three missed by every deletion. In particular,
one single-marker layer lost both chosen copies before balancing.
Equality forces original frequency $k$ for $x$, exactly two hits in
$K$ and exactly $r+2$ hits on the two lists together.

As in the [common side argument](CommonLayer.md#the-common-side),
each minimal high $Q$ in $D\setminus K$ has a single-marker copy,
since it can come first. It cannot have both. Deleting its four
copies alone would lower each marker frequency by two and every
frequency on $W$ by four against a threshold drop of two. The slack
on $L$ and the exterior slack of at least $d+l$ suffice. Any two
minima can come first together, so their unique sides agree. Call
this side $X$ and the other $Y$. Union with unlabelled supersets
puts every high member of $D\setminus K$ on the projected $X$ side.
No minimum of the projected $Y$ layer can be high, since deleting it
and the three copies of a minimal $Q$ gives the same contradiction.

**The overlap on side $X$ has size $r$.** Otherwise the trim is on
this side. Each trimmed member belongs to $X\setminus U_X$, hence to
$D\setminus K$, and is low since all the high ones still occur on
the projected $X$ side. Restore a maximal trimmed member. The
remaining trim is a downset, so closure survives. Delete the three
copies of a minimal $Q$. Its proper subremainders in $P$ are low,
so no surviving union produces it. The net loss is two members and
one hit of each marker. Every point of $W$ loses three hits and every
point of $L$ gains at most one. Exterior points gain nothing. This
gives a smaller counterexample retaining the unlabelled $H$.

## The critical point

Write $u_X=|U_X|$, $u_Y=|U_Y|$, $\gamma=|C|$. The surviving part of
$Y\setminus U_Y$ has size

```math
t-u_Y-r\ge\gamma+u_X-2-r\ge\gamma-2\ge1.
```

It is a downset in the projected $Y$ layer. Fix a minimal member $T$
there. It belongs to $D$ and is low. Start the two deletions with
any minimal $Q$ as above. The $Y$ side loses at most one chosen copy,
so we can use $T$ first in balancing. The resulting witness $x$
misses both $Q$ and $T$. Cross coverage puts $x$ in every member
of $X$, so $Q\notin X$ and $Q\in U_X$. Although the witness may
vary with $Q$, this proves by upward closure that every high member
of $D\setminus K$ belongs to $U_X$.

Now fix one such deletion and witness. Write $J$ for the unique
collision missing $x$, and $R$ for the other proper collision.
Adjoining $J$ to either $Q$ or $T$ gives a collision missing $x$,
necessarily $J$. Thus $Q,T\subseteq J$, so $J\in U_X$ and
$J\in Y\cap U_Y$. All of $X$ contains $M=H\setminus J$ by cross
coverage with $T$. The $Y$ overlap hits $x$ only at $L,H$, since
the $X$ list uses $r$ of the $r+2$ hits. Thus $R\notin Y$ since
otherwise its $C$ copy puts it in $U_Y$ too.

All high members of $X$ lie in its overlap, using $U_X$ for those
in $D\setminus K$ and union with the $C$ copy for the others.
Let $a,b$ count high overlap members on sides $X,Y$, let $A,B$
count low members of $X,Y$, and put $l_Y=|Y\cap U_Y|$. Then

```math
b\ge2,\quad l_Y\ge b+1,\quad r\ge a+b+\delta+3,\quad
A\ge r-a\ge5,\quad \rho=t+2-\gamma-u_X-u_Y\ge0.
```

## Allowing one exceptional collision

We adapt the [pointwise estimate](LiftContradiction.md#a-pointwise-estimate).
The important change is to use **only** the high members of
$D\cap U_X\cap U_Y$ as the family $\mathcal R$ of lifts. This retains
$J,H$ and is stable under adjoining any member of $D$. The only high
member of $D$ possibly missing from $U_X$ is $R$.

Keep the earlier notation. Of the $b-2$ high $Y$ overlap members
besides $J,H$, let $d_0$ lie in $D$ and $c_0$ in $C\setminus D$.
Let $L_0$ count members of $U_Y\setminus Y$ disjoint from $W$.
For $s\in L$ common to $Y$, write $i_s,f_s$ for its high and low
hits in $X$, and $u_s,t_s$ for its hits in $\mathcal R$ outside
$X\cup Y$ and outside $Y$, respectively. Take $w\in W$ of original
frequency $k-\delta$. Count hits of $w$ without $s$ in $F$ by $N$,
and the reverse by $N'$. Let $q$ count the former in $U_X\setminus X$.

```math
\begin{aligned}
B&\ge\gamma+r+q-1-b+d_0+u_s+\rho,\\
N&\le2\gamma-3-2c_0+3q+4(a-i_s)+u_Y-l_Y-t_s-L_0,\\
N'&\ge3B+3f_s+l_Y-b-1.
\end{aligned}
```

* The first count is unchanged. All high members of $Y$ outside the
  overlap belong to $D\setminus K$ and occupy $U_X$ slots outside $X$.
  Further disjoint slots are $J$, the $d_0$ members, the $q$ misses
  and the $u_s$ hits. Use $|Y|=\gamma+u_X-2+\rho$.
* Allow the three base labels $D,C,P$ for $R$. Outside $K$ at most
  $\gamma-3-c_0+q+a-i_s$ remainders contribute two base labels each.
  Neither $J$ nor $H$ contributes. The $U_X,X,U_Y$ bounds are unchanged,
  with any $U_X$ hit of $w$ missing $s$ already counted by $q$ or $a-i_s$.
* Three copies per low $Y$ member and low $X$ hit duplicate two base
  labels at $L$. Only one is recovered from $E$, since $L\notin K$.
  The $l_Y-b$ low partner copies remain available.

Substitute $N'\le N+\delta$, $u_Y=A+a-\gamma+2-\rho$ and the bound
on $r$ above. With $\Delta=2\gamma+2(r-a)+2l_Y-4-b+d_0>0$ this gives

```math
4i_s+3f_s+\Delta+4\rho+3u_s+t_s+L_0\le2a+A. \qquad (1)
```

## Counting the lifts

Put $I_0=\bigcap X$ and $S=L\setminus I_0$. As before, (1) excludes
a point common to both sides, so $\bigcap Y=S$. Adjoining any member
of $Y$ to a lift containing $x$ gives $H$ by the overlap condition.
Thus such lifts contain $I_0$ and project injectively onto their
traces on $S$. Let $n_1$ count them.

Apply the [tagged family construction](LiftContradiction.md#lifts-containing-the-critical-point)
to the low and high traces of $X$, adding the lift traces to the high
family. The construction still works because every lift has both
a $D$ and a $U_X$ copy. There are $A$ low and $a+e$ enlarged high
traces, with $e$ new ones and $m$ shared by the two families.
Both families contain $S$. If $m=A$, the enlarged high family alone
has at least five members. Otherwise the tagged family has size
$2(a+e)+A-m$, strictly below $|F|$ by the $X,U_X,D$ counts.

For the resulting point $p\in S$, put $i=i_p$, $f=f_p$, with $i'$
hits on new traces and $j$ on shared traces. As before, $i'\le u_p$
since $Y$ projects only to $S$. The tagged estimate and (1) give

```math
\begin{aligned}
4(i+i')+2f-2j&\ge2(a+e)+A-m,\qquad f\ge j\ge1,\\
m&\ge\Delta+4\rho+L_0+t_p-i'+2e+f+2j,\\
A-L_0&\ge\Delta+4\rho+3.
\end{aligned}
```

Among shared traces missing $p$, allow **one** exception for the trace
of $R$. Any other such trace with a lift has a lift outside $K$,
since $J,H$ contain $p$. A minimal member of the projected $Y$ layer
below this lift lies in $D$ and is low. It misses $p$, hence lies in
$U_Y$ and is contained in the corresponding low $X$ member. That
low member therefore belongs to $U_Y$ by union with its $D$ or $C$
copy and is counted in $L_0$. Distinct traces use distinct members.
At least $m-j-L_0-1$ shared traces missing $p$ have no lift. Of the
lifts containing both $x,p$, only $H$ can be in $Y$. Consequently

```math
\begin{aligned}
n_1&\le a+e-i-i'-(m-j-L_0-1)+t_p+1,\\
2n_1&\le a-2\Delta-8\rho-3e+2i'-f-3j+4\le a-2\Delta.
\end{aligned}
```

Of the high members of $D\cap U_Y$, at most $R$ was lost in
restricting to $U_X$. Deducting also at most $\gamma-3$ members
outside $D$ and $L_0+l_Y-b$ low members from $u_Y$ gives

```math
\begin{aligned}
|\mathcal R|&\ge a+A-2\gamma+4-\rho-l_Y+b-L_0,\\
|\mathcal R|-2n_1&\ge3\Delta-2\gamma+7+3\rho-l_Y+b>2\gamma.
\end{aligned}
```

Now use the [second frequency comparison](LiftContradiction.md#a-point-in-the-family-of-lifts).
Every member of $D$ contains all of $M$ or misses it by union with $J$.
For a varying point $v\in I_0\setminus M$, adjoin a lift missing $v$.
On $D,Y$ this forces every hit of $x$ to hit $v$, since the union
is respectively a lift containing $I_0$ or $H$. This implication
also holds on $X,E$. Thus at most $4(\gamma-3)$ members of $F$ hit
$x$ without $v$. The reverse count is no larger since $x$ has
frequency $k$. Every lift hitting $v$ without $x$ supplies four
reverse hits through $D,P,U_X,U_Y$, precisely why we restricted
the lifts. Hence $v$ has at most $n_1+\gamma-3$ hits among them.

After stripping the common intersection of $\mathcal R$, minimality
applies since $J,H$ are distinct and $|\mathcal R|\lt |F|$.
The preceding bounds force an abundant point $s\in S$. At most
$d_0+1$ of its hits escape $i_s+u_s$, since $H$ is in $X$. Using
$2(i_s+u_s)\ge|\mathcal R|-2(d_0+1)$ in (1) gives

```math
\begin{aligned}
0&\ge4(i_s+u_s)+3+\Delta+4\rho+L_0-2a-A\\
 &\ge A-L_0-4\gamma+7+2\rho-2l_Y+2b-4d_0+\Delta\\
 &\ge4(r-a)+2l_Y-2d_0+2+6\rho>0.
\end{aligned}
```

This contradiction proves the theorem. $\square$

## Verification and limits

[Lean](../../lean/Frankl/LiftContradiction.lean) checks the supply and
slack arithmetic, selected structural implications and the numerical
contradiction from the stated inputs. Set `extra` to one here and zero
for the earlier two-high case. The layer counts, deletions and two
uses of minimality to obtain frequency witnesses are written arguments.
The [subsequent argument](LowMarker.md) removes the assumption that
both overlaps contain $L$. The chain case remains open in general.
