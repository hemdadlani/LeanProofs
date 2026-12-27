# A forced split in the incomparable case

Fix a permitted trim with $s=h=2$ in the
[three-collision problem](BlockDeletion.md) for a minimum-cardinality
counterexample. Use the notation of [repeated traces](TraceCredit.md).
The [common layer](CommonLayer.md) is on side $X$. Write
$\widehat X=X\cup U_X$ for its projected single-marker layer in $G$.
A **peak** is a point of $W$ maximizing frequency in $F$ among points
of $W$. The losses on $W$ are constant, so peaks have frequency $k'+2$
in $G$.

**Theorem.** Every $Z\in D\setminus\widehat X$ has a strict superset
in $C\setminus D$ outside $\widehat X$ containing a peak. At least two
distinct points of $W$ have frequencies within one of the maximum
on $W$. Moreover
$$
\gamma\ge7,\qquad a\ge98,\qquad r\ge102.
$$
These necessary conditions hold at every overlap size.

## Replacing one copy

The [trace theorem](TraceCredit.md) gives $R=L$, $l_X=r>l_Y$ and
$L,H$ in both overlaps. Thus only side $Y$ was trimmed. All high
members of $D$ belong to $\widehat X$, including $J$ by union with
a minimal high member of $D\setminus K$ below it.

Every point of $L$ has slack at least three below $k'$ in $G$.
Indeed, the two loss lists have size $r$, both contain $L,H$,
and one contains the point throughout by cross coverage. Add the
two copies from $E$ and at least two from $K$ against a threshold
drop of $r+3$. Exterior points have slack at least $d+l_Y$ by
[block deletion](BlockDeletion.md#deletion-lemma).

The family $\mathcal B=P\setminus\widehat X$ is a downset in $P$
since $\widehat X$ is closed upwards by union with unlabelled members.
Every maximal member $B$ of $\mathcal B$ contains a peak. Otherwise
add its $X$ copy to $G$. This preserves upward closure of the layer
in $P$, and cross unions still land in the double-marker layer since
the $Y$ remainders are nonempty.

Now delete all copies of a minimal high $Q$ of $D\setminus K$.
There are exactly three, unlabelled, $X$ and double, by the
[common layer theorem](CommonLayer.md#the-common-side). Every proper
subremainder in $P$ misses $W$, so closure survives. The threshold
and each marker count drop by one. Peaks lose three hits and
the other points of $W$ start at most at $k'+1$ and lose at least
two net hits. All other non-marker points had slack at least three
and gain at most one. This smaller family retains the unlabelled $H$,
contradicting minimality. Taking $B$ above any $Z$ in the statement
proves the first claim since all members of $D$ meeting $W$ lie in
$\widehat X$.

## Two close frequencies

There is a $Z\in Y\cap D$ outside $\widehat X$. Indeed
$|Y|=t-u_Y\ge\gamma+u_X-2$, at most $\gamma-3$ members lie outside
$D$ and $Y\cap X\subseteq\{L,H\}\subseteq U_X$.
Fix a maximal $B$ as above containing this $Z$ and a peak $w\in B$.
We have $B\in U_Y$ by union with the $Y$ copy of $Z$.
Choose a minimal member $S$ of $P$ containing $w$ below $B$.
It is outside $\widehat X$ by the downset property, so it too
belongs to $C\setminus D$.

Delete all copies of $S$ and of a minimal high $Q$ as before, starting
from the original $G$. Proper subremainders of $S$ miss $w$, so
these deletions preserve closure. The copies of $S$ are unlabelled
and double, with possibly a $Y$ copy. If it has no $Y$ copy,
also delete a minimal member of the $Y$ layer, which preserves
closure as in [block deletion](BlockDeletion.md#deletion-lemma).
This layer contains $H$, so such a deletion is possible.

There are six deletions in total and three losses per marker.
All points off $W$ stay rare. Points in $S\cap W$ lose at least
five hits, and the others in $W$ lose at least three. Thus some
$w'\in W\setminus S$ must have had frequency at least $k'+1$ in
$G$, or the surviving family with its unlabelled $H$ would be
a smaller counterexample. This proves the second claim.

Compare $w,w'$ in $F$. All differences come from remainders in
$C\setminus D$ since the layers $D,X,Y,E$ never distinguish points
of $W$ and $P=D\cup C$. Each distinguishing remainder supplies at most
four copies, from $C,P,U_X,U_Y$. The two copies in $C,P$ of $S$
contain $w$ without $w'$. Also $T_0=S\cup L$ still distinguishes them
and supplies all four copies by union with $L$ in $D,X,Y$.
It belongs to $C\setminus D$ and is distinct from $S$ since it lies
in $U_X$. Hence there must be at least five reverse copies and at
least two further remainders with $w'$ without $w$. In particular
$\gamma\ge7$. Adjoin $L$ to one such reverse remainder to get
$T_0'$ with all four copies. Choose a reverse remainder $V_0\ne T_0'$.

## Counting the extra copies

Use the [trace comparison](TraceCredit.md#counting-copies) with
its varying point $p\in L$ and our chosen peak $w$. All $Y$ members
contain $p$, so $B$ contains $p$ through $Z$. Put $e=1$ if
$B\notin Y$ and $e=0$ otherwise. When $e=0$, $B$ meets $W$ and is
therefore a high $Y$ overlap member in $C\setminus D$, among the $c_0$
counted there. Thus $b+e\ge3$.

* $T_0,T_0'$ contain $p$ and meet only part of $W$. Both occur in
  $U_X,U_Y$ and neither occurs in $X,Y$. Thus each occupies a slot
  in $U_X$ outside $X$, separate from $J$, the $q$ misses of $p$
  and the high members of $Y$. This improves the lower bound on $B_0$
  by two.
* In the count $N$ of hits of $w$ without $p$, each of $T_0,T_0'$ rules
  out two base copies and one $U_Y$ copy outside the overlap.
  $V_0$ rules out two more base copies since it misses $w$. When
  $e=1$, $B$ rules out two base copies and one $U_Y$ copy. These
  exclusions are distinct from the $c_0$ high overlap remainders.
  Also $B$ differs from $T_0,T_0'$ because it lies outside $\widehat X$,
  and from $V_0$ because it contains $w$.
* For the reverse count $N'$, $T_0'$ supplies four additional copies.
  None were counted among the low members or their partners since
  $T_0'$ meets $W$. The $U_X$ copy of $L$ also adds one since the
  earlier lower bound counted only $Y$ partner copies.

Consequently
$$
\begin{aligned}
B_0&\ge\gamma+r+q-1-b+d_0+2,\\
N&\le2\gamma-6-2c_0+3q+4(a-i)+u_Y-l_Y-8-3e,\\
N'&\ge3B_0+3f+l_Y-b+5.
\end{aligned}
$$
Using $N'\le N+\delta$ and the same substitutions as in the trace
argument gives
$$
m\ge2\gamma+2(r-a)+2l_Y-b+d_0+18+3e+f+2j.
$$
Now $r-a\ge b+2$, $l_Y\ge b+1$, $\gamma\ge7$ and $b+e\ge3$ give
$m\ge47+f+2j$. Hence the trace bound $a\ge2m-f-j$ gives
$a\ge94+f+3j\ge98$, since $f\ge j\ge1$. Finally $r\ge a+b+2\ge102$.
$\square$

[Lean](../../lean/Frankl/Blockers.lean) checks numerical implications.
The two changes to the family, their closure, the use of minimality
and the frequency counts are written arguments.
