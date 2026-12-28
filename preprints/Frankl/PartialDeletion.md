# Deleting partial remainders at arbitrary overlap

[Setup and supply](Blockers.md#setup-and-supply) · [Lean checks](../../lean/Frankl/PartialDeletion.lean)

We work in the three-collision setting of a minimum counterexample with
$s=h=2$. We use the [two close frequencies](Blockers.md#two-close-frequencies)
but no strengthened overlap bound from the final count there.

**Theorem.** The number $n$ of partial remainders is at least six.
If $t$ is the number of distinct nonempty proper intersections with
$W$ and $T$ is the number of partial remainders containing $L$, then
```math
3n\ge 2T+2t+2+2(t\bmod 2).
```
In this note $t$ counts intersections only. When there are exactly two,
the reverse remainders have total weight at least nine.

## A deletion test

First allow any collection $\mathcal I\subseteq P\setminus D$ for which
$P\setminus\mathcal I$ is union-closed. Here $n$ counts the members of
$\mathcal I$ and $u,v$ count their copies in $\widehat X,\widehat Y$.
Let $\rho(x)$ count all copies in $G$ of these remainders containing
$x$, and put
```math
\eta=\min_{w\in W}\big(k'+2-\mathrm{occ}_G(w)+\rho(w)\big),
\qquad c=\min_{x\in L}\rho(x).
```
Thus after deleting the copies the largest frequency on $W$ is
$k'+2-\eta$. For every integer $1\le q\le2\gamma+1$ we claim
```math
\eta+q\ge n+u+2,\quad \eta+2q\ge n+v+2
\quad\Longrightarrow\quad
n+2q+\max(u,v-1)\ge c+4. \qquad (1)
```

Indeed, deleting the copies preserves closure by restriction to the
surviving remainders. Each deleted remainder has unlabelled and
double-marker copies because the empty remainder lies in $D$.
Now delete all copies of the first $q$ members of $\mathcal Q$
in inclusion-respecting order. There are enough by the linked supply
bound. The [block deletion argument](BlockDeletion.md#deletion-lemma)
still applies. For each selected high remainder, all subremainders in
$P$ lie in $D\setminus K$, and all surviving proper ones miss $W$.

These $q$ members have $q$ copies in $\widehat X$ and $\tau\le q-1$
in $\widehat Y$ since the first has no copy there. Balance the
single-marker losses at
$b_\ast=\max(u+q,v+\tau)$ by deleting minimal members on the side that
lost fewer, exactly as in block deletion. Both marker frequencies
and the threshold drop by
```math
d_\ast = n+q+b_\ast \le n+2q+\max(u,v-1).
```
In fact there are $2d_\ast$ deletions since both base layers lose
$n+q$ members. The unlabelled $H$ survives.

On $W$ the second deletion removes $3q+\tau$ hits per point
even before balancing. The two hypotheses in (1) imply
$\eta+3q+\tau\ge d_\ast+2$ by considering the two choices of $b_\ast$.
Exterior points have slack at least $d+l_Y$, sufficient since
$d_\ast\le 6\gamma-4$ by $u,v\le n\le\gamma-3$ and $d\ge2r\ge8\gamma+60$.
Every point of $L$ has slack at least three and loses at least $c$
hits. If the conclusion of (1) failed, all points would therefore
be rare in a smaller family. This proves (1).

For example, a partition of $W$ gives such a deletion by taking all
remainders that split some block. The others meet $W$ in unions of
whole blocks. This includes deleting just the remainders that
distinguish a specified pair of points in $W$.

## Removing all partial remainders

Take $\mathcal I$ to consist of the partial remainders. This is the
one-block partition. Now $n$ again counts all partial remainders.
For each partial remainder $R$, adjoining $L$ gives a partial
remainder with the same intersection with $W$ and all four copies.
Hence $T\ge t$ and $c\ge4T$. The two distinct remainders $B',T_0$
with the same intersection give $n\ge t+1$. Also $u\le n-1$
since $B'$ is outside $\widehat X$.

The remaining frequencies on $W$ are equal. Thus $\eta$ is the
number of partial copies containing the peak $w$, and it is maximal
among such counts. The $t$ distinct intersections together with
$\varnothing,W$ are union-closed, since $P$ is. This family has a
nonempty member and is strictly smaller than $F$ since
$t+2\le\gamma-1$. By minimality some point occurs in at least half
the family, hence in at least $\lceil t/2\rceil$ of the partial
intersections. Each provides four copies at its union with $L$, so
$\eta\ge4\lceil t/2\rceil$.

Write $\epsilon=t\bmod 2$ and choose
$q=2(n-t)+1-2\epsilon$. This is at least one and at most
$2\gamma+1$. We have $\eta+q\ge2n+1$ and $\eta+2q\ge2n+2$.
Thus (1) gives
```math
4T+4\le n+2q+\max(u,v-1)
\le 6n-4t+1-4\epsilon .
```
Rounding gives the claimed bound. For $t\ge3$ this forces
$n\ge6$, using the extra term for $t=3$.

## Two intersections

The remainders $`T_0,T_0'`$ show that $t\ge2$.
Suppose $t=2$. One intersection contains $w$ without $w'$ and
the other contains $w'$ without $w$. Write $\eta'$ for the weight
of this reverse group. Since the two points have frequencies within
one of each other, $\eta'\le\eta\le\eta'+1$.
The forward group includes $T_0,B'$ of weights four and three,
and the reverse group includes $T_0'$ of weight four.
All other weights are between two and four.

Suppose $\eta'\le8$. If the forward group has only two members,
$\eta=7$, so the reverse group also has only two members since
$6\le\eta'\le7$. Otherwise $\eta\ge9$, hence $\eta=9$ and
$\eta'=8$. The third forward member must have weight two, leaving
only two choices for the reverse group. The table lists the resulting
single-marker counts and the choice of $q$ in (1).

| Forward weights | Reverse weights | $n$ | $u$ | $v$ | $q$ | Upper bound for $d_\ast$ |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 4, 3 | 4, 2 or 4, 3 | 4 | $\le3$ | $\le4$ | 2 | 11 |
| 4, 3, 2 | 4, 4 | 5 | 3 | 4 | 1 | 10 |
| 4, 3, 2 | 4, 2, 2 | 6 | 2 | 3 | 1 | 10 |

In each row both hypotheses hold but the upper bound is less than
$4T+4\ge12$, contradicting (1). Thus $\eta'\ge9$, and each group
has at least three members. This proves $n\ge6$. $\square$

[Lean](../../lean/Frankl/PartialDeletion.lean) proves closure for
the restriction by blocks, checks the numerical implications of the
deletion test and verifies the three exclusions. The selection and
counting of actual copies and the use of minimality are written proofs.
