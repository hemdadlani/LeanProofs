# Repeated traces force overlap at least 42

Fix a permitted trim with $s=h=2$ in the
[three-collision setting](BlockDeletion.md). Use the notation of the
[incomparable case](Incomparable.md). The
[opposite difference is nonempty](EmptyDifference.md), so the
[common layer theorem](CommonLayer.md#when-an-original-difference-survives)
puts every high member of $D\setminus K$ in $U_X$ and puts $R,J$
in the $Y$ overlap. In particular $b\ge2$.

Write $`A_0,B_0`$ for the low counts in $X,Y$. All high members of $X$
lie in its overlap, so there are $a$ of them. Remove $W$ from each
high member of $X$ to obtain its trace in $L$. Let $m$ count traces
which also occur as low members of $X$.

**Theorem.** With $s=h=2$ we have $r\ge42$. More precisely,
$`l_X=r>l_Y`$, $R=L$, $A_0\le a$, $a\ge38$ and
```math
m\ge 2\gamma+2(r-a)+2l_Y-1-b.
```

## A point in the trace family

Write $\mathcal A$ for the low members of $X$ and $\mathcal T$ for
the high traces. Both families are union-closed, and the union of
a member of each is in $\mathcal T$ by union closure of $X$.
Form a family with untagged members $\mathcal A\cup\mathcal T$ and
a second, tagged copy of $\mathcal T$ using one fresh point. It is
union-closed, has size $2a+A_0-m$, and is smaller than the original
family since $X$ and its partner alone supply $A_0+2a$ copies.

Suppose $`A_0>m`$. Strip the common intersection of this family.
There are at least three distinct low members by the
[loss-list bound](Incomparable.md), so a nonempty member remains.
By minimality some point $p$ occurs in at least half the members.
The tag occurs only $a$ times, so $p\in L$ and some member of $X$
omits it. Let $i,f,j$ count hits of $p$ in $\mathcal T,\mathcal A$
and their intersection, respectively. Counting both layers gives
```math
2(2i+f-j)\ge2a+A_0-m,\qquad
4i+3f\ge2a+A_0-m+f+2j.
```
If $A_0=m$, then $\mathcal A\subseteq\mathcal T$, so $\mathcal T$
has at least three members. Apply minimality to $\mathcal T$ alone
after stripping its common intersection. Then $2i\ge a$ and $f=j$,
giving the same second inequality. In either case all members of
$Y$ contain $p$ by cross coverage.

## Counting copies

Choose $w\in W$ of frequency $k-\delta$. Let $N$ count members of
the original family containing $w$ without $p$ and $N'$ the reverse.
Thus $N'\le N+\delta$. Let $q$ count copies in $U_X$ outside $X$
containing $w$ without $p$.

Of the $b-2$ high members of the $Y$ overlap besides $H,J$, let
$d_0$ belong to $D\setminus K$ and $c_0$ to $C\setminus D$.
The $d_0$ members occupy slots in $U_X$ outside $X$ distinct from
the $q$ copies and $J$. The same holds for every high member of
$Y$ outside its overlap, and these groups are disjoint. Thus as in
the [nonempty comparison](Incomparable.md#nonempty-remaining-difference-on-y),
```math
A_0\ge\gamma+u_Y-2-a,\qquad
B_0\ge\gamma+l_X+q-1-b+d_0.
```

Each low member of $Y$ and each low hit on $X$ supplies its own
label, $P$, and one of $D,C$. Only $L$ can be shared, duplicating
at most two labels. Add the $E$ copy of $L$, the extra base copy
of $R$ in both $D,C$ since $R\in Y$, and the partner copies of low
$Y$ overlap members. Even if $R=L$, choose the same base label
on both sides before adding the extra copy. This gives
```math
N'\ge3B_0+3f+l_Y-b.
```

Remainders contributing to $N$ lie in $C\setminus D$ or are high
in $D\setminus K$, since $H,J$ contain $p$. The $c_0$ remainders
are unavailable, and the latter high members are in $U_X$, leaving
at most $\gamma-3-c_0+q+a-i$ remainders. Count two base labels
each, at most $q+a-i$ partner copies on side $X$, $a-i$ original
copies there and at most $`u_Y-l_Y`$ partner copies on side $Y$.
Neither $Y$ nor $E$ contributes. Hence
```math
N\le 2\gamma-6-2c_0+3q+4(a-i)+u_Y-l_Y.
```

Substitute the trace inequality, $`c_0+d_0=b-2`$ and
$\delta\le r-2-a-b$. This yields
```math
0\ge N'-N-\delta\ge
2\gamma+3l_X+2l_Y-1-b+d_0-2a-r-m+f+2j.
```
If $l_Y=r$, the right side is positive because $m\le a\le l_X$,
$b\le l_Y$ and $\gamma\ge3$. Thus $`l_X=r>l_Y`$ and discarding the
nonnegative terms $d_0,f,2j$ gives the stated bound on $m$.

## From repeated traces to the overlap bound

Since $R$ is low in the $Y$ overlap, $l_Y\ge b+1$. We have
$r-a\ge b+2$ and $\gamma\ge3$. In particular $`m>r-a`$.
Only $r-a$ low members of $X$ belong to its overlap. Thus a low
member of $X$ lies in the original difference and hence in $D$.
It is contained in $R$ by union with $R$, the only low member of
$K$. Adjoining $R$ puts $R$ in $X$. As $R\in Y$ too, we obtain
$R=L$ by $X\cap Y\subseteq E$. Now $L$ is a repeated trace since
it is the trace of $H$. In particular $f\ge j\ge1$.

Keeping the hit counts in the preceding margin gives
```math
m\ge 2\gamma+2(r-a)+2l_Y-1-b+f+2j\ge17+f+2j.
```
The $m-j$ repeated traces missing $p$ are among the $a-i$ high
misses. Substituting $i\le a-m+j$ and $A_0\ge m$ into the trace
inequality gives $a\ge2m-f-j\ge34+f+3j\ge38$.
Thus $r\ge a+b+2\ge42$.

Finally, if $`A_0>a`$, apply minimality directly to $X$ after removing
its common intersection. No point of $W$ reaches half, so there is
a varying point of $L$ with $2(i+f)\ge a+A_0$. For this choice,
$`4i+3f\ge3(a+A_0)/2\ge2a+A_0`$. The same counts then give the
displayed margin with the term $-m+f+2j$ replaced by zero, strictly
positive since $l_X=r$. This proves $A_0\le a$. $\square$

[Lean](../../lean/Frankl/TraceCredit.lean) checks the numerical
implications for the two difference cases. The family constructions,
counts and minimality arguments are written proofs.
