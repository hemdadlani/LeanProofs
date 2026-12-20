# Erasing one point of a rare triple

[Frankl overview](../../lean/Frankl/README.md) · [Counting certificate](../../lean/Frankl/OddTraceCounts.lean)

## Result

Let $F$ be a finite union-closed family of $2k+1$ sets. Call a point rare if it occurs at most $k$ times. Assume $`T=\{a,b,c\}\in F`$ has three distinct rare points. Among members avoiding $a,b$, suppose union with $T$ loses exactly two images, counting the size of the domain minus the size of the image. These are the hypotheses of [OddTwoOutside](../../lean/Frankl/FranklOddGlobal.lean).

**Theorem.** There is an odd union-closed family $G$ on the ground set with $c$ deleted, obtained by projecting $F$ and then deleting sets, with the following properties.

* $G$ contains a nonempty set and has at least six fewer members than $F$.
* Both $a$ and $b$ occur exactly $(|G|-1)/2$ times.
* Every abundant point of $G$ is abundant in $F$. More precisely, it lies in the union $H$ of the members disjoint from $T$, and its doubled frequency minus family size increases by at least two on passage back to $F$.

Thus no minimum-cardinality counterexample to Frankl's conjecture can have this configuration. The same holds for minimum cardinality among odd counterexamples. The resulting smaller family need not have another rare triple with two losses. This blocks a direct induction on the restricted statement.

## The eight layers

Label each member by its intersection with $T$. Strip off this label and write
$D,A,B,C,E,U,V,P$ for the families of remainders with respective labels
$\varnothing,a,b,c,ab,ac,bc,abc$. A multi-letter label denotes a set. Every layer is contained in $P$ by union with $T$. In particular $\varnothing\in P$. The loss condition gives $|D\cap C|=2$.

We first justify
```math
E=\{H\},\qquad P=D\cup C,\qquad H\in D\cap C\cap A\cap B\cap U\cap V.
```

Indeed, $E$ cannot be empty. Otherwise a member labelled $a$ and one labelled $b$ could not coexist. Suppose $A$ is empty. Every member containing $a$ would contain $c$, and at least two further members contain $c$ by the loss condition. But
```math
\operatorname{occ}(a)+\operatorname{occ}(b)
=|F|-(|D|+|C|)+|P|+|E|\ge 2k-1,
```
so each of $a,b$ occurs at least $k-1$ times, impossible. The argument for $B$ is symmetric. Since $|P|\ge |D|+|C|-2$ and both frequencies are at most $k$, nonempty $E$ forces equality in the set-size bound, $|E|=1$ and both frequencies exactly $k$.

Write $H=\bigcup D$. It lies in $D$ by finite union closure, and union with a $c$-labelled copy of a member of $D\cap C$ gives $H\in C$. To see that $H\in A$, suppose first that $D\cap A$ is empty. Adding $T$ to sets avoiding $b,c$ then loses no images. This would give $\operatorname{occ}(b)+\operatorname{occ}(c)\ge |F|$, impossible. Union with $H$ now gives $H\in A$, and similarly $H\in B$. Taking unions at $H$ gives the remaining labels. This also proves $H\ne\varnothing$ since $D\cap C$ has size two.

Every remainder in $D,A,B$ lies in $H$ by union with the unique $ab$ member. More strongly,
```math
R\cup S=H \qquad(R\in A,\ S\in B).
```

## Balancing the projection

Put $p=|P|$, $\gamma=|C|$ and
```math
t=|A|+|U|=|B|+|V|=k-p-1.
```
Rarity of $c$ gives $\gamma+|U|+|V|\le t+1$. Define
$`r_a=|A\cap U|,\ r_b=|B\cap V|`$ and exchange $a,b$ if necessary so that $`1\le r_a\le r_b=r`$.

Delete $c$ from every set, identifying duplicates. The four layers with labels $\varnothing,a,b,ab$ are now $P,A\cup U,B\cup V,P$. The single-marker layers have respective sizes $t-r_a,t-r$. We will discard $r-r_a$ remainders from the first.

**Downset lemma.** $A\setminus U$ is downward closed inside $A\cup U$ under inclusion. Indeed if $R\in A$ contains $S\in U$, their labelled union has label $ac$ and remainder $R$, so $R\in U$. Also
```math
|A\setminus U|=t-|U|-r_a\ge\gamma+|V|-1-r_a\ge 1+r-r_a.
```
Choose an initial segment of length $r-r_a$ in any inclusion-respecting ordering of this downset. Deleting these $a$-labelled members preserves closure. A union producing a deleted member must have an $a$-labelled operand with smaller or equal remainder, which was also deleted.

Finally delete $`\{a,b\}`$, the empty remainder of the double-marker layer. Neither singleton can be present in the projection. Indeed this would give a singleton or a two-point member of $F$ contained in $T$, contrary to rarity. For a two-point member, adding it injects the avoiding sets into those containing both points, so the two frequencies sum to at least $|F|$. For a singleton the same injection directly gives abundance. Thus no union of remaining members can produce $`\{a,b\}`$.

The resulting $G$ has size $2p+2(t-r)-1=2k+1-(2r+4)$. Both markers have frequency $k'=p+t-r-1=k-r-2$. The nonempty $H$ survives in the empty-label layer.

## Transferring abundance

For $x\in H$, the number of occurrences lost is at least $r+3$. To count them, the empty-label collisions include $H$ and the double-marker collision is also at $H$. On the one-marker sides the lost remainders are two lists of size $r$ each. On side $a$ these are $A\cap U$ and the discarded initial segment, and on side $b$ they are $B\cap V$. Each list contains $H$. Every cross pair covers $H$, so one entire list contains $x$ and the other contributes at least once. Consequently
```math
2\operatorname{occ}_F(x)-|F|
\ge 2\operatorname{occ}_G(x)-|G|+2.
```

For $x$ outside $H\cup T$, only the layers $C,U,V,P$ can contribute, and in $P$ only $C\setminus D$ contributes. In each one-marker layer the overlap lies inside $H$. Therefore
```math
\operatorname{occ}_G(x)
\le 2(\gamma-2)+|U|+|V|-r_a-r
\le \gamma+t-3-r_a-r
\le k',
```
using $p=|D|+\gamma-2$. This finishes the proof.

## Scope

The [existing equivalence](../../lean/Frankl/FranklOddGlobal.lean) embeds arbitrary counterexamples into this restricted class by enlarging them. Compression gives a reduction in the opposite direction with strict size decrease, but the two operations together need not shrink an arbitrary counterexample. The [Lean certificate](../../lean/Frankl/OddTraceCounts.lean) checks the numerical bounds under their stated hypotheses. The family construction, closure and counting interpretations are written proofs. No claim of priority is made.
