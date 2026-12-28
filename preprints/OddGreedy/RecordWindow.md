# A shorter search for early records

Use the [next record rule](LongReturns.md#the-exact-next-record-index)
and its odd-integer hypothesis. Only test residues
$1\le r\lt s$ with $`10r+m_r\le m_s`$. Indeed the positive difference
$`F_s-F_r`$ must be a multiple of $10s$, hence at least $10s$.
In particular $m_s\le10$ forces the next index to be $b$ if reached.

If the next record $j\lt b$ is reached, put $g=\gcd(s,j)$ and
$r=j\bmod s$. The tie gives $`m_r=F_s-10j`$. The earlier
[gcd bound](LongReturns.md#predicting-returns-after-a-record)
gives $m_s\le10(j-g)-2$, so $m_r\le10(s-g)-2$. Thus
$b-j=1+\lfloor m_r/10\rfloor\le s-g$.

The [finite replay](../../experiments/OddGreedy/longReturns.cjs) through
lag five checks 3,991,128 observed transitions. Of 66,648 early
transitions, 21,938 attain equality in the window bound. This tests
the reflected words, without claiming an infinite odd-integer run.

## Two exact score lookups

Keep the odd-integer hypothesis through $8T$. Even without assuming
that $s$ is a record, for $1\le s\lt t\le T$ with $10t\le F_s$ we have
```math
F_t>F_s\quad\Longleftrightarrow\quad F_{t-s}=m_s.
```
Indeed [exact propagation](LongReturns.md#a-finite-gap-for-powers-of-two)
gives $`v_2(N_t-N_{t-s})=F_s-10t`$. Adding $N_{t-s}$ to this difference
exceeds that valuation exactly when the two valuations agree, since
two odd parts sum to an even integer.

Now let $s$ be a strict record and write $m_s=10sq+\rho$ with
$`0\le\rho<10s`$. Maintain the first positive lag for each exact score
seen before $s$. The following ordered lookups determine the next
record if it lies within the horizon.

1. If $10s+\rho$ occurred first at $r$, return $qs+r$.
2. Otherwise if $\rho$ occurred first at $r$, return $(q+1)s+r$.
3. Otherwise return $b=\lfloor F_s/10\rfloor+1$.

If the answer exceeds $T$, there is no further record through $T$.
For proof, the [gcd bound](LongReturns.md#predicting-returns-after-a-record)
applied to $`F_s>F_r`$ gives $m_r\le10(s-\gcd(r,s))-2$ for every
$1\le r\lt s$. Thus $`0\lt F_r<20s`$. The two scores listed are the only
possibilities congruent to $F_s$ modulo $10s$. Substitution into the
[next record rule](LongReturns.md#the-exact-next-record-index)
gives the stated indices. The first group always precedes the second
since $r\lt s$, and is empty for $q=0$ by strictness.

The same replay checks 274,960 comparisons for the equivalence and
4,037,461 predictions through lag five for the lookup rule. Of the
66,648 observed early transitions, eight require the first lookup
and 66,640 use the second. Thus both lookups matter in this model.

## Both scores can occur together

The cost of ignoring the upper score can be arbitrarily large, even
when the lower lookup succeeds. For any integers $k,q\ge1$, put
$s=5k$. There are arbitrarily long genuine finite runs where $s$ is
a strict record and the lower lookup alone predicts the next record
**$2k+1$ lags too late**.

Use the [reflected sign construction](LongReturns.md#sharpness-on-genuine-finite-runs).
Repeat the five symbols $1,0,1,1,0$, writing each symbol as $4k$
identical bits. Number the symbols from zero. At symbol $5(q+1)+1$
change the zero to a one. We need the word only through this change.
By the weight rule a first mismatch after $4d$ bits gives valuation
$10d+1$. At shift $4s$ the first mismatch occurs after $4(qs+k)$
bits, so $m_s=10qs+10k+1$.

For earlier lags $r$, compare the shifted word with the first three
symbols $1,0,1$. The following table gives the number $d$ of matching
four-bit blocks before the first mismatch.

| Lag | $d$ |
| --- | --- |
| $0\lt r\lt k$ | $k-r$ |
| $`k\le r<2k`$ | $0$ |
| $`2k\le r<3k`$ | $k$ |
| $r=3k$ | $3k$ |
| $`3k\lt r<4k`$ | $4k-r$ |
| $`4k\le r<5k`$ | $0$ |

At $3k$ the fourth symbols differ. Hence the largest earlier score
is $`F_{3k}=60k+1\lt F_s`$, and $F_1=10k+1$ even for $k=1$.
With $\rho=10k+1$, the upper lookup returns $qs+3k$, while the
lower one returns $(q+1)s+1$. Their difference is $2k+1$.
Free lifting as in the linked construction realizes any sufficiently
long finite extension, with the start allowed to vary.

The [binary replay](../../experiments/OddGreedy/longReturns.cjs)
checks all 24 choices $1\le k\le8$, $1\le q\le3$ by lifting and
scanning the resulting scores directly.
