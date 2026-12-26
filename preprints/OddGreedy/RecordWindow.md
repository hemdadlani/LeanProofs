# A shorter search for early records

Use the [next record rule](LongReturns.md#the-exact-next-record-index)
and its odd-integer hypothesis. Only test residues
$1\le r<s$ with $10r+m_r\le m_s$. Indeed the positive difference
$F_s-F_r$ must be a multiple of $10s$, hence at least $10s$.
In particular $m_s\le10$ forces the next index to be $b$ if reached.

If the next record $j<b$ is reached, put $g=\gcd(s,j)$ and
$r=j\bmod s$. The tie gives $m_r=F_s-10j$. The earlier
[gcd bound](LongReturns.md#predicting-returns-after-a-record)
gives $m_s\le10(j-g)-2$, so $m_r\le10(s-g)-2$. Thus
$b-j=1+\lfloor m_r/10\rfloor\le s-g$.

The [finite replay](../../experiments/OddGreedy/longReturns.cjs) through
lag five checks 3,991,128 observed transitions. Of 66,648 early
transitions, 21,938 attain equality in the window bound. This tests
the reflected words, without claiming an infinite odd-integer run.
