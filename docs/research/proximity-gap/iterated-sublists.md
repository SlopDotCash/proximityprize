# Iterating the overlap inequalities

For length $n=2^{30}$ and degree bound $D=2^{29}-1$ over the BLS
scalar field, suppose more than
$B=\lfloor p_{\rm BLS}/2^{128}\rfloor=154095187621958656428822154526901524485$
distinct messages have at least **549,453,955 agreements** with one
received word. Let $r,s$ denote the affine dimensions of the messages
and monic complementary locators, respectively. Then
$$
 r+s\ge132,\qquad r+s=132\implies 61\le r\le71.
$$
The [overlap argument](overlapping-sublists.md) already proves the
sum bound. A single additional line below eliminates its two extreme
splits. The [product-rank bounds](locator-product-rank.md) therefore
apply on the eleven remaining splits. These statements hold on every
injective grid at every positive finite interleaving width and for
every choice of the specified number of marks.

Iteration gives the following sufficient agreement counts for
$M\le B$ under a cap on $r+s$.

| Cap | Earlier overlap bound | Default check | Deeper check |
|---:|---:|---:|---:|
| 131 | 547314799 | 547119957 | 547115868 |
| 132 | 566597577 | 557913731 | 557709030 |
| 133 | 599391568 | 580409238 | 580409238 |
| 134 | 652706105 | 633236802 | 633236802 |

These are written bounds with exact numerical certificates. They do
not control larger dimension sums or determine the first failure.

## The two inequalities

Use the [weighted row families](overlapping-sublists.md#weighted-overlap-inequality)
with rank caps $r+1,s+1$. Divide site weights by the ordered crossing
lower bound $g$ so that each ordered crossing has weight at least one.
Let $a_i,b_i$ be active hit and miss weights of label $i$ and $a,b$
their means. For $M\ge2$, both weights are at least one and
$a_i+b_i=a+b$ is constant. Write
$$
 C=\binom{r+s}r,\qquad L=\binom{r+s-1}{r-1},\qquad R=C-L.
$$
Seek nonincreasing convex piecewise linear functions $G_{r,s}$ on
$[1/s,\infty)$ satisfying $M G_{r,s}(b/s)\le C$. Interchanging the
families also gives $M G_{s,r}(a/r)\le C$. For use on singleton
children require $G_{r,s}(1/s)\le C$.

For $r,s\ge2$, let $U=G_{r-1,s}$ and $V=G_{s-1,r}$. Then
$$
 Ma U(b/s)\le L(a+b),\qquad Mb V(a/r)\le R(a+b).                 \tag{1}
$$
Indeed take a supporting line $j-ct$ of $U$ at $b/s$, $c\ge0$.
For each active site, the child consisting of labels hitting that site
has first rank cap reduced by one. Its own active misses are bounded
above by the inherited misses. The sum over its labels of
$j-c b_i/s$ is therefore at most $L$, also for singleton children
by $b_i\ge1$. Multiply by the site weight and sum. The result is
$jMa-(c/s)\sum_i a_i b_i\le L(a+b)$. Since
$\sum_i a_i b_i=Mab-\sum_i(a_i-a)^2$, this gives the first inequality.
Exchange families for the second.

In particular if a common line $\ell(t)=j-ct$ is available for
both children, then
$$
 M\ell(\min(a/r,b/s))\le C.                                     \tag{2}
$$
If $a/r\ge b/s$ use the first inequality with $a\ge L(a+b)/C$.
Otherwise use the second with $b\ge R(a+b)/C$.

## A direct certificate for the adjacent agreement count

Take $\ell(t)=8/3-2t$ for rank sums at least four. At $r=1$ the
[rank-one argument](overlapping-sublists.md#proof-by-sublists) gives
$M\le s+1$, $b\ge M-1$ and $a\ge1$. Thus for $s\ge3$ it suffices
to check
$$
 3s(s+1)-8Ms+6M(M-1)\ge0.
$$
The discriminant in $M$ is $-8s^2+24s+36<0$ for $s\ge5$.
The cases $s=3,4$ follow by substitution. Exchange families when
$s=1$.

For $r=s=2$, $M\le6$. When $M=4$ choose a minimal dependent
subset of the four first-family rows on active sites. Its size
$d$ is three or four by the crossing property. For a row in this
subset let $S$ be its support of weight $w$. The other $d-1$
supports cover $S$ by dependence. Each intersects $S$ in weight
at most $w-1$, since the corresponding second-family row is
disjoint from that support and crosses $S$ in weight at least one.
Thus $w\ge(d-1)/(d-2)$. For $d=4$ each row has weight at least
$3/2$. For $d=3$ three have weight at least two and the fourth
has weight at least one. Each support lies in the misses, giving
$b\ge3/2$ in both cases. Likewise $a\ge3/2$.

For $M=2,3$ use $a,b\ge1$. For $M=5,6$ the old line $2-t$ gives
$\min(a/2,b/2)\ge4/5,1$ respectively. These bounds verify the new
line in every case. Equation (2) propagates it to all larger sums,
since the line is at most $8/3$ and the child binomials are at least
four in this induction.

For Reed–Solomon lists put $g=A-D$ and replace the minimum in (2)
by the upper bound
$$
 t=\min\left(\frac A{rg},\frac{n-A}{sg}\right)
$$
from the [message and locator rows](overlapping-sublists.md#reedsolomon-lists).
At $A=549453955$, the new line gives population ceilings
$145411993007780447852255567672255978203$ and
$150969091259621356794097512090686097355$ at $(60,72)$ and
$(72,60)$ respectively. Both are below $B$.

## Convex bounds for individual rank pairs

Take $P=10^{10}$. Each point $(x,m)$ in the verifier prescribes the
upper bound $G_{r,s}(x/P)\le C/m$. Use the lower convex hull of these
points in coordinates $(x/P,C/m)$ and a constant tail of height one.
Equal abscissas retain the smallest ordinate. The resulting function
is nonincreasing and convex. Between vertices $(x,i),(y,j)$ its value
at an unscaled argument $t$ is
$$
 \frac{C\big(jy-ix-(j-i)Pt\big)}{ij(y-x)}.
$$
The verifier checks equality at every vertex and the upper inequality
at every input point. Rounding an abscissa downward is conservative.

For $r=1$ take $x=\lfloor P(m-1)/s\rfloor$ for $2\le m\le s+1$.
For $s=1$ the constant one suffices. At $(2,2)$ the preceding
argument supplies $(x/P,m)=(1/2,3),(3/4,4),(4/5,5),(1,6)$, with
the first point also covering $M=2$. These functions all meet the
singleton allowance.

For other pairs include $(\lfloor P/s\rfloor,1)$. For each proposed
population $m\ge2$ test $t=b/s\ge1/s$. If $mU(t)\le L$, allow
the proposal. Otherwise (1) requires
$$
 a\le a_* = \frac{Lst}{mU(t)-L},\qquad
 a_*\ge1,\qquad mstV(a_*/r)\le R(a_*+st).                         \tag{3}
$$
The last comparison is easiest at the largest allowed $a$.
A failed test rules out every smaller $t$ as well. Indeed scaling
$a,b$ up by the same factor preserves (1) by monotonicity. Any
larger population would also have to pass the test for $m$.

Search the ticks through $P$ by bisection, starting at
$\lfloor P/s\rfloor$ and increasing the lower endpoint only after
a failed test. Thus the final lower endpoint $x$ satisfies $x/P\le b/s$
for every population at least $m$. Add $(x,m)$. For efficiency,
above total dimension 16 (18 in the deeper check), group the consecutive
populations $m$ through $m'=\min(C,m+\lfloor m/90\rfloor)$.
Test only $m$ and add $(x,m')$. For each actual size in this group
the function at its true argument is at most $C/m'$ as required.

## Propagation and replay

For each line $(j-ct)/d$ in the verifier at depth $T$, check it lies
below every hull at sum $T$ with $r\ge2$, including the constant
tail. Check the rank-one boundary directly using
$(j s-c(m-1))m\le ds(s+1)$ for $T-1\le s\le133$ and
$2\le m\le s+1$. The other boundary uses $t\ge1$. The verifier
also requires $j\le dT$ for singleton children. Thus (2) propagates
each line through dimension sum 134. For a cap one can enlarge the
two rank allowances to reach that sum.

The [integer verifier](../../../scripts/probes/probe_iterated_sublists.py)
combines the lines with the original overlap bound. It checks every
split at each cutoff and verifies that one fewer agreement still
leaves some split above budget for this test. Each bound is
nonincreasing in the agreement count. A failed numerical test
does not supply a list.

    python3 -B scripts/probes/probe_iterated_sublists.py
    python3 -B scripts/probes/probe_iterated_sublists.py --deep
