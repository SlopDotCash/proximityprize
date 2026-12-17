# Predicting Taylor coefficients along the challenge line

At each site put the labels into groups. In one group a single
rational formula in the challenge must predict the message value.
Then split the group into smaller groups, each with a formula for
the first derivative. Repeat for the second Taylor coefficient and
beyond. There can be arbitrarily many groups, and the grouping at
one site can be unrelated to the grouping at any other site.

How concentrated can these predictions be? Count one unit when two
independently chosen labels follow the same first edge, another for
the next common edge and so on. The sum over all the sites of the
expected count is essentially bounded by the degree of **one**
message. For constant predictions and two different messages this
would just count roots of their difference with multiplicity.
Here messages can repeat, and a common prediction can give different
values at every label. There need be no roots of the difference at all.

Two ingredients make this work. Within a determinant, divide out the
first predicted coefficient before counting the next one. Across
determinants, choose a basis in order of how often a row meets other
rows. The [surface count](mca-surface-sections.md) on every subset
ensures that the basis captures at least its share of these meetings.
This avoids a loss proportional to the fraction of exceptional labels.

## 1. A bound for arbitrary predictions

Use the BLS scalar prime $p$, $n=2^{30}$, $d=2^{29}-1$,
$A=553650579$. Suppose one received pair has $M$ genuinely bad
distinct challenges $t_i$, with polynomial witnesses $f_i$ of
degree at most $d$ and at least $A$ hits each. We will give hypotheses
on $M$ below. Any injective grid works. The field of coefficients may
be extended to $C=\overline{\mathbb F}_p$ for the calculations.

At each site $x$ choose a rooted tree of depth at most $K$. A node $v$
of depth $h\ge1$ carries a set of labels $S_v$ and a rational function
$R_v$ whose numerator and denominator have degree at most $q$.
Sibling sets are disjoint and child sets are contained in their
parents. The root has all labels. Labels may stop at any stage.
Require
$$
           f_i^{[h-1]}(x)=R_v(t_i)\qquad(i\in S_v)
$$
with nonzero denominator. The brackets denote Hasse derivatives, so
these are the successive Taylor coefficients. Every choice can be
made after seeing all the data. Write $m_v=|S_v|$, and in sums omit
roots. Define the energy
$$
                    \mathcal E=\sum_x\sum_v (m_v/M)^2 .
$$

For positive integers $a,b$ put $N=(a+1)(b+1)$ and $W=a+1+Kqb$.
Suppose every subset $I$ of the labels has rank at least $N|I|/M$
over $C(X)$ in the array
$$
             (t_i^e f_i(X)^u)_{i\in I,\ 0\le e\le a,\ 0\le u\le b}.
                                                               \tag{1}
$$
Then
$$
                \boxed{\mathcal E\le {W\over N}(db+nK).}       \tag{2}
$$
The sites of the trees need not even be the agreement grid. One may
use any finite set of distinct physical points, replacing $nK$ by
the sum of the separate depth caps, and $K$ by the largest depth.

For $M>\lfloor p/2^{128}\rfloor$, the following bounds follow from
the [surface rows argument](https://github.com/SlopDotCash/proximityprize/blob/f55617ede700e4383fed69352f12dfa7b998752c/docs/research/proximity-gap/mca-surface-rows.md)
on the main branch. That geometric result is a written input.

| $K$ | $q$ | $b$ | $a$ | Upper bound on $\mathcal E-d$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | $10^{12}$ | $2\cdot10^{24}$ | 0.000806 |
| 1 | $10^6$ | $10^{10}$ | $2\cdot10^{26}$ | 0.081 |
| 1 | $10^6$ | $10^7$ | $2\cdot10^{21}$ | 57 |
| 1 | $10^{12}$ | $10^8$ | $2\cdot10^{28}$ | 8.054 |
| 1 | $10^{18}$ | $10^6$ | $2\cdot10^{30}$ | 806 |
| 2 | 1 | $10^{12}$ | $2\cdot10^{24}$ | 0.002148 |
| 128 | 1 | $10^{12}$ | $2\cdot10^{24}$ | 0.172 |

### Why the rank hypothesis holds

A sufficient set of conditions for these choices is
$$
 a\ge 2n+65,\quad a\ge 65b,\quad b\ge2,\quad M\ge65N,
 \qquad p>4b(b-1)d.
$$
If a set of rows has rank $s<N$, take $j=\lfloor s/(a+1)\rfloor$.
For $j=0$ the Vandermonde columns give $|I|=s$. Otherwise
$1\le j\le b$. There is a nontrivial equation of bidegree at most
$(a,j)$ on $I$ since $(a+1)(j+1)>s$. By Section 6 of the surface
rows proof, writing $l=\max(2,j)$,
$$
 |I|\le l(n-A+1)+(a+l)\max(64,10(l-1))\le65j(a+1)\le65s .
$$
For the middle comparison use $l\le 2j$, $\max(64,10(l-1))\le64j$
and $2n+64l\le a+65$ when $j=1$ under the displayed lower bound
on $a$. For $j\ge2$ use $l=j$ and $n+64j\le a+65$ if available,
or the sharper $\max(64,10(j-1))\le32j$, giving
$n+32(a+j)\le65(a+1)$. This proves (1), including full rank on
the whole family. The argument also works on subfamilies much
smaller than the prize budget by reducing the rectangle.

## 2. The determinant remembers each common prefix

Fix a basis of $N$ rows of (1), and let $r_v$ count its rows in
$S_v$. The determinant is a nonzero polynomial of degree at most
$dNb/2$. Fix one site $x$, and write $Z=X-x$. Expand the determinant
in minors along its groups of rows, leaving any unassigned rows aside.

At a node the current polynomial $g_i$ on each row is the residual
after removing the earlier coefficients and dividing by the
corresponding power of $Z$. Thus on this group
$$
                 g_i=R_v(t_i)+Z g_i^{\rm next}.
$$
A minor entering this node has columns $t_i^e g_i^u$ with
$u\le b$, $e\le a+(h-1)qb$. Write $R_v=P/Q$.
Multiply its rows by the nonzero constants $Q(t_i)^b$.
Each column now expands into a sum of
$$
          Z^j (g_i^{\rm next})^j\binom uj
                   t_i^e P(t_i)^{u-j}Q(t_i)^{b-u+j}.
$$
Expanding in powers of $t_i$ yields columns indexed by $(j,e')$
with $j\le b$, $e'\le a+hqb<W$. Equal pairs make the entire minor
zero. Thus in each surviving term the $r_v$ pairs are distinct,
and the extracted order at this node satisfies
$$
                r_v^2\le W\left(2\sum j+r_v\right).             \tag{3}
$$
Indeed for an exponent $j$ there are at most $Wj$ strictly smaller
first exponents and $W(j+1)$ weakly smaller ones. Summing both
counts over the rows counts every ordered pair once in total.

Only now expand the remaining minor along its child row groups.
The polynomial entries have precisely the required form for another
step. This ordering keeps the distinctness constraint at the parent
even when its children reuse exponent pairs. Induction shows that
$2W$ times the determinant order at $x$ is at least
$\sum_v(r_v^2-Wr_v)$. There is no division by a function that vanishes
at the site. Cancellation between terms can only raise the order.
At each depth the row groups are disjoint. Summing over all sites
and using the degree bound gives
$$
                       \sum_{x,v} r_v^2\le WN(db+nK).           \tag{4}
$$

## 3. Put back the rows outside the basis

Give label $i$ weight $w_i=\sum_{x,v:i\in S_v}m_v$. Greedily take
independent rows in decreasing weight order, resolving ties arbitrarily.
The result is a basis by (1). For every integer $j\ge0$ this basis
contains exactly the rank of the set $\{i:w_i>j\}$ in that set.
Every rejected row in this prefix was spanned by earlier ones, so
the selected prefix is both spanning and independent.

Summing the lower bounds (1) over thresholds and then counting by
nodes gives
$$
        N\sum_{x,v}m_v^2=N\sum_i w_i
        \le M\sum_{i\ {\rm chosen}}w_i=M\sum_{x,v}m_vr_v .
$$
Cauchy–Schwarz and (4) now give (2). In particular we used only a
single basis, though in general the basis depends on all the
partitions at all physical points.

## 4. How much remains unpredictable?

Consider $K=1$ and keep two groups per site. Take $A$ designated hits
per label for the first group and, among the other sites, every match
to one further rational prediction of degree $\le10^6$ per site for
the second. If $c$ is the average number of second matches then
$$
                A^2+c^2\le n\mathcal E<n(d+0.081).
$$
Consequently some label has at least **541645** sites escaping both
formulas, counting a pole of the extra formula as unavailable.
In fact at most $65(2\cdot10^{26}+1)(10^{10}+1)-1$ labels can fail
this test, by applying the same proof to that subfamily. The formulas
remain fixed when taking the subfamily. The conclusion permits the
extra formulas to depend on the entire family.

The exception bound here can exceed four fifths of the budget.
To control the proportion of labels, use the smaller rectangle with
$b=10^7$ and $a=2\cdot10^{21}$. Now $n(d+57)$ in place of
$n(d+0.081)$ guarantees **541586** escapes, with fewer than
$65(2\cdot10^{21}+1)(10^7+1)<(B+1)/10^8$ possible exceptions.
Here $B=\lfloor p/2^{128}\rfloor$. Thus the second guarantee holds
for more than $99.999999\%$ of the labels at once.

For $K=2$ suppose the first edge marks the $A$ hits. At the next
level try one affine derivative prediction per site. If it succeeds
on a fraction $u$ of all marked incidences, then
$$
       A^2(1+u^2)\le n\mathcal E<n(d+0.002148).
$$
Thus $u<0.939$. This latter estimate is weaker than specialized
derivative interpolation. What it adds is simultaneous charging
of all branches to any prescribed depth, including events outside
the marked sets.

The limitation is visible in (2). When a group splits into many
small parts, their sum of squares can be arbitrarily small compared
with the square before the split. In particular the known first
hit layer consumes only about $53.17\%$ of the degree if balanced
across sites. We have no deduction that every agreement family must
make up the difference at later layers.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaPrefixEnergy.lean)
checks the distinct exponent count, threshold summation and transfer
from the greedy basis given its weighted bound. The determinant
expansion, the application of the surface estimate and the greedy
rank argument are written. The [verifier](../../../scripts/probes/probe_mca_prefix_energy.py)
uses exact rational arithmetic for the table and consequences.
