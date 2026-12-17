# Weight twelve, degrees 22 and 23, on the half-rate grid

Use the [packed scalar setting](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
The grid is injective
of size $n=2^{30}$ over a prime field of size at least the BLS scalar
prime, with any centre and positive interleaving width. Put $k=2^{29}$,
$D=k-1$. Fix the primitive irreducible fourth-order factor $H$ over
the packed function field. Suppose the exact weight is 12, the total jet
degree $d$ is 22 or 23, and $q=\deg_{Y_4}H$ is one or two. Regular
means that $H_{Y_4}$ evaluates nontrivially. All grades are allowed.

At $A=722200000$ agreements the following **written bounds** apply
to the number of distinct regular polynomial trajectories of degree
at most $D$ on each such $H$.

| Total jet degree | Last degrees | Population ceiling |
|---:|---:|---:|
|22|1, 2|1423868705949765979887805798844552578|
|23|1, 2|1491186140998611539619884933396343513|

Both are below the required population
$R=146759943553630590310599705471681762236$ in the
[residual census](residual-synthesis.md) at 722000000 hits.
In particular these four triples are excluded at 722350000 agreements
by marking just $A$ hits. Other triples require their own bounds.
The argument uses no degree or grade exclusions from a higher hit count.

## The telescoping comparison

Mark exactly $A$ hits $I_f$ per trajectory of degree at most $D$.
Write $\Delta$ for the degree of $H$ with weights
$1,D,D-1,\ldots,D-4$ on $X,Y_0,\ldots,Y_4$. At site $a$ write
$g_a$ for the order in $T$ after substituting $X=a+T$,
$Y_0=y_a+TZ_0,\ Y_i=Z_{i-1}+TZ_i$ for $i=1,\ldots,4$.
Regularity implies
$$
 u_f=\Delta+\gamma-\sum_{a\in I_f}g_a\ge0,\qquad \gamma=A-D+4.
$$
Indeed the separant evaluates to a nonzero polynomial of degree at most
$\Delta-D+4$ and has order at least $g_a-1$ at every marked hit.

For a monomial let $t,p,s,x$ be total jet degree, derivative weight,
last exponent and number of positive-order letters with multiplicity.
Let $\mu$ be the maximum of $3t+2x$ on $H$. Use the support
$$
 (m,W,v,c,C)=(320000,236400,429500,44300,1503100),
 \quad (p,t,s,3t+2x)\le(W,v,c,C).
$$
Let $\mathcal L(d,b)$ count the monomials with an additional integer
$j\ge1$ satisfying
$$
 (p,t,s,3t+2x)+j(12,d,1,b)\le(W,v,c,C).
$$
There is no height cut. For $b\le\mu$ this bounds the sum of positive
shift sizes, since the true shift is $(12,d,q,\mu)$.
In particular **every** retained partition may use the actual degree
$d$ here. All four maxima are additive under multiplication and need
not be attained on a common term.

Apply the [signed quotient lemma](tilted-sixteenth.md#signed-quotient)
as in [the range comparison](seventeen-ranges.md#interpolation-in-each-range).
A proper section is an equation coprime to $H$ over the function field
that vanishes on the selected trajectories. Suppose $u_f\ge L$
on one range, $\eta=\gamma-L>0$, and site orders $m_a$ give every
chosen hit set total order at least $B_*$. At shift $j$ use the
actual reduced support and orders $(m_a-jg_a)_+$, thus hit total at
least $B_j=B_*-j(\Delta+\eta)$. Write $Z_j,C_j,R_j$ for support
size, sum of $Dt-p$, and total exact local rank at these orders.
If there is no proper section on any support, the lemma implies
$$
 B_j(Z_j-Z_{j+1})-C_j+C_{j+1}+\Delta Z_{j+1}\le R_j-R_{j+1}.
$$
The lemma allows negative $B_j$. Sum through the last nonempty
support. With $Z=Z_0$ the resulting necessary inequality is
$B_*Z-C_0-R_0\le \eta\sum_{j\ge1}Z_j\le\eta\mathcal L(d,b)$.
This uses exact rank cancellation. Only the first rank needs an upper
bound, from the [triangular basis](triangular-contact.md#formula)
and [lattice count](triangular-count.md).

The support gives the following exact values. Here $\rho$ is its
single-site triangular rank at $m$, and $P$ counts positive-slot
tuples under just the weight and last caps.
~~~
Z        1753989709584946821443396
sum t    455342317571838922442970832733
sum p    326377435474268076383709823019
rho      148950181260436321295628921598
P        5401277193763668762
ell      252573 = round(7Z/(9P))
~~~
Take $S=mAZ-C_0-n\rho=959954006941000796087927548125978504$ and
$\gamma=185329093$. For every grade use $b=3d$, since some term of
$H$ has degree $d$. Except for [two signed cases](#two-signed-cases)
split at $U=20100000$. For $u_f\ge U$
use uniform orders and $L=U$. For the range $u_f<U$ remove the
coefficient roots below. Every distribution on the remaining words has
variance $V>V_0=1/2000$, as shown below. Empty ranges cost nothing.
For a nonempty tight range choose the minimum-norm point $(p_a)$ of the
convex hull of hit indicators, put $\alpha=A/n$ and
$V=n^{-1}\sum(p_a-\alpha)^2$. First variation gives
$\sum_{a\in I_f}(p_a-\alpha)\ge nV$. Take
$z_a=\ell\sqrt{V_0/V}(p_a-\alpha)$ and $m_a=\lfloor m+z_a\rfloor$.
They are nonnegative since $\ell A<mn$ and give
$B_*=(m-1)A+\lfloor n\ell V_0\rfloor$.
Use the [slope estimate](weighted-curvature.md#a-bound-on-slope-changes).
Per positive tuple the increasing branch
has at most $1+y$ orders in an interval of length $y$ and the two
parities of the decreasing branch at most $2+2y/7$ in total.
Integrating the slope changes bounds the nonlinear rank debit by
$P(9z_a^2/14+3|z_a|)$. The linear slope terms cancel,
$\sum z_a^2=n\ell^2V_0$ and $\sum |z_a|\le n\ell/30$.
Thus with $L=0$ the available weighted surplus is at least
$$
 T=S+(\lfloor n\ell V_0\rfloor-A)Z
       -nP(9\ell^2 V_0/14+\ell/10).
$$
Put $Y=\mathcal L(d,3d)$. The two margins are
$\lfloor(S-(\gamma-U)Y)/(mZ)\rfloor$ and
$\lfloor(T-\gamma Y)/(mZ)\rfloor$. Each positive margin gives one
proper section covering the corresponding range.

| Degree | $Y$ | Uniform | Weighted |
|---:|---:|---:|---:|
|22|5808313773652082172575191128|448|1800|
|23|5738200964233969792207104833|21088|24951|

## Uniform variance implication

Choose the shortest positive-slot monomial of weight 12 with nonzero
coefficient $B(X,Y_0)$, and write $r$ for its length. Then
$12\le 3r+q$ forces $4\le r\le12$. Remove at most $d-r$ roots
of $B(X,f)=0$. Group primitive factors by multiplicity as in
[the Newton calculation](nine-ranges.md#one-coefficient-and-its-newton-polygons),
writing $B=c_B(X)\prod F_i^{\lambda_i}$ with squarefree groups of
ordinate degrees $d_i$. Keep $d_i\ge2$, listing $\lambda_i$
exactly $d_i$ times in $\pi$. Write $d_0=r+\sum\pi$. The top
ordinate term of this coefficient gives
$$
 d_0\le r+\deg_{Y_0}B\le d,\qquad
 3d_0+2r\le3(r+\deg_{Y_0}B)+2r\le\mu.
$$
Set $e=\Delta+12-dD$, $E_i=\deg_{(1,D)}F_i-d_iD$, and
$E=(d-r-\deg_{Y_0}B)D+e-\sum_{d_i=1}\lambda_iE_i$.
The coefficient has height at most $(d-r)D+e$, so the sum of its
content orders $h_a$ plus the retained $\sum\lambda_iE_i$ is at
most $E$. Subtract the through-mark contributions of discarded groups
from $g_a$, taking positive part to get $g'_a$. Each such group
costs at most $D+E_i$ before multiplicity by evaluation on each
nonroot. Therefore any distribution on these words, with $p_a=\Pr(a\in I_f)$, satisfies
$$
 \sum p_ag'_a\ge(d_0-1)D+A-8+E-\mathbb E u_f .
$$
The constant $-8$ is $4-12$.

The [translated weight-twelve bands](higher-weights.md#reducing-five-weights-to-one-calculation)
bound $g_a\le j+u+r-L_r(u)$
for each translated coefficient term of parameter and ordinate exponents
$u,j$. The replay checks the forbidden-row spans with 155 columns,
75 bands and 228 targets. Use the Newton polygon calculation above,
including intermediate points for single primitive
packets. If $a_i$ sums clipped root valuations, $C_{ij}$ sums
their pairwise minima excluding the diagonal equal indices, and
$x_0=\sum\lambda_i a_i$ on retained groups, the local ceiling is
$g'=x_0+h+r-\max_{(b,z)}(L_r(h+b)-z)$, where $(b,z)$ encodes
a Newton term of exponents $(b,x_0+z-b)$ before content.
Each group uses all packets of $u+v$ roots of valuation $u/(u+v)$
for coprime positive $u,v$, plus zeros and ones. At fixed orders and
ceiling, dominated pair charges can be dropped by nonnegative prices.

With $M=10^9$, `nr.row` checks the endpoints and interior minimum of
$$
 c_0+s_0 p+Qp^2+\sum z_{ij}C_{ij}+p\sum b_i a_i+Mh-Mp g'\ge0
 \quad (0\le p\le1).
$$
Only $s_0$ may be negative. On a run of constant Newton loss increasing
$h$ increases this expression by $M(1-p)$ per step. Evaluation
costs $\sum p_a a_i\le d_iD+E_i$. Resultants and discriminants cost
$\sum C_{ij}\le d_i(d_j-\epsilon)D+(d_j-\epsilon)E_i+(d_i-\epsilon)E_j$
with $\epsilon=1_{i=j}$. These are the clipped valuation bounds of
[the primitive group argument](newton-half.md#charges-and-dual-check).
The checker requires each height coefficient at most
$M\lambda_i$. Summation thus gives
$\mathbb E u_f\ge B_\pi-3-(Q/M)nV$, where $B_\pi$ is the
[weight-nine intercept](nine-ranges.md#price-verification) at the current $A$.
Explicitly, subtract from $(d_0-1)D+A-5$ the quantity
$$
 \frac{nc_0+s_0A+Qn\alpha^2+
 D\sum z_{ij}d_i(d_j-\epsilon)+D\sum b_i d_i}{M}.
$$
Replacing the constant $-5$ with $-8$ accounts for the subtraction of three.
This forces
$V>V_0$ on the tight range whenever $B_\pi-3-(Q/M)nV_0-U>0$.

The two independent partition enumerations agree. They either strip
singletons from all ordinary partitions of every possible coefficient
degree or generate the retained partitions directly.
We allow all retained degrees $4\le d_0\le23$. Of 1148 patterns,
1146 use the moment calculation with the following margins rounded down.

| Retained degree | Patterns | Compressed tests | Minimum |
|---|---:|---:|---:|
|4 through 21|721|145615|22524911|
|22|197|70401|1280802|
|23|228|98164|42690|

The [verifier](../../../scripts/probes/fourth_order_lists/early_twelve.py)
checks every price vector against the weight-twelve states. It takes
existing rows from the data files for [weight nine](nine-ranges.md),
[the signed tests](signed-7225.md), [higher weights](higher-7224.md)
and [the length bands](higher-weights.md). Where necessary it computes
individual discriminant prices by the weight-nine rule.
At $r=12$ for the five partitions
$$
 (1,1,4,4),\quad(2,2,3,3),\quad(5,5),\quad(1,1,1,4,4),\quad
 (1,1,1,1,1,3,3)
$$
take the length-ten row in
[higher_weights.json](../../../scripts/probes/fourth_order_lists/higher_weights.json)
and increase $s_0$
by $2M$. Indeed $L_{12}(u)\ge L_{10}(u)$ for all $u$, so at
the same content and Newton data the ceiling increases by at most two.
All these local inequalities and the resulting global margins are also
rechecked directly at length twelve.

## Two signed cases

Handle both exceptions directly on all trajectories after removing
coefficient roots, without splitting by deficit. They have $r=8$ and are exactly
$\pi=1^9 2^3$ and $1^6 3^3$, in multiplicity notation. Both have
$d_0=23=d$, so no singleton group or additional ordinate degree is
possible. Use the two degree-23 signed rows from
[higher_7224.json](../../../scripts/probes/fourth_order_lists/higher_7224.json)
with the support doubled to $(100000,84026,135988,16964)$ in order, weight,
degree and last exponent. There is no grade cap. Here is the application
of the [signed comparison](signed-7225.md#signed-rows-and-population) with the new weight and hit count.

For each group of degree $t$ write $I$ for the indicator that the
fibre has multiplicity $t$ at the mark. At such a site its leading
coefficient $A_t$ is a unit and $-A_{t-1}/(t A_t)$ specializes
to the mark. Remove at most one trajectory equal to this mean per group.
Otherwise $tA_t f+A_{t-1}\ne0$ has degree at most $D+E_i$. Counting
its zeros at marked full fibres and allowing all unmarked sites gives
$\sum I_i\le n-A+D+E_i$ provided any trajectory remains.
The local indicator is $1$ exactly when the clipped order plus the
sum of packet second coordinates is the group degree.

Use $Z_s,P_s,B_s,R_s$ for count, sums of $t,p$ and local rank
of the ungraded support, with primes after subtracting $12,23,q$
from the respective caps. Set $Y_s=Z_s'$,
$z=R'_s(m_s)-R'_s(m_s-1)$, $m_s=100000$, and
$$
 F_0=m_s A(Z_s-Y_s)-D(P_s-P'_s)+B_s-B'_s+
 (23D-12)Y_s-n(R_s(m_s)-R'_s(m_s)).
$$
The unrestricted positive-length ranks are exact by the equality proof
for the [triangular basis](triangular-contact.md#optional-equality-proof). By convexity
$R_s'(m_s-g_a)\ge R_s'(m_s)-zg_a$, extending by zero below zero.
The single-step signed quotient therefore succeeds if
$F_0+eY_s>z\sum_a g_a$.

For the two partitions in order use the following integer price vectors
for $C_{11},C_{12},C_{22},I_1,I_2,h$ in increasing multiplicity order.
~~~
62499996  0  198211885  0  478576217  1000000000
99999996  0  302378552  0  697621439  1000000000
~~~
Use the least nonnegative integer intercept such that the intercept
plus these charges dominates $Mzg_a/Y_s$ for every local state. This
is computed from the ceiling above on all groups. Equal-loss runs are
safe because $z\le Y_s$. The height coefficients are at most
$M\lambda_i$. Since $d_0=d$, the sum of content orders and weighted
group heights above $d_iD$ is at most $e$. Thus with $B_0$
denoting the intercept times $n$ plus the non-height parts of the pair
and full-fibre bills, it suffices to have $MF_0>Y_s B_0$.
The floors after subtracting and dividing by $MY_s$, in last degree
order one and two, are **1545262, 1675158** for the first partition
and **82406031, 82535927** for the second. No centred polynomial or
nonvanishing alternative is used. The signed section
fits the degree and weight caps of one of the telescoping sections.

## Population and replay

Both the chosen coefficient and its partition depend only on $H$.
Thus we need at most two proper sections for the entire population,
or just one in either signed case. The roots of the coefficient and
possible group means cost at most $2d$ additional trajectories.

Apply the [regular differential cut](primary-w-half.md#regular-proper-sections)
with filtration $(d,13)$ and total auxiliary caps $(2v,2W)$.
Here $d\ge13$, the auxiliary levels are below $k-2600$,
$6A\ge n,\ 10(A-k)\ge n$, and the charges are below the
characteristic. The table at the start uses
$$
 2d+\left\lceil (8/3)(k+80)^3\phi(d,12;2v,2W)\right\rceil.
$$

To regenerate the triangular counts, shifted masses, weight bands,
partitions and local price checks, run

    python3 -B scripts/probes/fourth_order_lists/early_twelve.py --full

Without `--full` the verifier uses recorded counts for the two
interpolation margins and recomputes the population ceilings.
