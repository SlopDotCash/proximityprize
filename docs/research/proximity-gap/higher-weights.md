# A simultaneous estimate at weights eleven through fifteen

For $n=2^{30}$, $D=2^{29}-1$ and $A=722000000$, use one centre,
any injective grid over a prime field with $p\ge P_{\rm BLS}$ and
any positive interleaving width, [packed into scalars](coupled-incidence.md#1-fields-degrees-and-the-primary-input).
Consider a primitive fourth-order equation irreducible over the
function field, of derivative weight $11\le w\le15$ and total jet
degree $d\le21$. The number of distinct polynomial trajectories of
degree at most $D$ with nonzero separant and at least $A$ agreements
is at most
$$
 5057924775576932469410396431723440829 .
$$
This written bound holds simultaneously for **all** admissible
last degrees. It imposes no extra contact or discounted degree
assumption. For $d\le11,14,21$ we use at most $2,3,4$ proper
sections respectively, plus at most $d-3$ exceptions.

## Reducing five weights to one calculation

Choose a shortest positive-slot monomial of weight $w$ whose
coefficient $B(X,Y_0)$ is nonzero. Its length $r$ satisfies
$\lceil w/4\rceil\le r\le w$. For each translated term
$T^uZ^j$ of $B$ at $(a,y_a)$ the forward order satisfies
$$
 g_a\le j+u+r-L_r(u).
$$
Use the [weight-ten bands](ten-ranges.md) through length 10 and
the following additional entries in order of increasing $u$.
Entries from $u=r$ on are zero.

| $r$ | $L_r$ |
|---:|---|
| 11 | 11, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1 |
| 12 | 12, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1 |
| 13 | 13, 7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1 |
| 14 | 14, 7, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1 |
| 15 | 15, 8, 5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1 |

Indeed a violation in [translated coordinates](leading-misses.md#a-weight-layer-of-the-last-coefficient)
at degree $j+r$ and weight minus parameter exponent $w-u$ requires
$V$-weight strictly above $w-L_r(u)$. Expand all such columns up
to weight $w$, without imposing a last-degree cap. Put $h_0=V_0=1$
since degree is fixed. All rows of $h$-weight below $w-u$ or of
weight $w$ and length below $r$ vanish. The verifier checks that
these rows span every target row of weight $w$ and length $r$.
This applies to all $u<r$. For $u\ge r$ the weight cap suffices.
In the elimination each pivot, the row multipliers used to clear a
pivot and the common divisors removed from nonzero rows are units
where needed. In particular the pivot, the multiplier of the row
being reduced and the removed divisor all have absolute value
strictly between 0 and $2^{200}$.

| $w$ | Number of monomials through $w$ | Band checks | Target rows checked |
|---:|---:|---:|---:|
| 11 | 121 | 63 | 170 |
| 12 | 155 | 75 | 228 |
| 13 | 194 | 85 | 286 |
| 14 | 241 | 99 | 367 |
| 15 | 295 | 114 | 452 |

## Accounting for contact and width

Write $\Delta=dD-w+e$ for discounted degree and
$\gamma=A-D+4$. Mark exactly $A$ hits of each trajectory and put
$u_f=\Delta+\gamma-\sum_{a\in I_f}g_a\ge0$ as in
[the weight-nine comparison](nine-ranges.md#one-coefficient-and-its-newton-polygons).
Remove the at most $d-r$ roots of $B(X,f)=0$. Its height is at
most $(d-r)D+e$. Use the same partition $\pi$ by multiplicity of
primitive factors with degree-one groups removed, and put
$d_0=r+\sum\pi\le d$. In the notation of that comparison the
lower bound on expected adjusted contact becomes
$$
 \sum_a p_a g'_a\ge(d_0-1)D+A+4-w+E-\mathbb E u_f.
$$
All of the weight dependence here is in $4-w$. The Newton polygons,
including intermediate points on edges appearing in a single
primitive group with one copy before multiplicity, are determined
by the partition and the verified length band. Consequently if the
[price check](nine-ranges.md#price-verification) outputs intercept
$b$ for weight nine and variance coefficient $Q$, then
$$
 \mathbb E u_f\ge b-6-QnV
$$
for every distribution on these trajectories. Indeed $w-9\le6$.
This is the only change to that moment calculation.

For the support $(320000,235968,429120,43904,1510720)$ use the
[eight-interval rank estimate](nine-ranges.md#occupied-orders-in-eight-intervals)
and the [successive deficit ranges](nine-ranges.md#successive-deficit-ranges)
of the same proof. Use shifts $(d_0,11,1,\max(3d_0,15))$ in degree,
weight, last exponent and grade. The true shifts dominate these
because any selected term has at least three positive letters.
Thus the mass paid for all positive shifts is an upper bound even
if $w>11$ or the last degree is greater than one. The deficit
estimates use one common marking per word throughout.

The verifier includes even the extra pairs $(r,\pi)$ allowed by
$3\le r\le15$ and $r\le d_0\le21$ without imposing any particular
weight. There are 981 rows and 190959 compressed local tests. It
uses 421 stored weight-nine rows and
[seven additional rows](../../../scripts/probes/fourth_order_lists/higher_weights.json).
For the rest it computes the individual discriminant prices by the
same rule as at weight nine. Every price is checked against the
actual local states. The minimum floors for the normalized
interpolation and moment margins are 111 and 10010 respectively.
The maximum number of sections through retained degrees 11, 14 and
21 is respectively 2, 3 and 4. No signed comparison is needed.
The partition and retained degree depend only on the equation, so
the sections are counted once for that partition.

Finally for $t$ sections apply the
[regular population charge](primary-w-half.md#regular-proper-sections)
with first filtration $(\max(d,w+1),w+1)$ and the sum of the second
pairs. The bound is
$$
 \left\lceil Q_3\phi(\max(d,w+1),w;429120t,235968t)\right\rceil+d-3 .
$$
All levels lie below $k-2600$. Maximizing over the table gives
the stated bound. The [verifier](../../../scripts/probes/fourth_order_lists/higher_weights.py)
checks it with assertions enabled.

    python3 -B scripts/probes/fourth_order_lists/higher_weights.py
