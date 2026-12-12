# How much can two reserved fibers do together?

The [two-derivative witness](mca-derivative-pole.md) uses disjoint groups
of 1,700 sites, each on just one fiber. That raises a natural objection.
A single label could collect 1,000 agreements on one fiber and 701 on
the other. Rearranging the received values might gain another agreement
for enough labels to beat the proposed witness.

For the specified population of messages the answer is **no**. Even if
both received rows on both fibers are arbitrary and each label can use any
mix of sites, the first failure for this model is **520,091,997 errors**
at BLS. We prove an upper bound by turning a shared label into a line in
the plane of two derivative values. The key fact is that every such line
has a much smaller population than the whole image. The argument covers
the direction parallel to a level set of the difference, where the first
counting argument gives no information.

The [overlap argument](mca-rigid-projections.md) allows arbitrary received
values on the whole domain under an interpolation hypothesis. The
[phase-sensitive count](mca-phase-collisions.md) removes the population
cap and changes the crossing.

## The model and the quantifiers

Use exactly the old received pair, masks, and polynomial messages of
[the construction](mca-derivative-pole.md#building-the-projections).
In particular $m=2^{22}$, $n=256m$, $k=128m$, and the two fibers are
$Y=\pm1$. Fix one phase satisfying the projected sum bound there, and put
$$
 S=62506624293440530117808311279234332.
$$
Allow any subfamily whose two sets of distinct amplitudes have sizes
$K_+,K_-$ with $K_++K_-\le S+1$. There is such a family with sum at
least $S$. Add masks until the sum first reaches or exceeds $S$.
One mask adds at most two values. On the old sites each message has
**exactly** $t=132m-1$ agreements. Indeed the discrepancy is the product
of $H$ and $L_T$ divided by the common denominator, which has no zero
on the old sites. The second row there is zero.

Vary the two received rows on the reserved fibers freely. Count a
challenge if some allowed message gives a bad witness with at least
$t+g$ agreements. Equivalently it gives at least $g$ hits on the
reserved fibers including one where the second row is nonzero.
For necessity, otherwise the message and the zero polynomial jointly
explain every hit. For sufficiency, include the old hits, which
force the second polynomial to vanish. The translation construction
already gives failure at $g=1700$. We prove safety at $g=1701$.

The population condition is material. The result does not bound other
messages, other centers off the reserved fibers, or a larger population
in a winning phase. It is a converse to the reuse step of this construction.

## Lines in the amplitude plane

Apply invertible affine maps to the two amplitude coordinates separately.
By logarithmic differentiation the normalized coordinates are
$$
 A=\sum_j s_j C_j,\qquad B=\sum_j s_j C_{128-j}.
$$
We claim that every affine line meets the set of distinct pairs in at most
$$
 D=2003302677179528193446423423
$$
points, for the entire phase. To see why, combine the two children of
each even node. For $1\le j\le63$ put
$$
 d_j=(s_j-s_{128-j})/2,\qquad p_j=(s_j+s_{128-j})/2.
$$
Each is ternary and at most one is nonzero, since sibling occupancies
agree. By duplication
$$
 (A-B)/4=\sum_{j=1}^{63}d_j C_{2j}.
$$

### A line on which the difference varies

Even allowing independent ternary digits, the right side above has at
most $D$ values. The $C_{2j}$ form a tree of six levels with 32 leaves.
Absorb the fixed path signs and expand in its leaves. After translation
and scaling the values to count are binary expansions with digits
$0,1,2$ constant below their nodes, as in the earlier carry argument.
Reduction to the field can only decrease the count.

Let $D_h$ count output vectors obtainable with incoming carry zero
and $Y_h$ those obtainable with **both** incoming carries. By symmetry
$D_h$ is also the count for carry one. At height zero the two terminal
bits are distinct, so $(D_0,Y_0)=(1,0)$. For output bit zero, incoming
carry zero permits either common child carry and incoming carry one
requires child carry one. For bit one, incoming zero requires child
carry zero and incoming one permits either. Hence
$$
 D_{h+1}=3D_h^2-Y_h^2,\qquad Y_{h+1}=2D_h^2.
$$
The subtraction removes ordered pairs allowing both common child carries.
This gives $D_6=D$. On any line on which $A-B$ is nonconstant it
distinguishes the points, proving the claimed bound there.

### A line on which the difference is fixed

In this case use the [BLS kernel certificate](mca-derivative-pole.md#why-reduction-to-bls-preserves-distinctness)
again. Equality of the differences in the field implies equality of
the formal signed leaf vectors in the smaller tree. Indeed each
$(d_j-d'_j)E_{2j}$ is the integral column multiple
$(d_j-d'_j)(E_j-E_{128-j})/2$. The latter expansion uses disjoint
sibling pairs with coefficients of magnitude at most one, inside
the same certified ball. Thus its sum must vanish formally.

At each pair of leaves of the smaller tree the difference between the
two signed leaf coefficients cancels every ancestor. Consequently the
difference of the two signed leaf digits is fixed. A leaf with nonzero
$d_j$ has $p_j=0$. If its $d_j=0$, its $p_j$ is $\pm1$ when singly
occupied and zero otherwise. The two leaf blocks have equal occupancy
because their paths have equal sums and share all earlier occupancies.
This gives the following counts.

| Absolute signed digit difference | Possible pairs of sum digits |
|---|---:|
| 2 | Only $(0,0)$ |
| 1 | At most four, with exactly one nonzero digit |
| 0 | At most five, either $(0,0)$ or both digits in $\{\pm1\}$ |

There are 16 pairs of leaves and 31 other nodes. The value $A+B$
is determined by the $p_j$ and the fixed root orientation.
Thus there are at most $5^{16}3^{31}<D$ values of $A+B$. This proves
the line bound in the remaining direction, since the characteristic is odd.

## Charging a mixed label to pairs of sites

At an active site, where the second received row is nonzero, a hit
requires the challenge to be an affine function of the amplitude
on that pole, with nonzero slope. At an inactive site, a hit fixes
one amplitude regardless of the challenge.

On each pole group active sites by identical affine function. Call a group
large if it has at least $g$ sites. Let $b$ be the larger of the two
large-group counts. At most $b(K_++K_-)$ labels hit any large group.
Remove those labels and all large groups. Write $u,v$ for the remaining
site counts, ordering the poles so that $u+bg\le m$ and $v\le m$.

For each remaining qualifying label pick a witnessing message and $g$
hits including an active one. Take the hits in one active group against
the rest. Both parts are nonempty since no group has size $g$.
Their ordered Cartesian product contains at least $g-1$ pairs. Each
ordered pair involves an active site. On one pole it determines at
most one challenge, since either two distinct affine functions agree
or the inactive site fixes the amplitude. Across poles it determines
a line in the amplitude plane, including horizontal and vertical lines.
Each point of this line determines at most one challenge. The line
bound therefore charges at most $D$ labels to this pair.

Let $L$ be the number of remaining labels and $M$ the total. We have
$$
 (g-1)L\le u^2+v^2+2uvD,\qquad
 M\le b(K_++K_-)+L.
$$
For $g=1701$, $b\le2465$ and hence
$$
 M\le b(S+1)+\frac{2m^2+2m(m-bg)D}{g-1}
 \le154092065229823363601944341628724402533.
$$
The middle expression increases with $b$, and the last bound rounds
down at $b=2465$. This is below the BLS budget
$154095187621958656428822154526901524485$. Safety for larger $g$
follows by monotonicity.

[Lean](../../../ArkLib/Research/ProximityGap/Frontier/McaMixedProjections.lean)
checks the cut size, counting across the four rectangles given the pair
loads, the two numerical budgets and the difference recurrence arithmetic.
The deduction of the loads from the geometry, the interpretation of the
recurrence and the finite BLS certificate remain outside Lean.

## Why preserving all witnesses in a scalar list is costly

In the translated construction the same message on $t$ old marks is used
for several labels. Any scalar list preserving all individual witness
supports as distinct list members needs dimension at least $t+1=132m$.
Two representatives of the same mask would otherwise be identical by
the root bound.

This cost is attained. On each designated group at pole $\sigma$ choose a
constant $\gamma_b$ outside its amplitude set and distinct from the other
constants on that pole. Receive $H\gamma_b$ there. On old sites keep the
old first row. Use the scalar polynomial
$$
 H(X)\left(Q_T(Y)+
 \frac{\gamma_b-Q_T(\sigma)}{L_T(\sigma)} L_T(Y)\right).
$$
Its degree is at most $132m-1$. It agrees on all the designated sites.
Choose the constants so the displayed multipliers of $L_T$ are
distinct for different groups using the same mask. This can be done
successively since for each earlier group and each common mask at most
one value is forbidden, and the field size exceeds $(2w+1)(S+1)$
when retaining one mask per amplitude per pole. Different masks are
distinguished by their discrepancies on the ordinary fibers. More
explicitly the old discrepancy is proportional to
$H L_T(1-\lambda Y(Y^2-1))$ for nonzero multiplier $\lambda$. To avoid
any extra ordinary zeros also exclude the at most 254 corresponding
values per mask when choosing each constant. The stronger bound
$(2w+255)(S+1)<p$ still holds. Thus the minimum dimension for this
support-preserving transformation is exactly $k+4m$. A reduction that
forgets some witnesses or changes their supports need not pay this cost.
