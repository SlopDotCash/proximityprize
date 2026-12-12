# Charging only the Taylor coefficients still needed

For a prime field of the indicated size, any injective length-$2^{30}$
grid and any positive width, the following numbers of errors are safe
for the list budget $\lfloor p/2^{128}\rfloor$. These are written
bounds with [exact integer checks](../../../scripts/probes/fourth_order_lists/pinned_incidence.py).

| Rate | $p\ge P_{\rm BLS}$ | Gain | $p\ge2^{255}$ | Gain |
|---|---:|---:|---:|---:|
| 1/2 | 348,043,225 | 171,291 | 348,049,228 | 166,221 |
| 1/4 | 594,841,563 | 163,017 | 594,849,573 | 159,146 |
| 1/8 | 757,425,703 | 110,039 | 757,433,750 | 107,344 |
| 1/16 | 863,732,773 | 63,979 | 863,739,780 | 61,852 |

The gains are over [the original compression profiles](frobenius-jet-lists.md).
The first failure is at least one higher in each case.

## Idea

Suppose an irreducible family of polynomials of degree below $k$ already
agrees with the received word at $a$ fixed sites. Each remaining site
can cover a larger fraction of the required hits, since the requirement
is now only $A-a$ out of $n-a$. The old argument allowed for that loss
in full. But the family has also supplied $a$ pieces of information.
We can discard the **last** $a$ Taylor coefficients, precisely the ones
which cost the most degree. In the resulting count a family with no
prescribed evaluations is the worst case.

## The incidence lemma

Work over an algebraically closed field. Let a nonempty open subset of
an irreducible projective variety of dimension $s$ and degree $D$ have a
regular map with finite fibres to polynomials of degree below $k$. Fix
$k\le A\le n$ and a Taylor centre $\xi$ away from the $n$ sites.
Suppose for each $1\le r\le k$ that any affine linear condition on
the first $r$ Taylor coefficients can be imposed on this open set by a
homogeneous polynomial of degree at most $cr$, for one positive integer
$c$. Then any finite set of points with at least $A$ hits has size at most
$$
                              D (ckn/A)^s.                         \tag{1}
$$

In dimension zero the bound holds by the definition of degree. Otherwise
let $a$ be the number of sites at which the agreement is identical.
We have $a<k$, since $k$ identical evaluations would make the map constant.
Put $r=k-a$. Any additional evaluation is affine linear in the first
$r$ Taylor coefficients on this family. Indeed the $a$ prescribed values
and those $r$ coefficients give an injective linear map on polynomials
of degree below $k$. An element of the kernel has a zero of order at
least $r$ at $\xi$ and $a$ other distinct zeros. This proves injectivity
and hence linear recovery, with the fixed evaluations contributing a
constant.

Each remaining site gives a proper cut, of total section degree at most
$Dcr$ by projective Bézout. Keep components meeting the open set, on
which the map continues to have finite fibres. The condition on every
Taylor prefix is inherited. Apply induction on each component.
Each requested point is counted at least $A-a$ times. The extra factor
is bounded by
$$
 c(k-a)\frac{n-a}{A-a}\le ck\frac nA ,
$$
because $(k-a)A\le k(A-a)$. This proves (1). The sites common to a
child component can differ from those on its parent. We choose the
prefix again at every step.

## How to apply the lemma

Use $w_i=u+ib$ with $u>0$, $b\ge0$, $J\ge w_d$, and
$\delta=J-w_d$. We give integer bounds, rounding down the jet degree
before applying the estimate whenever the supplied upper bound is
rational. In the [ordinary recurrence](weighted-separant-lists.md#the-weighted-taylor-recurrence)
put $c=\max(u,b+2\delta)$. Every affine condition on a prefix
of length $r$ has degree at most $cr$ after the finite power
substitution. For a prefix within the initial coordinates this follows
from $w_i\le c(i+1)$. Otherwise put $h=r-1-d$. Clear the prefix to
the power $2h-1$ of the separant. The degree is at most
$$
               w_d+hb+(2h-1)\delta\le u+(r-1)c\le rc .
$$
The denominator is a unit on the open set. The argument also applies
to a recurrence at a lower order with later coefficients replaced by
retained coordinates of weights $u+ib$. Each such coefficient in the
prefix costs at most $u+(r-1)b$ before multiplication by the common
denominator. This covers the retained coordinates in the low-dimensional
part of the [order-four reduction](codimension-two-jets.md).

For the [extended recurrence](extended-taylor-chart.md#one-more-coordinate)
put $e=\max(u,b+\delta)$. Use **one fixed embedding** of the graph,
by bidegree $(e,1)$ in the lifted initial coordinates and the new
coefficient $z$. For $r>d+1$ put $h=r-1-d$ and clear to separant
power $h-1$. The condition has bidegree at most
$$
                (w_d+hb+(h-1)\delta,h)\le (re,r).
$$
The initial prefixes satisfy this bound as well. Bihomogenize to
$(re,r)$ and split each monomial into $r$ monomials of bidegree $(e,1)$.
Thus (1) applies with $c=1$ in this embedding. The
[graph degree proof](extended-taylor-chart.md#the-graph-degree)
with bidegree $(e,1)$ gives degree at most
$$
                 D\big(e^s+s(J+b)e^{s-1}\big)
$$
for $s\ge1$ on a base of degree $D$. Multiplying by $(kn/A)^s$
gives the regular estimate. The calculation remains valid if the
separant degree is smaller than the allowance $\delta$.

In particular where $b\ge u$ the original formulas remain upper
bounds with **every $P_j$ replaced by $(n/A)^j$**. For example the
extended expression now uses $ke$ where the old formula used
$w_d+k(b+\delta)$. In the unweighted lower-order terms one takes
$u=1,b=0,J\ge2$, which also satisfies the comparison. Bounds for
exceptional sections still follow by cutting with the relevant partial
in the original initial space and restarting the chart on each component.

## Profiles and verification

Use the same proof as in [the compression calculation](frobenius-jet-lists.md)
with the new incidence factors in (1) of that note. All eight profiles
use the previous $m,W,c,B',b$ at their respective rates. Here $c$ in
the profile means the cap on the last exponent. The two entries in each
column below follow the prime thresholds in the first table.

| Rate | $v$ | $h$ | Strict cutoff $L$ |
|---|---:|---:|---:|
| 1/2 | 126832 / 126832 | 135 / 132 | 68553025855732 / 68553025855732 |
| 1/4 | 140584 / 140584 | 124 / 121 | 37778288956918 / 37778288956918 |
| 1/8 | 160104 / 160104 | 110 / 107 | 21489465352244 / 21489465352244 |
| 1/16 | 187864 / 187672 | 98 / 95 | 12607539731264 / 12607547968101 |

The verifier recomputes source dimensions and local rank bounds, the
mixed-partial cutoff and the rational list charges. The previous
incidence factors exceed budget on each of these same supports.
[CompressedListCertificate.lean](../../../ArkLib/Research/ProximityGap/Frontier/CompressedListCertificate.lean)
checks the eight final arithmetic comparisons with the source and
rank numbers supplied. [PinnedTaylor.lean](../../../ArkLib/Research/ProximityGap/Frontier/PinnedTaylor.lean)
addresses linear recovery and the numerical inequality for one cut.
The geometric induction, graph degree argument and production rank
bounds are written proofs.
