# A five-agreement cap of 662 from intersecting pencils

For dimension two on every injective 32-site grid in characteristic different
from three, a scalar received pair has at most **662** nonjoint bad labels at
five agreements. In fact there are at most 662 noncollinear geometric planes
containing at least five of its received points. This improves the 672 bound
in [the four-core note](affine-four-core-defect.md).

Consequently, on every smooth 32-site coset, every positive finite width, and
at tolerance `2^-128`, the budgets

    662 <= floor(q / 2^128) <= 1127

have first MCA failure **28 errors**, and first list failure **31 errors**.
The respective good real-radius intervals are `[0,7/8)` and `[0,31/32)`.
The ten newly determined budgets are **662 through 671**. The field-size
condition for the existing 1128-label four-agreement witness is automatic.
This is a written geometric proof with a self-contained exact verifier.
The separate Lean file checks both integer accounting steps only.
The exact five-hit maximum remains open.
The seven-agreement cliff and the billion-site benchmarks remain open.

## A pair is shared by its whole pencil

Represent sites by `P_x=(x,u(x),v(x))`. A nonjoint affine witness gives a
noncollinear full plane with at least five hits, and distinct selected labels
give distinct planes. Count all noncollinear planes spanned by the 32 points.
If all points lie on one line, there are no bad labels, so discard that case.
Every full line K then has size `d<32`. Its exterior points partition by the
full planes containing it, giving

    sum_(P containing K) (x_P-d) = 32-d.

Write `l_{P,d}` for the number of full d-site lines in P, and set

    Q_P = sum_d binom(d,2) l_{P,d} (x_P-d)/(32-d).

Every pair belongs to one full line. Thus **sum_P Q_P = 496**. This uses
small planes as well as selected witnesses. Their charge is unavailable to
five-hit planes. An equivalent useful identity is

    Q_P = T_P/10
          + sum_d binom(d,3) l_{P,d} (x_P-d)/(10(32-d)),             (1)

where T_P is its number of noncollinear triples. Expand both sides using
`sum_d binom(d,2) l_{P,d}=binom(x_P,2)` to verify the identity.

Let L be the total number of full four-site lines, E the number of their
intersecting pairs at received sites, and let `l,w,E_P` be the corresponding
local line count, union size, and intersecting-pair count in a plane. Put
`H_P=4l-w`. The anchored pencil argument gives

    H := sum_P H_P >= 4L-32,          sum_P E_P = E.               (2)

For clarity, at every site fix one incident four-site line. Each remaining
line through that site lies with the anchor in a plane, and that plane pays
one unit of local excess for each such alternative. Summing gives (2).
Also

    sum_P l (x_P-4) = 28L.

If `a_i` is the number of four-site lines at site i, then
`sum a_i=4L` and `E=sum binom(a_i,2)`. The elementary integer inequalities
`binom(a,2)>=2a-3` and `binom(a,2)>=3a-6` imply

    E >= 8L-96,                 E >= 12L-192.                    (3)

## The local price

Use the exact rational constants

    b = 81/406,       c = 118/145,
    beta = 9283/6960, alpha = 1/40.

Every full plane with at least five sites satisfies

    Q_P + b l(x_P-4) >= c + beta H_P + alpha E_P.                 (4)

The finite verification of (4) retains unrealizable incidence profiles.
Here are all its ingredients, so the certificate can be reviewed independently.
For `x` sites with largest line D, let `r=x-D`. Four-site lines have

    l <= floor(x floor((x-1)/3)/4)                         if D=4,
    4l <= D floor(r/3)
           + r min(floor((x-1)/3), floor((r-1)/2))         if D>4.

When l is positive, w is 4 for l=1 and at least 7 otherwise. In all cases
`w<=min(x,4l)`, and

    4l <= w floor((w-1)/3),
    balanced_pairs(w,4l) <= binom(l,2).

Here `balanced_pairs(w,s)` is the minimum sum of `binom(a_i,2)` over w
nonnegative integer degrees with sum s. All covered degrees are positive.
For `m=floor((w-1)/3)`, write `4l-w=A(m-1)+B`, `0<=B<m-1`.
Convexity, filling degrees to m before starting another, gives the upper bound

    E_P <= min(binom(l,2), A binom(m,2)+binom(B+1,2)).             (5)

For l=0 or l=1, E_P=0. The displayed division is needed only for l>=2.

For D=2, use `Q=binom(x,2)(x-2)/30`. For D=3, maximize the number of
three-site lines subject to `l_3<=floor(x floor((x-1)/2)/3)`. At x=5
use the sharper bound two. For D=4, use

    l_3 <= floor((binom(x,2)-6l)/3),
    Q = 6l(x-4)/28 + 3l_3(x-3)/29
         + (binom(x,2)-6l-3l_3)(x-2)/30.                        (6)

The coefficient of l_3 in (6) is `(x-32)/290<=0`, so its maximum gives a
valid lower bound on Q. At x=5, l=1 requires l_3=0. At `(x,l,w)=(12,9,12)`,
use **l_3<=1**, proved below. For D>4, use (1) and

    T_P >= max(binom(x-1,2),
               binom(x,3)-binom(D,3)
                 - floor(min(D,r+1) binom(r,2)/3)),
    Q_P >= T_P/10 + l(x-4)/70
                    + binom(D,3)(x-D)/(10(32-D)).                (7)

For (7), every other line uses at least j-1 points off the largest line.
Its off-line pairs are disjoint from those of other lines. Its size is at
most `min(D,r+1)`. This bounds the remaining collinear triples as stated.
The first lower bound is the elementary noncollinear-triple density bound.
The omitted summands in (1) are nonnegative.

The only excluded incidence profiles are twelve or thirteen four-site lines
on thirteen covered sites, which require characteristic three by the grid
argument in the four-core note. The verifier tests all other tuples with
`5<=x<=32`, including all large-core and mixed-line cases. Smaller planes
have l=H_P=E_P=0 and nonnegative Q, so summing over them is harmless.

## Nine four-site lines on twelve sites have at most one three-site line

Suppose nine full four-site lines cover twelve points. Each point is on at
most three of them. Their 36 incidences force degree exactly three at every
point. Thus their 36 pairs meet at the twelve points, three pairs per point.

A full three-site line J meets all nine four-site lines, once each. Two such
three-site lines J and J' cannot share a received point: its three incident
four-site lines meet both there, while the other six four-site lines would
have to join the two remaining points of J to the two remaining points of
J', allowing only four lines. Thus J and J' would be disjoint on the set.

Take their projective intersection O as a point at infinity. J and J' become
parallel affine lines with triples of coordinates U and V. The nine four-site
lines are all nine connectors between U and V. Each of the six points outside
J union J' lies on three connectors, one from each row and column, so gives a
bijection U to V by central projection. The six bijections are distinct:
two centers cannot lie on the same three distinct connector lines.
Central projection between the two parallel lines fixes their common point
at infinity, so each bijection is affine. These are all six permutations.
Compose with one inverse to obtain all permutations of U as affine maps.
In characteristic different from three every such map fixes the centroid
`sum(U)/3`, hence these maps commute. But all permutations of three elements
do not commute. This contradiction proves `l_3<=1`.

The characteristic argument also works if some centers are at infinity: the induced projectivity
still fixes O and therefore is affine in the chosen coordinates.

## The first summation gives 666

Sum (4), then apply (2). Multiplying by 48720 gives

    39648 M + 64981 H + 1218 E <= 24165120 + 272160 L.

Using H>=4L-32 and the two alternatives in (3), according as L<=24 or L>=24,
yields

    39648 M <= 26421248,
    M <= floor(117952/177) = 666.

## Near equality forces closed components

The 666 estimate leaves enough rigidity to improve the integer bound to
**662**. The following argument uses the same local certificate.

Let S be the sum of all local surpluses in (4), plus Q_P for every plane
with fewer than five sites. This is nonnegative and gives the exact identity

    c M + beta H + alpha E + S = 496+28bL.

Put `R=H-(4L-32)`, a nonnegative integer. The preceding summation gives

    c M + S + beta R <= c*(117952/177).

Suppose **M>=663**. Then

    S + beta R <= 1202/435.                                    (8)

Call a plane critical if `(x,D,l,w)=(12,4,9,12)`. Besides (4), the
82,347-profile certificate verifies the following explicit surplus bounds.

| Plane condition | Local surplus at least |
|---|---:|
| H_P>0, not critical | 10799/6960 |
| H_P>0, not critical, and 4 divides w | 6751/1740 |
| x>=6, D<=4, not critical | 24/29 |

All constants include the edge charge. Using the upper bound (5) makes
them conservative for actual planes. Equation (8) implies `R<=2`. If R is
positive, there is no noncritical plane with H_P>0. If R=0, there is at most
one such plane. These follow respectively from

    3 beta > 1202/435,
    beta + 10799/6960 > 1202/435,
    2*(10799/6960) > 1202/435.

Here is the necessary structure of the anchored covering defect. Let w_all
be the number of points covered by four-site lines. At a covered point with
d incident lines, the planes through a fixed anchor contribute exactly d-1
to the local excess. Every plane through two of the lines but not the anchor
contributes extra. Consequently

    R = (32-w_all) + sum_(covered points) (local excess-(d-1)).   (9)

Zero point defect means all incident lines are coplanar: if not, two lines
in different planes through the anchor generate a plane not containing it.

If every plane with positive excess is critical, each such plane contains
exactly three of the four-site lines through any of its twelve points.
At a point with noncoplanar star, the incident-line pairs therefore partition
into triples of pairs, each incident line meeting an even number of others.
Thus d is odd and at least five. Its local excess is `d(d-1)/3`, whose excess
over d-1 is greater than two. Hence when R<=2 all stars are coplanar.
Critical planes are then disjoint on the received sites and form closed
components: each of their points already has three incident four-site
lines in that plane, so an additional line would create a noncoplanar star.
All remaining four-site lines are isolated. The covered-site count is thus
`12A+4J`, divisible by four. In particular R=1 or R=2 is impossible in (9):
it would leave respectively 31 or 30 covered sites.

For R=0, suppose the one allowed noncritical positive-excess plane exists.
All stars are coplanar by (9). Any four-site line belonging to an intersection
edge in this plane cannot also belong to a critical plane: the latter has
three incident lines at every point of that line, including its intersection
point in the noncritical plane. This would make that star noncoplanar.
Every further intersection involving the line must therefore occur in the
same noncritical plane. Thus its nontrivial line components are closed.
The remaining components are critical components of size twelve and isolated
lines of size four. Since all 32 points are covered, the union size of the
nontrivial components in the exceptional plane is divisible by four. Any
other four-site lines in that plane are disjoint from this union and each
other, and add four sites apiece. Its full w is divisible by four. Its
surplus is at least `6751/1740 > 1202/435`, contradicting (8).

We have proved that R=0 and every positive-excess plane is critical. Hence

    12A+4J=32,    A in {0,1,2},    J=8-3A,
    L=8+6A,       H=24A,           E=36A.

The exact charge identity now yields

    M + S/c <= (39200+44A)/59.

Under M>=663, the respective allowances for S are

    A=0: 166/145,       A=1: 254/145,       A=2: 342/145.          (10)

## Small planes spend the remaining allowance

First, no full line can have five or more sites. Every point is on a
four-site line. Such a larger line meets a distinct four-site line at a
received point. Their plane has at least eight sites and at least thirty
noncollinear triples (two points on the larger line and one of the three
points off it). This plane cannot be critical, so it has H_P=E_P=0.
Its surplus is at least

    3+4b-c > 342/145,

by (1), contradicting (10). Thus the global maximum line size is four.
Every noncritical plane of size at least six consequently has surplus
at least `24/29 > 2/5`.

Suppose A is positive. In each critical plane there are at least nine
ordinary full two-site lines: the nine four-site lines consume 54 of the
66 pairs, and at most one three-site line consumes three more. Fix one
such ordinary line K in its twelve-site plane P. The other twenty sites
partition by their planes through K different from P.

Exclude P itself throughout. If the remaining pencil has a plane with six
or more sites, charge 1/5 against its surplus. Otherwise every pencil plane has one, two, or three sites outside
K. The total is twenty, so at least two exterior sites occur in planes
having fewer than five total sites. Such a plane with s exterior sites
pays at least s/10 from Q by (1). This pencil therefore pays at least 1/5
in either case.

These charges can be summed over the ordinary-line pencils in all A
critical planes. A noncritical plane belongs to at most one pencil from
each critical plane, hence at most two. Its surplus `24/29` pays both
1/5 charges. A small plane belonging to two pencils must consist of two
points in each of the two disjoint critical planes. All four triples are
noncollinear, all six pairs have full size two, and Q is exactly 2/5.
This pays both exterior-site charges. A small plane belonging to only one
pencil pays the s/10 charge already proved. Thus

    S >= 9A/5.

For A=1 this exceeds 254/145, and for A=2 it exceeds 342/145, contradicting
(10).

Finally suppose A=0. The eight four-site lines partition all points. A
three-site line would meet three different four-site cores, producing three
planes with at least six sites. Two of these planes cannot coincide:
that would put two disjoint four-site cores in one plane, giving at least
48 noncollinear triples and surplus at least `24/5-c > 166/145`.
The three distinct planes would instead pay at least `3*(24/29)`, again
above 166/145. Thus there are no three-site lines. At most `8*28=224`
planes contain a four-site line. Every other five-rich plane has all full
lines of size two, Q>=1, and surplus at least `1-c=27/145`.
If M>=663, their total surplus is at least `439*27/145`, contradicting
(10) once more. This excludes M>=663 and proves **M<=662**.

[AffineFlatPairPrice.lean](../../../ArkLib/Research/ProximityGap/Frontier/AffineFlatPairPrice.lean)
checks the first summation and the final component arithmetic. The local
surpluses, covering rigidity and small-plane allocations remain written
geometry with exact numerical certificates.

## Operational endpoint and reproduction

For vector rows, choose one detecting triple per selected scalar witness.
The direction discrepancy on each triple is a nonzero vector. A linear
functional outside their proper annihilator hyperplanes preserves all these
witnesses. There are at most 4960 selected scalars, by injectively assigning
a detecting triple, so q>4960 suffices. This scalar projection preserves
literal nonjointness. Repeating scalar rows gives the lower construction
at every positive width.

The existing four-hit construction gives 1128 distinct finite bad labels
when `q>1,271,288`: four-subsets of mu_32 with exponent sum 2 have the same
locator constant, and an off-domain divided-difference anchor separates the
corresponding quadratic interpolants. The verifier reconstructs every one,
checks the folded affine words, and checks nonjointness independently.
The list endpoints follow from the two-hit bound 496 and q affine messages
through one site. At positive displayed budgets all size conditions hold.
Characteristic three is absent: smoothness forces the extension degree to
be divisible by eight, while

    3^80 < 662*2^128 < 1128*2^128 < 3^88.

The checker supplies the explicit prime

    p=(662*2^48+233)*2^80+1
     =225266926901661544492469960328428262522881,

at budget 662, with certificate base 3 and all 1128 actual four-hit witnesses.
The primality certificate forces every prime divisor to be 1 modulo 2^80,
while `2^160>p`. Thus every prime divisor would exceed sqrt(p).

## Reproduction

```
python3 -B scripts/probes/probe_affine_flat_pair_prices.py
python3 -O -B scripts/probes/probe_affine_flat_pair_prices.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffineFlatPairPrice.lean
```

The verifier uses Python's standard library and explicit exceptions. Optimized
Python does not disable its checks. It includes small-field geometric controls
and characteristic-three countercontrols. The general bound follows from the preceding counting argument.
