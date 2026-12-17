# How many rotations distinguish two messages?

[Rotation determinants](geometric-block-compatibility.md) impose additional
constraints on triples at one receiver. [Four-message tests](rotated-agreement-multiplicity.md)
can detect an obstruction that every triple misses.

At the half-rate predecessors, **14 consecutive nonidentity rotations for
P1/P2, or 44 for BLS, identify each qualifying polynomial from the zero masks
of its twisted norms**. These counts are sharp: one fewer rotation admits two
qualifying, distinct polynomials with identical **full norm values**. The
upper theorem and a general polynomial realization of colliding masks are
kernel-checked. The production lower constructions are written proofs with
kernel-checked arithmetic and exact replay controls.

This closes the fibre question for these collections of rotations. It does
**not** bound the number of populated states or improve any list/MCA safety
cutoff. An explicit family of `2^407` abstract supports shows why the
pair-intersection degree bound, even together with all consistent rotation
masks, cannot give the needed population bound. The supports are not asserted
to arise simultaneously from low-degree polynomials on a common receiver.

## Separation by two independent packings

Let `I` be a finite coordinate set, `T : I → I` injective, and `H,K` two
agreement supports, each of size at least `t`. Suppose their intersections
have size at most `D`. The error mask for step `j` is

$$
 M_j(H)(x)=1_{x\notin H}\,1_{T^j x\notin H}.
$$

For a field-valued received word and message, this is precisely the nonzero
mask of `(u(x)-f(x))(u(T^j x)-f(T^j x))`. Set `b=s+1`, and assume the masks
agree for every `1 ≤ j < b`. Write

$$
 R=H\cap K,\quad A=H\setminus K,\quad C=K\setminus H,
 \qquad (r,a,c)=(|R|,|A|,|C|).
$$

For `x∈A`, mask equality forces `T^j x∈K` for each positive `j<b`.
Consequently the `b` translates `T^j A`, `0≤j<b`, are pairwise disjoint
and contained in `H∪K`. The identical argument for `C` gives the independent
constraints

$$
 ba\le r+a+c,\qquad bc\le r+a+c.
$$

They imply `(b-2)max(a,c)≤r`. Since `t≤r+min(a,c)`,

$$
 \boxed{(s-1)t\le s r\le sD.} \tag{1}
$$

Thus `(s-1)t>sD` excludes common masks for distinct degree-at-most-`D`
polynomials on **any injective field grid**. The usual root bound supplies
`|H∩K|≤D`; the proof uses no further polynomial identities. There is no
assumption on the order of `T`. In the intended application
`T(x)=ζx` on a cyclic grid and `s<n`.

`CommonRotationMasks.lean` proves the translate injection, both packings,
(1), and `polynomial_eq_of_masks`, including the polynomial root argument.
This is stronger fibre separation than the
[one-rotation two-message bound](twisted-norm-fibre-descent.md), but it uses
more states. In particular it is not a reduction in the information that
must be counted. Direct agreement supports already identify distinct
messages once `t>D`; using the identity rotation would merely reveal those
supports immediately. All rotation-count claims below concern **nonidentity**
rotations.

The strict inequality cannot be replaced by equality. If `b` divides `n`,
color each cyclic block of length `b` by one `A` site, one `C` site and
`b-2` root sites. Construction (2) below gives two messages with
`D=(b-2)n/b`, `t=(b-1)n/b`, equal zero states for all `b-1` tested rotations,
and equality in (1). The probe checks this boundary over all three actual
primes.

## Exact production counts

Here `n=2^30`, `D=2^29-1=536870911`, and the required agreements are the
existing unrestricted half-rate predecessors, not safety thresholds proved
by this note. The prime constants and budgets are those used in the earlier
[carry-fibre note](dyadic-norm-carry-fibres.md).

| Field | Required hits `t` | `q=t-D` | Separating consecutive rotations | Full-value collision with |
|---|---:|---:|---:|---:|
| P1 | 578816246 | 41945335 | 14 | 13 rotations |
| P2 | 578814772 | 41943861 | 14 | 13 rotations |
| BLS scalar prime | 549453955 | 12583044 | 44 | 43 rotations |

The separating count is `floor(t/(t-D))+1`. Substitution in (1) is formalized
as `production_separation`. Sharpness follows from the explicit construction
below, not merely from failure of this sufficient inequality. The named
budgets are `2^30` and `2^31`; the BLS budget is
`154095187621958656428822154526901524485`. The BLS row must not be generalized
to every prime between BLS and `2^256`. Formula (1) applies throughout that
regime with the appropriate `D,t`; this note does not certify its varying
production predecessors or give new cutoffs at rates 1/4, 1/8, or 1/16.

## Every pairwise mask collision has a polynomial realization

For any graph of tested coordinate pairs, partition the vertices into four
colors: `R` (common hits), `A` (hits of the second message only), `C` (hits
of the first only), and `W` (common errors). Equality of the binary masks
is equivalent to permitting only these edge types:

* an edge with at least one endpoint in `R`;
* an edge between `A` and `C`;
* an edge with both endpoints in `W`.

Over any field of characteristic different from two with distinct grid
points `x_i`, put

$$
 h(X)=\prod_{i\in R}(X-x_i),\qquad f=0,\quad g=h,
 \qquad
 u_i=\begin{cases}
 h(x_i)&i\in A,\\
 0&i\in R\cup C,\\
 h(x_i)/2&i\in W.
 \end{cases} \tag{2}
$$

Then `f≠g`, both degrees are at most `|R|`, and the hit sets are exactly
`R∪C` and `R∪A`. Every allowed edge has identical full norm values: an `R`
endpoint kills both products, an `A-C` edge kills each product at one end,
and on `W-W` the two residuals are negatives. Equivalently, writing
`u_i=α_i h(x_i)`, equality follows from

$$
 h(x_i)h(x_j)=0\quad\hbox{or}\quad α_i+α_j=1.
$$

`graph_partition_witness` formalizes (2), its degrees, distinctness, both
agreement lower bounds and all product identities.
`support_collision_realizable` derives the permitted coloring directly
from arbitrary colliding supports with intersection at most `D`. Thus,
for an odd field with the grid, **universal pair injectivity of the full
value states is equivalent to pair injectivity of the binary masks subject
to the root-intersection cap**. Nonzero norm values cannot repair a failure
of this universal pairwise condition. The receiver in (2) depends on the
pair; this theorem does not lift an entire abstract support family at once.

## Sharp consecutive lower construction, including the boundary buffer

Use cyclic indices modulo `n`, and test steps `1,...,b-1`. For `q≥1`, `b≥3`,
assume

$$
 (b-2)q+b\le D,\qquad D+2q<n. \tag{3}
$$

Choose

$$
 A=\{bj:0\le j<q\},\qquad C=\{bj+1:0\le j<q\}.
$$

The closed radius-`b-1` neighborhood of `A∪C` is the consecutive interval
from `-b+1` to `bq`, of length `bq+b`; it does not wrap onto itself by (3).
Remove `A∪C` and call the remaining `(b-2)q+b` sites `R₀`. Add arbitrary
sites outside `A∪C` until `R` has size `D`, and let `W` be the complement.
No two sites of `A`, and no two sites of `C`, are within tested distance;
no tested edge connects either to `W`. Thus all edges are permitted.
Construction (2) has exactly `D+q=t` hits per message and identical full
norms for all `b-1` rotations. This holds on every cyclic grid over every
eligible odd field, regardless of characteristic size.

Taking `b=14,14,44` respectively gives the lower column of the table. The
root-padding margins `D-|R₀|` are `33526877`, `33544565`, `8383019`;
the common-error counts are `452980243`, `452983191`, `511704825`.
The extra `+b` in (3) is necessary for the two boundary buffers and is
included in every production check. `production_alias_space` checks (3).
The cyclic interval argument and the specialization to primitive roots
are written, not a formal enumeration of a billion-point grid.

## Arbitrary choices of a few rotations also fail

Let `S` contain at most `s` nonzero cyclic shifts. Its undirected graph has
maximum degree at most `2s`. A greedy independent set has at least `2q`
vertices whenever

$$
 (2s+1)2q\le n.
$$

Split `2q` selected vertices into `A,C`, each of size `q`. Their union has
at most `4sq` neighbors, all outside it. Put those neighbors in `R`, then
pad `R` to size `D`. This is possible when

$$
 4sq\le D,\qquad D+2q\le n. \tag{4}
$$

All edges are permitted, so (2) again gives two degree-at-most-`D` messages
with `D+q` hits and identical full states for **every** shift in `S`.
At the actual predecessors, (4) and the independent-set inequality hold
for `s=10` at BLS and `s=3` at either named prime. The arithmetic is
kernel-checked in `arbitrary_rotation_obstruction_parameters`; the greedy
graph argument is written. This does not prove 44 is minimal among arbitrary
BLS rotation designs: the certified arbitrary-design lower bound is 11,
whereas 44 is the sharp answer for consecutive shifts.

## Why this does not count the states

There is an explicit, large abstract family satisfying all the pairwise
root constraints at the production parameters. Use all binary multilinear
quadratic polynomials on 28 Boolean variables. There are

$$
 2^{1+28+\binom{28}{2}}=2^{407}
$$

coefficient choices. Every nonzero quadratic has at least `2^26` nonzero
values. To see this without a numerical estimate, if a mixed coefficient
is one, partition the Boolean cube into squares in those two variables.
On each square the four values have nonzero alternating sum, so at least
one value is nonzero. If all mixed coefficients vanish, a nonconstant
linear polynomial is nonzero on half the cube, and the constant-one
polynomial is nonzero everywhere. This also proves all coefficient choices
give distinct functions. The local square implication is kernel-checked
as `boolean_square_nonzero`; the full cube counting proof is written.
This is the standard minimum-distance argument for the binary
second-order Reed–Muller code, used here as an explicit support construction.

For each such Boolean function `v`, form its graph on `2·2^28` sites, choosing
one of the two sites labelled by `(x,0),(x,1)` for each input `x`. Add the
same `t-2^28` sites to every graph. The resulting support `H_v` has size
`t` and uses only `t+2^28≤n` available sites. For distinct functions,

$$
 |H_v\cap H_w|=t-d(v,w)\le t-2^{26}\le D.
$$

These exact inequalities hold for all three rows of the table. Assign the
sites any fixed bijection with a subset of the cyclic production index set.
The separation theorem makes their 14- or 44-rotation signatures distinct.
Adding more rotations cannot merge them, so the same lower count survives
retaining **every** nonidentity rotation. All budgets in the stated field
range are below `2^128`, whereas this family has `2^407` members.

Consequently, a proof using only support sizes, pair-intersection caps,
and the consistency of binary masks for one common cyclic action cannot
upper-bound the population by the sponsor budget at these predecessors.
This extends the role of the existing
[agreement-support barrier](../../../ArkLib/Research/ProximityGap/Frontier/AgreementSupportBarrier.lean)
with an explicit production-size family and rotation signatures; the older
locator-color construction is not a new result of this note.

The missing condition is simultaneous realization by low-degree messages
on **one** receiver. The pair realization (2) does not provide that condition.
In particular `2^407` is not a lower bound on the actual Reed–Solomon list.
Nor does the example refute methods using joint polynomial equations for
three or more messages or constraints on the actual nonzero norm values.

There is also a genuine populated-state lower bound at BLS. The earlier
[carry-fibre construction](dyadic-norm-carry-fibres.md#many-distinct-states-at-the-actual-bls-predecessor)
has at least

$$
 M=151648842985126888711886306397866842677
$$

messages with `549453956` hits on a single receiver. The new injectivity
theorem transfers all of them to distinct 44-rotation binary signatures.
This is more than `0.984` times the BLS budget. The list construction and
its exact recurrence remain the prior written result; this note supplies
only the new transfer. It is specific to BLS, and it remains below budget.

## Verification and precise remaining claim

New files:

* `ArkLib/Research/ProximityGap/Frontier/CommonRotationMasks.lean`
* `scripts/probes/probe_common_rotation_masks.py`
* this note.

Run from the checkout root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CommonRotationMasks.lean
/usr/bin/time -v python3 -B scripts/probes/probe_common_rotation_masks.py
```

Every printed Lean declaration uses only `propext`, `Classical.choice`, and
`Quot.sound`. The probe uses only Python's standard library and exact integer
arithmetic. It exhausts small support masks and small rotation designs,
checks actual polynomials over all three production primes at lengths
64, 128, and 512, independently evaluates locator products, checks minimal
boundary buffers, and tests the arbitrary-design greedy construction.
It exhausts all nonzero quadratic Boolean tables through six variables,
checks a separate recursive exact weight calculation against direct
summation, and tests 1,000 production-dimension coefficient vectors.
The large family count follows from the written proof, not those samples.
Production domains and lists are not enumerated.

No new unrestricted list-safety instance, predecessor safety theorem,
MCA bound, or sponsor-tolerance closure follows. Multiple rotations now
separate each message, but count essentially the original support patterns.
To make a global advance, one must bound the signatures that can be realized
**jointly by polynomial messages on a fixed arbitrary receiver**, using more
than pairwise root caps. The `2^407` family and the pairwise realization theorem
identify exactly why the pairwise-mask route alone cannot supply that bound.
