# A universal row-level bound of 74 at length sixteen

For every field, injective sixteen-site grid and scalar received pair for
Reed–Solomon degree less than two, there are at most **74 nonjoint full
planes with five agreements**. This improves the written bound 80 and the
previous shared-circuit kernel bound 88. The theorem bounds literal finite
MCA labels, includes all full planes, and imposes no characteristic or
smoothness assumption on the upper bound.

On every smooth sixteen-site multiplicative coset, for

    74 <= floor(q / 2^128) <= 115,

the first MCA failure is **12 errors**, at every positive finite interleaving
width. Its safe-radius supremum is **3/4**, with the endpoint excluded.
The independent list problem first fails at **14 errors**, so its good
real radii are `[0,7/8)`. These are end-to-end kernel theorems on the
supplied grid. They do not settle
budgets below 74 or determine the exact maximum five-agreement numerator.

## Combining both full core sizes

Let A and B be the numbers of full joint cores of sizes three and four.
For each full nonjoint plane S of size s>=5, let a and b count these cores
inside S, T count its nonjoint triples, and H=4b-w, where w is the number
of sites covered by its four-cores. First, the pencil-only local inequality is

    108 + 77H <= 13T + a(s-3) + 30b(s-4).

For s>=6, a stronger inequality drops the a term. Its proof uses the
four-core population, covered-site degree tangents, pair and anchor flags,
and nonjoint-triple density. The finite kernel certificate enumerates s
and b and leaves the other cardinalities arbitrary. The independent exact
replay checks 1,963 retained local profiles.

For s=5, the four-cores are disjoint, so H=0. Every joint triple belongs
to its full three-core or one of the four triples in a full four-core.
Thus `T+a+4b>=10`. Together with the existing `T+2b>=8`, this gives

    13T+2a+30b = 2(T+a+4b)+11(T+2b) >= 108.

Distinct full cores spend disjoint triples. Nonjoint triples belong to at
most one full plane. Exterior points in the pencil of any fixed full core
are disjoint across its planes. These actual-row facts give

    sum T + A + 4B <= choose(16,3) = 560,
    sum a(s-3) <= 13A,
    sum b(s-4) <= 12B,
    sum H >= 4B-16.

Summing the local price cancels both core populations:

    108M <= 13*560+77*16 = 8512,
    M <= 2128/27 < 79.

This gives an intermediate cap of 78. The mixed triple resource and
three-core pencil are proved in
`SixteenAffinePencilKernel.lean`. It imports the four-core cover and pencil
from this assignment's `AffinePencilGeometryKernel.lean`. All local premises
are derived from the actual rows in `plane_price`; `five_plane_count` and
`mca_five_count` have no undischarged geometric assumptions.

## Intersections between the two core sizes reduce 78 to 74

Let E count intersecting three-core/four-core pairs inside a full plane.
Mixed cores cannot coincide, and every such pair intersects at exactly one
received site. Its full union lies in a unique nonjoint plane of at least
six sites. Consequently

    sum E = sum_i d3(i)*d4(i).

Distinct full cores spend disjoint pairs, giving `3a+6b<=choose(s,2)`;
also `E<=ab`. With these additional actual-row constraints the stronger
local certificate is

    48+49H+7E <= 5T+2a(s-3)+18b(s-4).

The independent exact replay checks 4,618 profiles at adverse endpoints:
it maximizes E and minimizes T using the degree tangents. At s=5, E=H=0,
and the price follows from

    5T+4a+18b = 4(T+a+4b)+(T+2b) >= 48.

For a global received site, `d3<=7` and, for every d4>=0,

    7*d3+49*d4 <= 49*(d4-1)_+ +7*d3*d4+49.

Use `sum d3=3A`, `sum d4=4B`, the anchored cover, the exact mixed-edge
partition and the same three global resources. The mixed core populations
cancel, leaving

    48M <= 5*560+49*16 = 3584,
    M <= 224/3 < 75.

`SixteenAffineMixedKernel.lean` proves the cross-edge partition, its
received-site degree identity, the mixed pair resource, the local price,
and the resulting universal plane and literal MCA bounds. No enumerated
profile is assumed realizable, and no finite profile assumption remains
in the final theorem.

## Lower witness and certified endpoint

Exactly 116 four-subsets of `Z/16Z` have sum two. Their common locator
constant produces 116 distinct quadratic messages on every smooth coset.
The existing off-domain-anchor transfer makes these literal nonjoint
four-agreement MCA labels at prize field sizes. This proves failure for
every budget at most 115, rather than merely supplying a list witness.

The concrete endpoint uses

    p = 19027*2^120+1 = 25291221075799594313740736935954116247553.

Lean verifies the complete Lucas certificate with base 3 and
`p-1=2^120*53*359`, exact budget 74, p<2^256, and the order-16 generator
`21406346321663644737141767503162483986978`. The Python verifier independently
checks all 116 distinct finite labels at anchor 2, their exact full supports,
and nonzero direction minors. Six further coordinate controls reconstruct
all full cores and planes and check every global resource.

## Files and reproduction

The five modules live in `ArkLib/Research/ProximityGap/Frontier/`.

* `SixteenAffinePencilKernel.lean` — mixed resources and intermediate cap 78.
* `SixteenAffineMixedKernel.lean` — mixed intersections and final cap 74.
* `SixteenAffineFourWitness.lean` — exact 116-message smooth-coset witness.
* `SixteenAffineEndpointField.lean` — certified prime and smooth subgroup.
* `SixteenAffineOperationalKernel.lean` — both operational endpoints, every
  positive width, strict-radius statement, and certified concrete instance.

Build the dependencies once after warming the substrate.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.SixteenAffineMixedKernel ArkLib.Research.ProximityGap.Frontier.SixteenAffineFourWitness ArkLib.Research.ProximityGap.Frontier.SixteenAffineEndpointField
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SixteenAffineOperationalKernel.lean
python3 -B scripts/probes/probe_sixteen_affine_kernel.py
python3 -O -B scripts/probes/probe_sixteen_affine_kernel.py
```

Printed theorem axioms are restricted to `propext`, `Classical.choice`,
and `Quot.sound`. The Python verifier uses only the standard library and
explicit errors that remain active under optimization. No original
production-length prize closure is claimed.
