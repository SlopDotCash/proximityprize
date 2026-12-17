# Full plane counts at five agreements

For every field, every injective 32-site evaluation grid, and every scalar
received pair for the degree-less-than-two Reed–Solomon code, there are at
most **686 nonjoint finite MCA labels at five agreements**. More strongly,
there are at most 686 nonjoint full affine planes containing five or more
received sites, including the vertical chart.

Outside characteristic three the bound improves to **672**. Together
these proofs determine both operational thresholds on smooth 32-site
cosets at budgets **672–1,127**, including every positive width. The
[written proof](affine-direction-prices.md) goes further, to budget 631.

## The new price

Let L be the set of full four-site joint cores. For a full plane S, write
s for its size, l for the number of its four-cores, w for the size of their
union, H=4l-w, N for the number of **ordered** intersecting core pairs, and
T for the number of nonjoint triples. Every five-rich full plane satisfies

    1248 + 1652 H + 47 N <= 156 T + 312 l(s-4).                 (1)

The coefficient 312 charges every exterior site in a core's pencil.
The H term charges repeated incidences at a received site, and the N
term charges core pairs.
Keeping these three resources together is stronger than the prior 705 proof.

For s>=6, (1) follows from these incidence inequalities.

    w <= s,       H+w=4l,      4l <= w floor((s-1)/3),
    N <= l(l-1),  N <= 4l(floor((s-1)/3)-1),
    2(s-4)l <= T,              3N <= 2T,
    choose(s-1,2) <= T,
    8al <= N + a(a+1)w         for every nonnegative a.

The last inequality sums `2ad <= d(d-1)+a(a+1)` only over covered sites.
The Lean certificate case-splits s and l; w, H, N and T remain arbitrary
natural numbers. The independent integer replay checks 1,216,459 retained
profiles. Its only equality profile is `(s,l,w,N,T)=(13,13,13,156,234)`.
The projective plane of order three realizes this profile, so the certificate
correctly retains small characteristic. At s=5, H=N=0 and the existing full
five-site lemma gives T+2l>=8, exactly what (1) needs.

## All resources come from the actual rows

The new geometric module proves the following, without geometric assumptions
on the input beyond Reed–Solomon membership and grid injectivity.

* Exterior sites of distinct full planes through one core are disjoint.
  Hence `sum_S l_S(s_S-4) <= 28|L|`.
* At a covered site choose one incident core. Every other incident core
  spans a full plane with the anchor. Consequently
  `sum_S H_S >= sum_i (d_i-1)_+`, where d_i is the global four-core degree.
* The existing full-plane partition gives `sum_S N_S = sum_i d_i(d_i-1)`
  and `sum_S T_S + 4|L| <= 4960`.

At every site `d<=10`, and the new exact point certificate is

    2028d <= 1652(d-1)_+ + 47d(d-1) + 2592.

Sum it over all 32 sites and use `sum d=4|L|`. Summing (1) then gives

    1248 M <= 156*4960 + 32*2592,
    M <= 8924/13 < 687.

`AffinePencilMcaKernel.five_plane_count` proves this whole implication on
actual rows. `mca_five_count` composes the existing injection of literal
nonjoint `mcaEvent` labels into complete planes. There is no conditional
local price, asserted finite geometry hypothesis, or transfer from
characteristic zero in either theorem.

## The 672 bound outside characteristic three

If a plane contains a full core of size at least five, each four-core
leaves at least three points outside it. The corresponding three pairs
per four-core are all distinct. Thus when `3l > choose(s-5,2)` there
can be no longer core. Write `a` for the number of full three-cores.
Every joint triple is then a three-core or lies on a four-core, so

    choose(s,3) <= T + a + 4l,        3a + 6l <= choose(s,2),
    3 choose(s,3) <= 3T + choose(s,2) + 6l.

At thirteen sites the [small-grid exclusion](affine-small-grid-exclusions.md)
bounds the number of four-cores by ten outside characteristic three.
With these two refinements the local price simplifies to

    8 + 13 H <= T + 2 l (s-4).

At five sites this uses the original five-site estimate and H=0.
At larger sizes the verifier checks 1,216,454 integer profiles and
`AffinePencil672Kernel.local_price` proves the inequality in Lean.
Globally the triple and pencil terms give at most `4960 + 52|L|` on
the right. The local excesses sum to at least `4|L| - 32`. Cancelling
`52|L|` gives `8M <= 4960+416`, or **M <= 672**.

## Operational endpoint and concrete field

On every smooth 32-site coset, at every positive finite width, budgets

    672 <= floor(q/2^128) <= 1127

have first MCA failure **28 errors**, with good real radii `[0,7/8)`.
The independent list result has first failure **31 errors**, with good radii
`[0,31/32)`. Smoothness is needed for the adjacent four-agreement lower
witness. The universal 686 estimate covers the upper part. No power
of three has budget 672 through 685 since

    3^86 < 672 * 2^128 < 686 * 2^128 <= 3^87.

Consequently the operational theorem has no characteristic restriction.
For budget 672 the concrete prime is `688147 * 2^118 + 1`, with Lucas
base 3 and order-32 generator `14019090853166627249017992706499909897808`.
The budget-686 field is

    p = 703165 * 2^118 + 1
      = 233666650914025092442601372885507123445761.

Its complete Lucas certificate uses base 3 and the prime factors
`2,5,67,2099` of p-1. Lean certifies primality, the order-32 generator
`112954792251879878947479842124703036565852`, budget 686, and p<2^256.
The independent verifier checks all 1128 distinct four-hit finite labels,
their exact full supports, and nonzero direction minors at anchor 2 over
both fields. Each label is a literal nonjoint failure.

## Files and reproduction

The following Lean modules are in `ArkLib/Research/ProximityGap/Frontier/`.

* `AffinePencilGeometryKernel.lean` — actual exterior-pencil and cover resources.
* `AffinePencilPriceKernel.lean` — local and point integer certificates.
* `AffinePencilMcaKernel.lean` — full 686-plane and literal MCA theorems.
* `AffinePencilEndpointField.lean` — certified budget-686 field and grid.
* `AffinePencilOperationalKernel.lean` — scalar, every-positive-width,
  supremum, list, and certified-endpoint operational statements.

After the existing warm-up, compile necessary imports and check the client:
* `AffinePencilSparseKernel.lean` proves the outside-pair and joint-triple inequalities.
* `AffinePencil672Kernel.lean` gives the improved local and global prices.
* `AffinePencil672Operational.lean` proves the 672 endpoint and field-order sieve.

```sh
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffinePencilGeometryKernel ArkLib.Research.ProximityGap.Frontier.AffinePencilPriceKernel ArkLib.Research.ProximityGap.Frontier.AffinePencilMcaKernel ArkLib.Research.ProximityGap.Frontier.AffinePencilEndpointField
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffinePencilOperationalKernel.lean
scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.AffinePencil672Kernel
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/AffinePencil672Operational.lean
python3 -B scripts/probes/probe_affine_pencil_kernel.py
python3 -O -B scripts/probes/probe_affine_pencil_kernel.py
```

The verifier uses only the Python standard library, exact arithmetic and
explicit errors. It independently reconstructs all full lines and planes
for five 32-site received-pair configurations, including mixed large cores
and ten concurrent four-cores. Its projective-plane control tests the
characteristic-three equality case, rather than extrapolating from small
fields. All printed kernel theorem axioms are among `propext`,
`Classical.choice` and `Quot.sound`.

The [odd-characteristic proof](affine-odd-kernel.md) treats the
four-agreement bound of 1413. Both the exact five-agreement maximum
and the production-length thresholds remain open.
