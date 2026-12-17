# Four operational MCA improvements from a cubic Taylor pivot

The new closed safe error counts are **334,673,871**, **576,695,677**,
**739,421,220**, and **848,161,505**, in rate order `1/2,1/4,1/8,1/16`.
They improve the [quadratic theorem](taylor-parent-mca.md) by **50,355**,
**31,262**, **80,166**, and **194,135** errors respectively.

[CubicParentMca.lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicParentMca.lean)
uses length `2^30` and tolerance `2^-128`. Its `safety` theorem applies to
all injective grids over every prime at least the BLS scalar prime;
`all_width` covers every positive finite interleaving width. With a supplied
smooth grid and the additional hypothesis `p < 2^256`, `production` gives:

| Rate | First failure at least | Inherited upper bound |
|---|---:|---:|
| 1/2 | 334,673,872 | 520,093,680 |
| 1/4 | 576,695,678 | 792,723,457 |
| 1/8 | 739,421,221 | 926,941,185 |
| 1/16 | 848,161,506 | 1,000,341,505 |

The two smaller named benchmark primes fall outside this range.
The [written MCA bounds](full-prize-review.md#mca-progress-at-length-230)
use additional geometric arguments. The exact answers remain open.

## The new identity

Use the same normalized second-order substitution as in the quadratic proof. Write
`(u,v,w)=(V-B+E,V,B)`, with output weights `(0,1,2)`. Put

```
d = u-v
q = u(v+w)-v²
c = u²w+uv²-v³ = u q - v d².
```

The last equality cancels the source monomial `u²v`. The cubic occupies the
source derivative strip `[2,3]`, narrower than a general degree-three
multiple of the quadratic. Its exact image is

```
E(V²+2BV+BE-2B²) + B²(B-2V).
```

Thus `d,q,c` have output orders at least `1,2,2`. This is a cubic **source
polynomial**, not a third-derivative interpolation construction. The existing
second-order separant charge still applies.

[CubicTaylorParent.lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicTaylorParent.lean)
proves the identities, nonvanishing, support envelopes and rank inequality
over every field, including characteristics two and three. For each monomial
`u^r v^a w^b` in `c^k`,

```
r+a+b = 3k,    b ≤ k,    2k ≤ a+2b,    a+3b ≤ 3k.
```

Choose the common parent `d^h w^i q^j c^k`, of degree
`D=h+i+2j+3k` and output order `s=h+i+2j+2k`. For a shaped source block of
total degree `t`, derivative strip `[lo,W]`, and caps `a≤f(b), b≤e`, select
residual monomials `u^(t-D-a-b)v^a w^b` satisfying

```
a+b+D ≤ t,                 b+i+j+k ≤ e,
lo ≤ a+2b+2i+j+2k,         a+2b+2i+2j+3k+h ≤ W,
a+2(j-x)+3(k-y)+h ≤ f(b+i+x+y)    for every x≤j and y≤k.
```

The proved support containment puts every parent multiple in the actual
source block. Multiplication by the nonzero parent is injective, and all
residuals share one truncation map. Consequently

```
rank ≤ |source| - |residual| + countBelow(t-D, hi-s).
```

Lean uses natural subtraction. The finite residual conditions handle empty
supports and impossible degree bounds. Each displacement chooses the minimum
of this bound and the existing rectangular cover bound. The new grade,
primitive-certificate and slot modules carry that estimate to the actual
unscaled local constraints, retaining the quadratic coefficient normalization.

## Exact evidence and the operational assembly

On the four quadratic supports, the additional parents remove 0, 12, 26 and
141 rank units, respectively. The last saving allows an improvement at
sixteenth rate. Searching new source caps gives the four profiles above.

The interpolation orders are 45, 41, 40, 39; derivative ceilings are
19, 25, 33, 39; and shifted heights are 1077, 1454, 1934, 2285.

A concrete sixteenth-rate example has `(t,z)=(38,14)`, 182 source columns,
and a support matching of size 182. The common parent `c^5` has 87 residual
monomials and only 72 residual output coefficients. Therefore the rank is
at most **167 over every field**.
[CubicParentStrictBlock.lean](../../../ArkLib/Research/ProximityGap/Frontier/CubicParentStrictBlock.lean)
proves those dimensions and the upper bound. Exact elimination over `F_101`
gives 167 in the replay. Thus the 15-unit gap is a coefficient identity,
not a missing edge in a support matching.

The independent
[replay](../../../scripts/probes/probe_cubic_parent_mca.py) expands integer
polynomials, checks every selected parent multiple, constructs matching/cover
witnesses, and recomputes the exact source slots and scalar charges. It also
checks the adjacent agreement count `A-1`: all four fixed profiles then
exceed the BLS 128-bit budget. This is a failure of these certificates, not
an impossibility theorem for other supports or proofs. Removing the parent
savings also makes each selected production profile exceed the budget.

The optional `--all-ranks` replay compares every normalized block with exact
elimination over the prime `2^61-1`. For these four profiles every resulting
rank equals the proved upper bound. This is independently replayed finite
matrix evidence; the Lean theorems prove upper bounds and do not import the
elimination result. No floating-point arithmetic or modular experiment is
used to justify a field-uniform upper bound.

## Checks and remaining work

All new Lean files print their axioms; only `propext`, `Classical.choice` and
`Quot.sound` are permitted. No admissions or `native_decide` are used.
Run, from the repository root:

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicTaylorParent.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicParentGrade.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicParentCertificate.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicParentSlots.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicParentStrictBlock.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/CubicParentMca.lean
python3 scripts/probes/probe_cubic_parent_mca.py --all-ranks
```

Missing local imports must first be built with
`./scripts/lake-locked.sh build <module>`. The cubic argument uses the same
normalization as the quadratic one.

The production integration is complete within this theorem chain. The
remaining prize obstacle is to close the much larger intervals above. For
these particular source profiles, the exact rank replay leaves no further
generic rank saving in the individual normalized blocks. More progress
requires different source families, a better way of assembling their
constraints, or a smaller exceptional-scalar charge. The search of nearby orders,
derivative ceilings and source caps does not prove a global optimum.
