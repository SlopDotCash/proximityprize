# Half-rate interpolation with grade-dependent supports

The [fixed-support obstruction](taylor-difference-and-sparse-ranks.md)
explains why it is useful to let the support vary with degree.

The nested support below gives **334,706,659 safe half-rate errors**, an
improvement of **29,064** over the end-to-end Lean shifted-cubic safe count
334,677,595. The complete Lean interpolation, recovery, all-width safety
and operational threshold proofs pass with only `propext`, `Classical.choice` and `Quot.sound`.

The change is to the interpolation source space. All required local contact
conditions and the exact correlated-pair conclusion are retained. A positive
jet pair can remain available at low total degrees while being removed at
higher degrees. This avoids the loss from deleting that pair at every degree.

## Rank theorem

A local row of total jet grade `t` annihilates any source monomial whose total
jet degree is smaller than `t`, at arbitrary centers and received values. Thus
its containing positive-jet support `P_t` only needs to include pairs from
source columns of degree at least `t`. The support used in a rank bound may
shrink with the row grade. No relation between different `P_t` is required if
these individual inclusions are supplied.

[GradeDependentRank](../../../ArkLib/Research/ProximityGap/Frontier/GradeDependentRank.lean)
proves this comparison over every field. It then applies the existing cubic
parent theorem to each grade's containing support.
[GradeDependentCertificate](../../../ArkLib/Research/ProximityGap/Frontier/GradeDependentCertificate.lean)
constructs a primitive polynomial interpolation kernel and carries its scalar
height through specialization.
[GradeDependentSlots](../../../ArkLib/Research/ProximityGap/Frontier/GradeDependentSlots.lean)
provides exact location slots for caps `f(t,b)` that decrease with `t`, retaining
the existing recovery caps and shifted coefficient-height invariant. These
three modules have passed Lean with only `propext`, `Classical.choice` and
`Quot.sound`.

## Production profile

Write a source monomial as `X^x Y₀^(t-a-b) Y₁^a Y₂^b`. The parameters are
`n=2^30`, `k=2^29`, multiplicity 44, derivative weight ceiling 19, top exponent
8, total degree ceiling 60, scalar height 1140 and incidence cut 547,008,121.
For each `b=0,...,8`, the allowed first-jet exponents are `0 ≤ a ≤ f(t,b)`:

| Total degree | First-jet caps in increasing top exponent |
|---|---|
| 0–54 | 19, 17, 15, 13, 11, 9, 7, 5, 2 |
| 55–56 | 18, 17, 15, 13, 11, 9, 7, 5, 2 |
| 57–58 | 17, 16, 15, 13, 11, 9, 7, 5, 2 |
| 59–60 | 16, 15, 14, 13, 11, 9, 7, 5, 2 |

The location bound is `x < 44 A + a + 2b − (k−1)t`, with `A=739,035,165`.
Each source coefficient has scalar degree at most `1140−t`. The resulting
counts are:

| Quantity | Exact value |
|---|---:|
| Ungraded source dimension | 76,940,063,166,959 |
| Summed local rank | 71,392 |
| Scalar coefficient surplus | 15,315,673 |
| Paid scalar exceptions | 154,085,853,944,870,046,270,943,965,407,645,265,390 |
| BLS exception budget | 154,095,187,621,958,656,428,822,154,526,901,524,485 |

The top six grade ranks are `51,36,21,12,4,0`. Low grades use 36 integer
common-parent witnesses; rectangular covers suffice on the altered high
grades. The operational theorem is
[GradeDependentHalfMca](../../../ArkLib/Research/ProximityGap/Frontier/GradeDependentHalfMca.lean).

## Checks and scope

Build the production module and its three prerequisites on a warm checkout.

```sh
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.GradeDependentHalfMca
```

The production proof evaluates sixteen small row sums in the kernel and combines
the checked values symbolically. The row cost is 85,811,756,504,449,024 scalar
equations against 85,811,756,519,764,697 source coefficients. Lean computes both totals
from the rank and slot definitions. All seven principal production declarations have an axiom report.

The following command checks the arithmetic independently.

```sh
python3 scripts/probes/probe_grade_dependent_half_mca.py --all-ranks
```

It checks the source counts in two ways, all scalar charges with exact
rational arithmetic, all 1,910 nonempty production blocks modulo `2^61−1`,
and the 33 nonempty altered blocks over the actual BLS scalar prime. All 378
altered displacement blocks also satisfy the cover bounds in characteristics
2, 3, 5 and 101. Integer parent containment is checked separately. These
computations do not replace the universal Lean rank proofs.

The translation controls include 192 full matrices and 672 grade matrices.
Their origin ranks split across displacement blocks. A boundary example
explains the support hypothesis: with multiplicity one, the lone source
`Y₀Y₁` has zero local rank at the origin but rank one at received value one.
Its translated image contains `Y₁`. This refutes an unguarded origin comparison
for nonnested supports; it does not exclude other valid ways to use them.

The initial multiplicity-45 nested profile gained 27,137 errors. Searching
nearby multiplicities, weights and top caps produced the stronger profile
above. Subsequent prefix additions and suffix deletions across all grades
found no further gain at these two profiles. This is a local search result,
not an optimality theorem. For the final fixed profile, one more error leaves
a variable deficit of 252,074,131 at height 1140; height 1141 exceeds the
exception budget by 124,185,928,042,442,959,121,347,161,224,677,721.

The operational theorem covers every positive interleaving width on every
injective prime-field grid of length `2^30`, for primes at least the BLS scalar
prime, at tolerance `2^-128`. The smooth-domain threshold remains an interval;
its first failure lies in **[334,706,660, 520,093,680]** for every supplied
smooth domain with `P_BLS ≤ p < 2^256`. There is no new failure witness or
exact threshold. Smaller named prime benchmarks and LIST bounds are unaffected. The prior fixed-support obstruction
kept one positive support at all grades and fixed the recovery caps; it did
not exclude this construction, the changed multiplicity, or other interpolation
conditions. No global impossibility claim is made about cross-site or
cross-displacement dependencies.

The [full review](full-prize-review.md) compares this Lean proof with the
higher written first-failure floor. A separate [class cap
calculation](rebalanced-class-mca.md) improves the quarter and sixteenth rates.

A further exact search tested suffix deletions of one first-jet boundary and
simultaneous decrements of one, two or three across contiguous top-jet classes,
starting at every grade from the multiplicity to the degree cap. On the current
quarter-, eighth- and sixteenth-rate profiles these moves gave no gain. Nearby
multiplicities, derivative weights and top caps also gave no gain in the tested
range. These finite searches are diagnostics, not global obstructions.
