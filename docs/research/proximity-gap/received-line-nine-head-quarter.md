# Nine conditioned heads and a nonlinear cofactor reserve

[The compatibility reserve](received-line-compatibility-reserve.md) adds 1,250
safe errors by charging contacts missed by an actual section.

At length **2^30**, dimension **2^28**, and tolerance **2^-128**, the new
operational Lean theorem proves MCA safety through **531,864,000 errors**.
This adds **23,708** safe errors over the previous kernel-checked endpoint
531,840,292. On every smooth domain over the named second prime, the actual
first failure belongs to **[531,864,001, 553,648,129]**. Every positive
interleaving width is covered by the safety theorem.

The field is

```
P2 = 2^30 (2^129 + 13) + 1
   = 730750818665451459101842416358141509841924915201.
```

Its scalar budget is floor(P2 / 2^128) = 2^31. This result does not improve
the stronger applicable bounds in the BLS-to-256-bit regime, any LIST cell,
or another rate. The written P2 quarter first-failure floor 536,030,001
remains **4,166,000** errors above the new operational floor.

## The operational allocation

The preceding [shared-degree proof](received-line-shared-quarter.md) grouped
all populations with at least six removed rich heads into one case. The
head mass in that group is largest at nine heads. The new certificate
conditions on `min(j,9)` heads, where `j` is the actual number removed.
Cases six, seven and eight therefore use their own head mass; the last
case uses nine actual heads and the maximum mass over every `9 <= j < 55`.
All interpolation surfaces and their prescribed orders are constructed by
the existing `ReceivedLineSharedPopulation.badCount_le` theorem.

The new allocation also chooses the supporting plane-degree and value-degree
prices separately in each head-count case. The shared companion plane degree
is charged once, across the distinct assigned factors. All actual parent
value degrees and factor degrees are checked, including the small-degree
fallbacks and negative untruncated parent defects.

The parameters are `e=531864000`, `t=541877824`, `d=268435455`, head
threshold `H=2077594`, cropped core size `c=541877569`, and `J=55`.
The primary order is 27 with value cap `53-p`; its drop is zero at `p=0`
and one otherwise. The companion shapes and exact quadratic interpolation
envelopes are included in the certificate.

| Conditioned heads p | Largest total bad-scalar charge |
|---:|---:|
| 0 | 775,926,068 |
| 1 | 1,219,097,575 |
| 2 | 1,669,664,070 |
| 3 | 2,109,999,429 |
| 4 | 2,039,315,228 |
| 5 | **2,147,411,795** |
| 6 | 2,053,429,589 |
| 7 | 2,126,766,808 |
| 8 | 2,029,516,523 |
| 9 | 2,084,262,410 |

The worst case has five heads and actual parent value degree 48. The
budget slack is **71,853**. Keeping these same six-head component prices
but restoring the aggregated head cap gives **2,172,242,523**, exceeding
budget. Thus separating the head-count cases matters to this certificate.
Other allocations with six heads may still improve this result.

[ReceivedLineNineHeadQuarterCertificate.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterCertificate.lean)
checks the ten head/shape cases and **11,560** nonlinear allocation rows
by kernel reduction.
[ReceivedLineNineHeadQuarterSafety.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterSafety.lean)
proves the unrestricted bad-scalar bound and safety on **every injective**
length-2^30 grid over a finite field of cardinality at least 2^159 and
characteristic greater than **1,521,592,929,688**. It discharges both guards
for literal P2.
[ReceivedLineNineHeadQuarterAnswer.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterAnswer.lean)
combines safety with the existing smooth four-cubic witness to bound
`RankReview.mcaAnswer`. No conditional component cap or supplied geometry
is assumed by these operational conclusions.

## A loss reserve from the full discriminant

A separate new result controls the loss of a cofactor. Let `F` be a nonzero
polynomial in coordinate `X`, scalar `Z`, and value `Y`, over any field. Set
`b=deg_Y F`, `W=wt_d F`, and let `r_x` be its actual order in
`(X-x, Y-u_x-Z v_x)` at each of `n` distinct coordinate sites. Define the
**signed** loss

```
loss(F) = W + e b - sum_x r_x.
```

If `b >= 2` and `disc_Y F != 0`, then

```
sum_x discOrdQuad(b,r_x) <= (2b-2)W - b(b-1)d,
2 loss(F) >= b (2e+d-n).
```

The first inequality uses the full discriminant degree, without subtracting
one per site as in a squarefree-height estimate. The divisors
`(X-x)^discOrdQuad(b,r_x)` are pairwise coprime. For every integer
`0 <= a < b`,

```
2a r <= discOrdQuad(b,r) + a(a+1).
```

This includes the saturated tail `r>b`. Summing and choosing `a=b-1`
cancels the `W` term and gives the second inequality. The proof keeps the
natural subtraction and proves it is untruncated from `W >= bd` before
passing to signed arithmetic.

[ReceivedLineComponentLoss.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineComponentLoss.lean)
proves this for **every polynomial with nonzero discriminant**, including
reducible cofactors and coordinate content. For an irreducible polynomial,
it suffices that the characteristic does not divide `b`; that condition
supplies the nonzero discriminant. Additivity proves the corresponding
bound for every repeated power of such an irreducible factor.

In particular, if `Q=F H`, `F,H` are nonzero, `deg_Y H >= 2`, and
`disc_Y H != 0`, then

```
2 loss(F) + deg_Y(H) (2e+d-n) <= 2 loss(Q).
```

The theorem `natural_cofactor_reserve` also supplies the allocation-ready
form: when the chosen factor has nonnegative signed loss and `2e+d>=n`,
its natural positive loss plus `ceil(deg_Y(H)(2e+d-n)/2)` is at most
the natural positive parent loss. It rounds the reserve upward once.

At the new production endpoint, `2e+d-n=258421631`: a separable cofactor
of value degree 15 must reserve at least **1,938,162,233** integer loss.
This is a genuine cofactor restriction, but it is **not used in the new
numerical endpoint**. The unrestricted interpolation parent can have
repeated value-linear factors, so its whole complementary factor is not
automatically value-separable.

[ReceivedLineLossExclusion.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossExclusion.lean)
combines the lower loss with an actual avoiding section of the full cofactor.
If a nonlinear irreducible `f` divides a nonzero parent `Q`, the parent has
weight at most `W` and total received order at least `R`, and the assigned
polynomial sections exceed the proved resultant cutoff, then

```
deg_Y(f) (2e+d-n) <= 2 max(0, W+e deg_Y(Q)-R),
```

provided `2e+d>=n` and the characteristic avoids `deg_Y(f)`. The section
and error hypotheses are explicit; the upper factor loss is derived, not
assumed. Conversely, failure of this inequality bounds the actual section
population by the resultant cutoff. The exact replay identifies **3,834**
rows where this new exclusion applies. Those exclusions are not needed by
the operational table above.

## Why the remaining linear-factor case cannot be omitted

The restrictions above are necessary. On any injected `n`-site domain,
let `t=n-e >= d`, `F=Y-X^t`, `u_x=x^t`, and `v_x=0`. The value derivative
is one, so every received-line order is exactly one. Its weight is `t`,
and hence `loss(F)=t+e-n=0`. If `2e+d-n>0`, the degree-proportional lower
bound is false for this value-linear factor. For `F^a`, with `a>=2`, the
loss stays zero and the discriminant vanishes, showing why nonzero
discriminant cannot be omitted from the reducible theorem.

The same polynomial identities apply at literal P2 and the production
parameters above. This is an obstruction to a proposed cofactor estimate,
not an MCA failure witness: no over-budget family of low-degree sections
is asserted. The probe checks the orders independently by translation on
finite examples and separately checks the production arithmetic.

## Sharing loss across factors

Three modules handle the loss calculation.

- [ReceivedLineLossPrice.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossPrice.lean)
  proves scaled four-corner section-price certificates and exact allocation.
- [ReceivedLineLossAccounting.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossAccounting.lean)
  uses the same factor assignment to share companion plane degree and
  positive parent loss, with repetitions and content allowed.
- [ReceivedLineLossPopulation.lean](../../../ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossPopulation.lean)
  constructs the heads, both surfaces, sections, and allocation, leaving only
  explicit arithmetic table tests for an unrestricted bad-scalar bound.

These do not furnish a further numerical cutoff. Their current loss-price
majorant truncates its constant term before adding the loss charge. That
can be loose. More fundamentally, without a reserve for the complement,
one factor can still take the whole parent loss. The new discriminant
reserve handles nonlinear irreducible powers and separable complementary
products, but the remaining repeated linear case needs additional structure.

## Reproduction

```sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossPrice.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossAccounting.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossPopulation.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineComponentLoss.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineComponentLoss
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineLossExclusion.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterCertificate.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineNineHeadQuarterCertificate
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterSafety.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineNineHeadQuarterSafety
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ReceivedLineNineHeadQuarterAnswer.lean
./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.Frontier.ReceivedLineNineHeadQuarterAnswer ArkLib.Research.ProximityGap.Frontier.ReceivedLineComponentLoss ArkLib.Research.ProximityGap.Frontier.ReceivedLineLossPopulation ArkLib.Research.ProximityGap.Frontier.ReceivedLineLossExclusion
python3 scripts/probes/probe_received_line_nine_head_quarter.py
python3 scripts/probes/probe_received_line_component_loss.py
```

The numerical replay independently checks direct and closed interpolation
counts, the unrounded rational prices, **52,101** interior/boundary controls,
and **2,796** negative untruncated parent defects. Its JSON supplies choices.
The universal coverage is independently proved in Lean. All reported
axioms are among `propext`, `Classical.choice`, and `Quot.sound`. No
admissions, native evaluation proofs, or floating arithmetic are used.

The algebra replay checks 36 explicit polynomial families, 144 local orders,
3,780 supporting-line inequalities, 108 repeated-power controls, a reducible
separable example, 16 failures of omitted guards, 7,776 subtraction-kink
controls, and 11,664 scaled rectangle interiors. Its polynomial arithmetic
uses sparse exact multiplication; the run takes 13.47 seconds and 93,008 KiB
peak RSS, with a 4 GiB address-space cap. This computation is a control for
the universal Lean proofs, not a replacement for them.
