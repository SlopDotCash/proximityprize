# Companion challenge review, 12 December 2026

The [leaderboard](https://better.codes/) scores certified IRS reduction thresholds separately from the [two grand challenges](https://proximityprize.org/). The comparison below uses [promoted code fe4eb9d0](https://github.com/proximity-prize/proximity-prize/tree/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6), the eight public PR heads listed below, and SlopDotCash main at `ae281c23e556a9be005f93136067be31f7984101`.

| Profile | Lower, maximize | Upper, minimize | Next centibit requires |
|---|---|---|---|
| KoalaBear sextic, 262,144 sites, width 8 | [69.76 at 1277/4059](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/SubmissionLower/Solution.lean), 179,672 agreements | [116.13 from index 122,369](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/SubmissionUpper/Solution.lean) | 69.77 at 179,662 agreements, 69.78 at 179,652, or 116.12 from index at most 122,362 |
| Binary degree-192 field, 2,097,152 sites, width 64 | [64.16 at 78,787,314/2²⁸](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/SubmissionBinaryLower/Solution.lean), 1,481,627 agreements | [106.24 from index 917,441](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/SubmissionBinaryUpper/Solution.lean) | 64.17 at 1,481,546 agreements, 64.18 at 1,481,466, or 106.23 from index at most 917,378 |

The arithmetic uses `(Q-P)^12800 · 2^B ≤ Q^12800` for lower, with the reverse inequality for upper and integer centibits B. The minimum agreement at radius P/Q is `n - floor(nP/Q)`. Lower scores permit a rational radius inside each grid cell. Upper claims require a whole unsafe suffix starting at a grid point. These are score constraints. The additional [lower](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/Benchmark/TargetLower.lean) and [upper](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/Benchmark/TargetUpper.lean) proof obligations concern respectively the extractor's certified combination error at most 2⁻¹²⁸ and the winning-set density strictly greater than 2⁻¹²⁸ for every radius of that suffix.

## PRs and reusable work

* [#748](https://github.com/proximity-prize/proximity-prize/pull/748) at `a2a6e743` submits binary 64.11, 1,482,028 agreements. Its integer loss bounds specialize to the older binary proof. The promoted score is five centibits higher.
* [#756](https://github.com/proximity-prize/proximity-prize/pull/756) at `caa0db7f` is a method limit. Pairwise Johnson requires at least 1,482,910 integer agreements for n = 2²¹, D = 2²⁰ − 1. Scoring 64.01 permits at most 1,482,831 after applying the agreement ceiling. The promoted certificates already exceed 64.00. The regression in this repository checks the scope of the Johnson argument.
* [#762](https://github.com/proximity-prize/proximity-prize/pull/762) at `d58f7857` uses the binary-domain locator's coefficients to restrict possible Frobenius exponents. At exponent nine it shows the final source has at most one marked domain zero (`NativeJointNineMarker6416.lean`).
* [#763](https://github.com/proximity-prize/proximity-prize/pull/763) at `fe4eb9d0` replaces the first discriminant estimate using a characteristic-two square identity and refined Hasse loss terms (`AlphaDiscBreaker6416.lean`).
* [#764](https://github.com/proximity-prize/proximity-prize/pull/764) at `d69907e3` separates full and partial Frobenius powers, bounding the logarithmic derivative from the parity of local orders (`TerminalPowerLog6416.lean`).

The three PRs #762–764 all claim 64.16 at 78,787,314/2²⁸ with identical `Solution.lean` blob `bc5b55c12c67c63e920effbf033d280599e11935`. Their proof trees differ. They have respectively 304, 206 and 230 modified Lean blobs absent from the baseline and other PR changes. [The benchmark scored #763 at 64.16](https://github.com/proximity-prize/proximity-prize/pull/763#issuecomment-7651039697) and promoted it on 12 December. The other two proposals closed after the new score became the threshold. Each changes only the binary lower track. Parity, the explicit 21-dimensional binary subspace, and characteristic-two power descent do not transfer directly to odd prime fields.

### The next binary proposal

[#765](https://github.com/proximity-prize/proximity-prize/pull/765) at `2101c2cec` claims 64.17 at 78,797,584/2²⁸. Its [benchmark](https://github.com/proximity-prize/proximity-prize/actions/runs/48974473623) was pending at the 12:40 UTC review. All changes are confined to the binary lower track. Comparing it against #764 shows six added total-degree modules. The logarithmic derivative file is identical.

[PowerTotalProfileBudget6407](https://github.com/proximity-prize/proximity-prize/blob/2101c2cec61c4d5cda1ac80bd221a84d8015248f/ProximityPrize/SubmissionBinaryLower/PowerTotalProfileBudget6407.lean) charges a common order-two cost at each site and then corrects it using counts for four exceptional classes. This lets a cheaper site offset an expensive one. The [downstream rank argument](../../ArkLib/Research/ProximityGap/Frontier/McaAdaptiveContact.lean) applies that idea to finite families of linear maps. It permits signed corrections and retains the pointwise cost hypothesis at every site. The binary budgets and geometric estimates need separate proofs in the relevant field.

### Binary 64.18 and third-order tangent constraints

[#767](https://github.com/proximity-prize/proximity-prize/pull/767) at `b0b0f33b` claims 64.18 at 78,807,853/2²⁸. This permits 1,481,466 agreements, 161 fewer than the promoted score and 80 fewer than #765. The next centibit requires at most 1,481,386. The 232 changes relative to `fe4eb9d0` stay within the binary lower track. [LowTangentThird6418](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/LowTangentThird6418.lean) adds a third-order tangent estimate. [The Hasse loss argument](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/AlphaDiscBreakerTransportLossHasse6418.lean) separates even multiplicities and higher derivatives by site type. We checked the radius, count and score from the submission tree. Verification of the entire candidate is a separate benchmark step.

The [Frobenius order lemmas](../../ArkLib/Extensions/Data/Polynomial/FrobeniusOrder.lean) generalize the [first-discriminant argument](https://github.com/proximity-prize/proximity-prize/blob/b0b0f33b2fb52d8e24e53aef2c96e2d66b666e8e/ProximityPrize/SubmissionBinaryLower/AlphaDiscBreaker6418.lean) to prime characteristic p. At a point sᵖ, a root of order 1 + pk of aᵖ + X uᵖ forces a root of order k of u (order zero is allowed). Two unequal residues modulo p prevent cancellation. A second lemma bounds the total multiplicity retained by a nonzero derivative. It charges at most one unit at a root, and charges zero when p divides the multiplicity. [Regression examples](../../ArkLib/Tests/Data/Polynomial/FrobeniusOrder.lean) cover signed orders, characteristic three, and the binary even-multiplicity sum.

### Two reusable arguments from the next KoalaBear proposal

[#766](https://github.com/proximity-prize/proximity-prize/pull/766) at `eaccad169` claims 69.77 at 174/553, requiring 179,662 agreements. The [four-window proof](https://github.com/proximity-prize/proximity-prize/blob/eaccad16921ea207491a723c30b3ab80a1d5a120/ProximityPrize/SubmissionLower/Solution.lean) keeps the upper two windows. Its [independent verification](https://github.com/proximity-prize/proximity-prize/actions/runs/48975774161) was pending at 13:01 UTC. The changes are confined to the KoalaBear lower track.

* [Two-direction filtration](../../ArkLib/Extensions/Data/LinearAlgebra/TwoDirectionFiltration.lean) bounds the sum of dimensions on an interval by its endpoints. The spaces are nested, the two operators commute and send each level into the preceding level. If both images of a vector stay at the same level, the vector must belong to the next smaller space. With $d_i$ the dimension at level $i$, the prefix estimate for $l \ge 1$ is $3\sum_{i=0}^{l-1}d_i \le (2l+1)d_0+(l-1)d_l$.
* [Transverse directions](../../ArkLib/Extensions/Data/Polynomial/Multivariate/TransverseDirections.lean) selects two common directions for a finite family of prime ideals in $n$ variables. Each ideal needs a pair of polynomials with a nonzero Jacobian minor modulo the ideal. Encoding the minors as univariate polynomials excludes at most $n^2-1$ parameters per ideal. For $r$ ideals, more than $r(n^2-1)$ candidate scalars suffice, including over finite fields. For four variables that is at most 15 excluded scalars per ideal.

Both results concern local linear algebra. Applying them to an IRS protocol still requires the concrete filtration, minor witnesses and global counting argument.

## Hasse derivatives and local multiplicity

A portable result comes from SinatrasC's [Jet4_HasseOrder](https://github.com/proximity-prize/proximity-prize/blob/4533893ea5c4fb012e057c68fb3f2381b0ceac26/ProximityPrize/SubmissionLower/Jet4_HasseOrder.lean), Git blob `92b6a823fa7bbd293ae863ec799ca95e5c422133`, Apache-2.0. The [downstream adaptation](../../ArkLib/Extensions/Data/Polynomial/Multivariate/HasseVanishing.lean) uses the existing `ArkLib.MvPolynomial.hasseDeriv`. Over perfect fields, vanishing of all Hasse derivatives below order d modulo a prime ideal implies membership in the dth power of the maximal ideal after localization. Failure of local membership gives a minimal derivative outside the prime with a quantitative total-degree drop.

The promoted [KoalaBear upper proof](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/ProximityPrize/SubmissionUpper/OrbitPencil.lean) also illustrates a rational pencil on a 512-by-512 grid with 272 whole fibres and a 511-point core. Its specific counting constants depend on the challenge field and grid.

## Submission decision

No eligible improvement was found on the audited downstream main. At length 2³⁰ over primes at least the BLS scalar prime, the [progress ledger](https://github.com/SlopDotCash/proximityprize/blob/ae281c23e556a9be005f93136067be31f7984101/docs/research/proximity-gap/PROGRESS.md) records written half-rate first-failure lower bounds of [350,468,087 for list decoding](../research/proximity-gap/mixed-half.md) and [342,271,825 for MCA](../research/proximity-gap/mca-small-surfaces.md). We replayed the list calculation at 723,273,738 agreements and the MCA calculation at 731,470,000 agreements, including all 247,108 signed cases. The strongest global arguments here remain written. Separately, [PR #1774](https://github.com/SlopDotCash/proximityprize/pull/1774) gives a Lean theorem bounding the first half-rate list failure from below by 344,852,781 for every positive width on a smooth grid when the BLS scalar prime ≤ p < 2²⁵⁵. The floor is 344,919,094 for 2²⁵⁵ ≤ p < 2²⁵⁶. The protected targets require the combined extractor bound or the prescribed winning-set suffix on an extension-field profile. We found no matching `ProtocolClaim` or `ProtocolClaimUpper` candidate. The [older Toy leaderboard](proximity-prize-leaderboard.md) uses a different scalar. The [official verifier contract](https://github.com/proximity-prize/proximity-prize/blob/fe4eb9d0a2ccfbe505bec8cb76ff4614fd4396e6/README.md) requires track-local proofs on pinned dependencies with only the permitted axioms and independent verification of the exact revision.

## Reproduction

Use a local clone including pull-request refs. The Lean check assumes the downstream HasseDerivative module has been built. The [comparison script](../../scripts/integration/compare_prize.py) reads Git trees and checks exact score inequalities. It reports a null next target if the score would require an inadmissible radius. The unique blob count covers modified Lean contents under submission roots, excluding contents found elsewhere in the baseline ProximityPrize tree or among other PR changes. It neither executes candidate files nor verifies Lean proofs.

```sh
git clone --no-checkout https://github.com/proximity-prize/proximity-prize /tmp/prize
git -C /tmp/prize fetch origin '+refs/pull/*/head:refs/remotes/prs/*'
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  a100198d a2a6e743 caa0db7f d58f7857 fe4eb9d0 d69907e3
uv run --no-project --python 3.12 python scripts/integration/compare_prize.py /tmp/prize \
  fe4eb9d0 a2a6e743 caa0db7f 2101c2cec eaccad16 b0b0f33b
uv run --no-project --python 3.12 python scripts/tests/test_compare_prize.py
./scripts/pg-iterate.sh ArkLib/Extensions/Data/Polynomial/Multivariate/HasseVanishing.lean
```
