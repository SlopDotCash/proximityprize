# One-anchor rate-1/2 list failure in the sponsor regime (triple-block certificate)

Snapshot of 2026-11-29. [Lean module](../../../ArkLib/Research/ProximityGap/Frontier/AnchoredHalfRateSponsorList.lean)
· [Probe](../../../scripts/probes/probe_anchored_half_rate_sponsor_list.py)

**Result.** For every finite field with `|F| < 2^256`, every smooth domain of length `n = 2^30`
and every positive interleaving width, some closed Hamming ball of radius **524,288,001** errors
(relative `524288001/2^30 = 0.48828...`) contains more than `B = ⌊|F|/2^128⌋` codewords of
`RS[D, 2^29]`. So the first failing rate-1/2 list count in the sponsor regime is at most
524,288,001, below the 528,482,305 of `SmoothReservedListBoundary.first_failure_le`.

**Priority.** The same bound was already kernel-checked by
`CarbonListConstHalfBase256.rate_half_finite_failure` (every smooth length `256m`, at `125m + 1`
errors; [note](carbon-listconst-half-base256.md)). That module uses the squared locator
`L_T(1)^2` and a windowed census of the leaf signature `flat 6 7`. This module is an independent
second certificate: it uses the signed locator directly and an exact count of an explicit family.
`agrees_with_base256` derives the same prize-form statement from the earlier module, as a
consistency check. The sponsor table in [grand-challenge-theory.md](grand-challenge-theory.md)
(rate-1/2 list failure 528,482,305, radius 0.4922) predates both modules and should read
524,288,001 (0.48828).

## Kernel-checked statements

All eleven `#print axioms` reports are `[propext, Classical.choice, Quot.sound]`.

| Theorem | Statement |
|---|---|
| `card_members` | The triple-block family (below) has exactly `217,086,736,916,601,413,743,052,182,360,046,649,429,240` members of size 129 (about `2^137.317`). |
| `member_weight` | If `ω^256 = -1` and `ι = ω^128`, then `∏_{j ∈ T} ι(ω^{-j} - ω^j)` is the same field element for every member `T`. |
| `locator_one` | For every member, `∏_{j ∈ T} (1 - ω^{2j}) = (-ι)^{|T|} · ω^{Σ_{j∈T} j} · memberWeight ω`. |
| `quotient_family` | For every `B < 2^128`, more than `B` members of size 129 share one exponent sum modulo 512. |
| `cyclic_failure` | Any field, `g` of order `512m`, the cyclic domain grouped into 256 fibres of size `2m`, any `B < 2^128`: `B < Λ(RS[·, 256m]^{width}, (250m + 1)/(512m))`. |
| `smooth_failure` | Same for every smooth domain of length `512m` over a finite field. |
| `cyclic_sponsor_failure` | `|F| < 2^256`, `g` of order `2^30`: `⌊|F|/2^128⌋ < Λ(RS[·, 2^29]^{width}, 524288001/2^30)`. |
| `sponsor_list_failure` | Every smooth `D` with `|D| = 2^30`, `|F| < 2^256`, every width `> 0`: `⌊|F|/2^128⌋ < Λ(words D 2^29 width, 524288001/2^30)`. |
| `sponsor_prize_failure` | The prize form `ε* · |F| < Λ(words D (prizeDimension 0) width, gridPt 524288001)`. |
| `sponsor_first_failure_le` | `RankReview.listAnswer` at rate 1/2 returns some `e ≤ 524,288,001`. |
| `agrees_with_base256` | `sponsor_prize_failure`, derived instead from `CarbonListConstHalfBase256`. |

`Λ` is `Code.Lambda`: the largest number of codewords in a closed relative Hamming ball.

## Construction

Index the order-256 quotient `μ_256 = ⟨ζ⟩` by exponents. The 254 exponents other than 0
(label 1, the anchor) and 128 (label -1, the reserved fibre) split into the root pair
`{64, 192}` and 42 blocks `{2c, 256-2c, c, 256-c, 128-c, 128+c}`, one for each `c < 64` of
2-adic valuation 0, 2 or 4. These are the parent and two child pairs of the halving tree at
levels (1,2), (3,4), (5,6). A block is in one of ten states: one exponent from each of its
three pairs (eight orientations, 3 roots), both child pairs (4 roots), or the parent pair (2 roots).
The root pair contributes one exponent.

- **Weights.** With `W(x) = ι(x⁻¹ - x)`, the in-tree identities `reverse_weight` and
  `double_weight` give `W(ω^{256-j}) = W(ω^j)` and `W(ω^{2c}) = W(ω^c) W(ω^{128-c})`. Every
  state of a block therefore contributes `W(ω^{2c})^2`, so the weight product is constant on
  the family. By `signed_locator`, `L_T(1) = (-ι)^{129} ω^{r(T)} K`, which depends only on
  `r(T) mod 512`. The constant term `L_T(0) = -(ω^{r(T)})^2` depends only on `r(T) mod 256`.
- **Count.** A member has `85 + Σ wt` roots (`wt = 1, 2, 0` for the three kinds of state), so
  size 129 means total weight 44. The number of weight-44 assignments is the base-`2^150` digit
  `(1 + 8B + B^2)^42 / B^44 mod B`, using `QuotientSignatureCensus.digit_count` and
  `Finset.sum_pow'`. Kernel `decide` evaluates it as `108,543,368,458,300,706,871,526,091,180,023,324,714,620`.
  Doubling for the root gives `card_members`.
- **Pigeonhole and lift.** `card_members > 512 (2^128 - 1)`, so some residue of `r(T) mod 512`
  holds more than `B` members. These have one constant term and one anchor value. In
  `TwoAnchorListWitness.locator_list_lower`, the anchor fibre (all `h` sites) gets the palette
  `{v}` and the reserved fibre gets the empty palette plus the `h - 1` common vanishing sites.
  The result is `129h + (h - 1) + h` agreements, i.e. `125h + 1` errors with `h = 2^22`.
  `SmoothSignedListProfile.list_le_of_scale` transfers this to every smooth domain.

This family is a sub-family of one signed mode in the sense of the structured-profile report
(leaf vector constant 7, one class of `r mod 512`). Its certified size per class is at least
`2^128.3`, against `2^139.57` for the best full mode (a Python count, not kernel-checked). Only
`> B` is needed. The construction as written in that report is correct. The signed version
needs a primitive 512-th root of unity, which every field containing an order-`2^30` domain has.
The earlier module avoids this by squaring.

## Pitfall (recorded for reuse)

A `Finset` over `Fin 42 → Fin 10` (`10^42` elements) must not be unfolded during
elaboration. Any default-transparency `whnf` of a membership hypothesis in a concrete filter of
`Finset.univ` over that type evaluates `univ` to head normal form and exceeds `maxRecDepth`.
The elaborator and the `constructorNameAsVariable` linter both do this. The fix was:
irreducible `totalWt`, `stateCount`, `weightSet` and `members`; membership and cardinality
lemmas stated generically in `K` and `d`; and the numeric count read off a closed form by kernel
`decide`.

## Not done here

- The MCA analogue. Applying `SameDomainListMca.from_list` to one class of size
  `L ≥ ⌈card_members/512⌉ ≈ 1.246 · 2^128` gives `(L + 1 - B)(q + 1) > B L (k - 1)` for every
  `q < 2^256` with `k = 2^29`. That would move the sponsor-regime rate-1/2 MCA failure from
  528,482,305 to 524,288,001, but it needs a class-size version of `quotient_family` and is not
  formalised.
- No lower radius: one anchor at level 256 stops at 524,288,001. Finer allocations are outside
  this note.
- The module is not yet listed in the `ArkLib/Research/ProximityGap/All.lean` umbrella.
