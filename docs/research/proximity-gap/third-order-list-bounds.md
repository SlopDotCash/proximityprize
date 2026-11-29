# Order-three list bounds at length 2^30

The [sponsor-regime scoping](surveys/2026-11-29-sponsor-regime-scoping.md) (section 2) named one
missing theorem for order-three hidden-derivative list bounds: the order-three analogue of
`SecondOrderOriginBlocks.origin_rank` and `source_card_lower`. Both are now kernel-checked, and
the full list pipeline is instantiated at `n = 2^30`. Every statement below is proved in Lean with
the axioms `propext`, `Classical.choice` and `Quot.sound` only.

## Setting

Fix `D > 0`, a derivative budget `W` and a real cutoff `L`. The order-three partition support
consists of the exponents of `X^x Y₀^a Y₁^{b₁} Y₂^{b₂} Y₃^{b₃}` with

```
b₁ + 2b₂ + 3b₃ ≤ W,      x + D t < L,      t = a + b₁ + b₂ + b₃ .
```

`C₃(t, l)` counts the triples `(c₁, c₂, c₃)` with `c₁ + c₂ + c₃ ≤ t` and `c₁ + 2c₂ + 3c₃ < l`.

## The origin rank

At the translated origin a target monomial is `T^τ E^ε Y₁'^{c₁} Y₂'^{c₂} Y₃'^{c₃}`, of contact
order `τ + 3ε`. `HigherJetBigrading.nonzero_labels` gives, for every nonzero matrix entry,

```
ε + c₁ + c₂ + c₃ = t,        (τ + 3ε) + (b₁ + 2b₂ + 3b₃) = x + t + (c₂ + 2c₃ + 3ε).
```

Index the blocks by `t` and `z = x + W - (b₁ + 2b₂ + 3b₃)`. Contact order below `m` forces
`z < W + m`. In block `(t, z)` a row is determined by `(c₂, c₃, ε)`, whose `(1,2,3)`-weight lies in
`[W-(z+t), W+m-(z+t))`. A column is determined by `(b₁, b₂, b₃)`, whose weight lies in
`[W-z, W]`. Covering each block by its smaller side gives

```
rank ≤ Σ_{t ≤ v} Σ_{z < W+m} min( C₃(t, W+m-(z+t)) - C₃(t, W-(z+t)),  C₃(t, W+1) - C₃(t, W-z) ),
```

where `v` bounds the jet degree of every eligible exponent. An explicit injection shows that the
support has at least `Σ_{t ≤ v} C₃(t, W+1)(L - Dt)` exponents. These are the block formulas of the
scoping note, which `scripts/probes/sponsor_regime/bigrading_check.py` had checked by brute force.

## Kernel-checked statements

[`ThirdOrderOriginBlocks`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderOriginBlocks.lean):

- `card_slice3`: the triples of sum at most `t` and weight in `[lo, hi)` number
  `countBelow3 t hi - countBelow3 t lo`, where `countBelow3 t l = Σ_{c ≤ t} countBelow (t-c) (l-3c)`.
- `origin_rank`: over every field, if every eligible exponent has jet degree at most `v`, then
  the order-three origin matrix `pointMatrix (d := 3) m hD 0 0` has rank at most
  `blockBudget m W v`, the displayed double sum.
- `source_card_lower`: `sourceBudget D L W v ≤ #partitionSupportExponents D 3 W L`.
- `jet_cap` (every order): `L ≤ D(v+1)` bounds the jet degree of eligible exponents by `v`.
- `countBelow3_succ`: `C₃(t+1, l) = countBelow (t+1) l + C₃(t, l-3)`.

[`ThirdOrderAllWidthLists`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderAllWidthLists.lean)
follows the pipeline of `SecondOrderAllWidthLists`. It uses `certificate_of_origin_rank` at curve
degree zero and then the actual separant-stage bound
`exists_closePolynomial_list_of_curve_certificate_actualStages`, summed by
`directJetStageCharge_sum_le_commonOrderSum`. `Lambda_interleaved_le_ratFunc` then covers every
interleaving width. The coarse bound used at order two is too weak here: it gives at most
339,834,417 errors at rate 1/2.

- `countBelow3_eq_fast`: for `t ≤ 255` and `l < 170`, `countBelow3 t l` equals the closed form
  `fastBelow3 t l`. The closed form is the Gaussian-binomial inclusion–exclusion over
  `⌊(2l³ + 15l² + 30l + 25)/72⌋`, the number of triples of weight below `l`. The proof replays
  the recurrence `countBelow3_succ` in the kernel on the whole range. No general identity for the
  closed form is assumed.
- `Profile.Sound c B` collects the arithmetic side conditions of a profile: the rank and source
  sums, the surplus `2^30 r < N`, the jet cap, and `directJetCommonOrderSum (2^30) A k k v 3 ≤ B`.
- `Profile.Sound.scalar`: if `c.Sound B`, then over every field of characteristic `0` or at least
  `2^30`, on every injective domain `Fin (2^30) ↪ F`, `Code.Lambda (RS[dom, k]) (1 - A/2^30) ≤ B`.
- `Profile.Sound.all_width`: the same bound over every prime field `ZMod p`, at every
  interleaving width.
- `sound i`, `bls_sound i`: the eight profiles below are sound for `2^127` and for
  `⌊P_BLS/2^128⌋` respectively.
- `production_budget i`: for every prime `p ≥ 2^255`, every injective domain of size `2^30` and
  every width, the list at radius `1 - A/2^30` is at most `⌊p/2^128⌋`.
- `bls_production i`: the same for every prime `p ≥ P_BLS`, the BLS12-381 scalar prime
  (`BlsScalarSubgroup.P`, about `2^254.857`), with the BLS profiles.
- `errors i`, `bls_errors i`: the error counts `2^30 - A` below, and `k = 2^30/2, …, 2^30/16`.

The domains are arbitrary injections. Smoothness is not used.

## Profiles

`n = 2^30`, coarse degree `D = k - 1`, cutoff `L = mA`, jet cap `v = ⌊(mA - 1)/D⌋`.
`r` is the per-site rank bound and `N` the source lower bound; the certificate needs
`2^30 r < N`. The list bound is `Π_{t<3} (n-k+t+1)/(A-k+t+1) · Σ_{j ≤ v} j (1 + 2k(j-1))³`.

Budget `2^127 ≈ 1.7014e38` (every prime `p ≥ 2^255`):

| Rate | Errors safe | m | W | v | r | N | List bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 343,791,976 | 93 | 52 | 126 | 12,677,501 | 13,612,363,055,480,517 | 1.6735e38 |
| 1/4 | 589,897,482 | 89 | 70 | 160 | 23,026,273 | 24,724,272,426,832,497 | 1.6823e38 |
| 1/8 | 752,565,291 | 85 | 81 | 203 | 29,278,661 | 31,437,723,069,603,956 | 1.6820e38 |
| 1/16 | 859,049,193 | 80 | 89 | 255 | 32,055,936 | 34,419,799,556,982,570 | 1.6463e38 |

Budget `⌊P_BLS/2^128⌋ = 154,095,187,621,958,656,428,822,154,526,901,524,485 ≈ 1.5410e38` (every
prime `p ≥ P_BLS`):

| Rate | Errors safe | m | W | v | r | N | List bound |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 343,717,677 | 91 | 51 | 123 | 11,486,325 | 12,333,347,557,410,909 | 1.4815e38 |
| 1/4 | 589,792,334 | 87 | 68 | 156 | 20,328,730 | 21,827,807,712,969,495 | 1.4798e38 |
| 1/8 | 752,465,495 | 83 | 79 | 198 | 26,016,628 | 27,935,141,694,238,954 | 1.4822e38 |
| 1/16 | 858,958,760 | 78 | 86 | 249 | 27,723,852 | 29,768,259,634,360,800 | 1.4587e38 |

Each agreement threshold is the least one for which its `(m, W)` profile has a certificate within
its budget; the probe checks that `A - 1` fails. The order-two floors that these replace were
338,952,192 / 581,959,680 / 743,964,672 / 850,657,280 errors
(`SecondOrderAllWidthLists.production_budget`, `p ≥ 2^222`). In the sponsor range
`P_BLS ≤ p < 2^256` the kernel-checked list safety therefore rises by 4,765,485 / 7,832,654 /
8,500,823 / 8,301,480 errors.

[Integer replay of every literal and the profile search](../../../scripts/probes/probe_third_order_lists.py)
(`--search rate mlo mhi Wlo Whi bls|127` reruns the search).

## Kernel cost

The whole instantiation file compiles in about one minute. The recurrence check covers 43,520
cases in four chunks. Each block replay sums between 9,982 and 14,365 blocks, restricted to
`z < W + m - t` because the other blocks have empty rows. A negative control (a block literal
changed by one) is rejected by the kernel.

## What is not proved here

- The floors are not yet wired into a `RankReview.listAnswer` bracket (the assembly of section 4
  of the scoping note). `bls_production` has the shape of `SecondOrderAllWidthLists.production_budget`
  and can replace it as the list-safety input of such a bracket for `P_BLS ≤ p`.
- These are not optimal order-three radii. The search covers one `(m, W)` window per rate, and
  the continuum reach of the formalised family at rate 1/2 is about 0.32386 (scoping note).
- Order three does not help MCA at this length: each order-three stage costs a factor `(2k)^4`
  (scoping note, section 2).
