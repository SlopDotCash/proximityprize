# Order four, tiered separant charges, capped supports, and the sponsor list floors

Setting: `n = 2^30`, smooth or arbitrary injective domains, prize rates 1/2, 1/4, 1/8, 1/16,
budget `B = ⌊p/2^128⌋`. The [order-three bounds](third-order-list-bounds.md) and the
[second sponsor bracket](sponsor-regime-bracket-v2.md) are the starting point. The
[scoping survey](surveys/2026-11-29-sponsor-regime-scoping.md) (section 2) gives the continuum
reach of the partition-support family at rate 1/2 as 0.31010, 0.31818, 0.32386, 0.32817 for orders
1 to 4.

Labels:

- **KERNEL-CHECKED**: `lean-check.sh` reported OK on the final file, with 0 warnings and the
  axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **COMPUTED**: exact integer or `Fraction` arithmetic by a saved script in
  [`scripts/probes/fourth_order_lists/`](../../../scripts/probes/fourth_order_lists/). Every
  script prints its command line as the first line of its `.out` file, and
  [`reproduce.sh`](../../../scripts/probes/fourth_order_lists/reproduce.sh) regenerates them all.
  A COMPUTED optimum is the best point of the stated window, not a proof of optimality.
- **WRITTEN PROOF**: an argument given here and not formalised.
- **CONJECTURED**: no argument, only evidence.

This note was revised after a referee report. Section 7 lists what changed.

## Answers

1. **Order-four stages of large jet weight do not fit any sponsor budget.** A single order-four
   separant stage of jet weight at least `j₀ = 4 / 7 / 10 / 17` costs more than `2^128`, at
   every agreement (KERNEL-CHECKED). This does not rule out order four. Order-four profiles of
   smaller jet degree, for instance on a support truncated by total jet degree, do fit: at rate
   1/16 and `B_BLS` one certifies 694,901,464 errors. Every order-four profile searched stays
   below order three at every rate (COMPUTED). The search covers the full partition support for
   every coarse degree `D ≥ k-1`, and truncated supports for `D = k-1`.
2. **Tiered stage charge.** Only `⌊W/3⌋` separant stages can have order three. Charging only
   those at order three raises every order-three floor by 452,509 to 555,148 errors
   (KERNEL-CHECKED).
3. **Capped and truncated supports raise the order-three floors further.** Keep only the
   exponents with `b₃ ≤ c` and total jet degree at most `v`. Then at most `c` stages have order
   three, and one origin rank still bounds every site. For every prime `p ≥ P_BLS` the list
   floors are 344,324,636 / 590,526,857 / 753,349,117 / 859,955,369 errors. For `p ≥ 2^255` they
   are 344,383,241 / 590,607,528 / 753,414,014 / 860,010,727. This is 131,507 to 452,044 errors
   above the tiered floors (KERNEL-CHECKED).
4. **Below `P_BLS`.**
   - For every `p ≥ 2^224`, order two at multiplicity 220 to 300 gives 340,677,306 /
     583,726,647 / 745,667,914 / 852,782,123 errors (KERNEL-CHECKED).
   - For `p ≥ 2^246` (budget `2^118`), capped order three beats order two at rate 1/16:
     853,449,477 errors, 667,354 more (KERNEL-CHECKED).
   - At the other three rates order two stays ahead at `2^118` (COMPUTED). At `2^120`
     (`p ≥ 2^248`) capped order three wins at rates 1/4, 1/8 and 1/16 (COMPUTED, not
     formalised).

## 1. Order four

A regular stage of order `r` and jet weight `j` costs `P_r(A) · j · (1 + 2k(j-1))^r`
(`directJetStageCharge`). The factor `P_r(A)` is the product of `(n-k+t+1)/(A-k+t+1)` over
`t < r`. It is at least one for `A ≤ n`, so an order-four stage costs at least `j(1+2k(j-1))^4`
whatever the agreement. If `W ≥ 4`, the variable `Y_4` may occur. Then both profile-level list
bounds contain the stage at the top jet weight `ν`: the common-order sum, and the tiered sum
below with at least one top-order stage.

| | 1/2 | 1/4 | 1/8 | 1/16 |
|---|---:|---:|---:|---:|
| least `j` with charge `> 2^128` for every `A` (`j₀`) | 4 | 7 | 10 | 17 |
| same for `B_BLS` | 4 | 6 | 9 | 15 |
| same for `2^118` (`p ≥ 2^246`) | 2 | 3 | 4 | 5 |
| best order four, full partition support, jet degree `< j₀`, no budget | none at `≥ 0.2 n` | 415,758,618 | 644,610,314 | 803,831,450 |
| best order four, truncated support, jet degree `< j₀`, no budget | none at `≥ 0.2 n` (198,229,260 in the window) | 467,597,246 | 669,719,072 | 813,207,488 |
| best order four, truncated support, budget `B_BLS` | 150,323,855 | 320,057,659 | 511,367,120 | 694,901,464 |
| best order four, truncated support, budget `2^118` | 89,478,485 | 134,217,728 | 290,805,078 | 485,248,709 |
| Johnson count: least `e` with `(n-e)^2 ≤ n(k-1)` | 314,491,700 | 536,870,914 | 694,116,763 | 805,306,371 |
| capped order-three floor, `p ≥ P_BLS` | 344,324,636 | 590,526,857 | 753,349,117 | 859,955,369 |

The Johnson row uses the convention of `SponsorRegimeBracketV3.safe_beyond_johnson_v3`. The
first version of this note used `⌊n - √(n(k-1))⌋`, which is one smaller at every rate.

- **KERNEL-CHECKED**
  ([`FourthOrderListObstruction`](../../../ArkLib/Research/ProximityGap/Frontier/FourthOrderListObstruction.lean)):
  - `charge_gt`: an order-four stage of weight `j ≥ j₀ i` costs more than `2^128` for every
    `A ≤ 2^30`.
  - `below`: the weight `j₀ i - 1` costs at most `2^128` at `A = 2^30`. So `j₀` is least among
    thresholds that hold for every agreement. At a given `A < 2^30` a smaller weight can already
    be too expensive.
  - `common_gt`, `tiered_gt`, `order_four_exceeds`: with jet cap `ν ≥ j₀ i`, the order-four
    common-order sum and every order-four tiered sum with `e ≥ 1` exceed `⌊p/2^128⌋`, for every
    `p < 2^256`. Jet caps below `j₀ i` are not covered.
  - `jet_cap_forced`: on the full partition support the jet cap cannot be smaller than
    `⌈L/D⌉ - 1`, since `Y₀^t` is eligible whenever `Dt < L`. A truncated support has no such
    constraint.
- **COMPUTED**:
  - `order4_obstruction.py` covers the full partition support. It is exhaustive over `m ≥ 1`,
    `W ∈ [4, 4ν]` and every coarse degree `D ≥ k - 1`, and uses only necessary conditions.
    Multiplicities above `5ν/0.2` are excluded by the rank lower bound
    `r ≥ Σ_t C₄(t,W+1)(m-5t)₊`: blocks with `W ≤ z < W+m-5t` contain all their columns. This
    covers every certificate with at least `0.2 n` errors.
  - `order4_truncated.py` covers supports truncated by total jet degree, with `D = k-1`. It
    scans `W ∈ [4, 4ν]`, `m ≤ 5ν/0.2 + 2` and every cap `b₄ ≤ c`. The caps change nothing:
    with or without them every optimum has `W ≤ 5`, where `b₄ ≤ 1` anyway.
  - At rate 1/16 the truncated optimum without a budget (`v = 16`, `W = 5`, `m = 5`) passes the
    Johnson count. Every order-four value in the table is below the capped order-three floor,
    and also below the order-two floor for `p ≥ 2^224` at the same rate.
- What this does **not** say: it does not bound the true list size, and it does not rule out
  order four in other proof techniques. The formalised list charge pays a Bézout factor
  `(1 + 2k(j-1))^4 ≈ (2kj)^4 ≥ 2^108 j^4` per order-four stage. That factor limits order-four
  certificates to jet degree below `j₀`, and then they lose to order three.
- **What would change this:** an order-`r` stage bound with a smaller degree than
  `j (1+2K(j-1))^r` for the regular jet family. That is new mathematics; nothing of this kind is in
  the tree or in the cited literature.

## 2. The tiered stage charge

Along a separant chain the jet weights strictly decrease (`SeparantChain.pairwise_stages`). The
top jet `Y_d` is selected at most `jetDegree Q d` times. This is the upstream
`SeparantChain.length_filter_le_jetDegree`; the proof here re-derives it inside its induction from
`jetDegree_separant_le_sub_one`. On the partition support
`b₁ + 2b₂ + … + d b_d ≤ W`, so `jetDegree Q d ≤ ⌊W/d⌋`. Hence

```
Σ_stages charge ≤ tieredSum n A k K ν e d
               = Σ_{i<e} P_d(A) (ν-i)(1+2K(ν-i-1))^d + directJetCommonOrderSum n A k K ν (d-1),
```

for every `e ≥ jetDegree Q d`, in particular `e = ⌊W/d⌋`. Compared with
`directJetCommonOrderSum n A k K ν d`, only the top `e` weights are charged at order `d`.

**KERNEL-CHECKED**
([`TieredSeparantLists`](../../../ArkLib/Research/ProximityGap/Frontier/TieredSeparantLists.lean)):

- `chain_sum_le_tiered`: for every field, every `d`, and every separant chain of `Q` with
  `jetTotalDegree Q ≤ ν` and `jetDegree Q (Fin.last d) ≤ e`, the actual-stage charges sum to at
  most `tieredSum n A k K ν e d`. The proof is an induction on the chain.
- `jetDegree_last_le`: on the partition support, `jetDegree Q d ≤ W / d`.
- `supported_certificate_of_origin_rank`: `PartitionOriginCertificate.certificate_of_origin_rank`
  with the additional conclusion that the certificate equation is supported on the partition
  support. The upstream `Certificate` structure forgets this. The proof re-runs the upstream
  construction (`exists_supported_certificate`).
- `close_list_le_tiered`: a supported constant-curve certificate bounds the whole close list by
  `tieredSum n A k (max k (d+1)) ν (W/d) d`.

## 3. Capped and truncated supports

The capped support keeps the partition-support exponents `X^x Y₀^a Y₁^{b₁} … Y_d^{b_d}` with
`b_d ≤ c` and total jet degree `a + b₁ + … + b_d ≤ v`. Three facts make it a valid certificate
support:

- The value translations `X ↦ x + X`, `Y₀ ↦ y + Y₀` lower only the exponents of `X` and `Y₀`.
  So they keep `b_d` and do not raise the jet degree, and one origin rank bounds every site.
- The certificate built from that rank lies in the capped support. So its equation has jet
  degree at most `v` and degree at most `c` in `Y_d`.
- `chain_sum_le_tiered` with `e = c` then bounds the list by `tieredSum n A k K v c d`.

At order three the origin rank is at most
`capBlockBudget m W v c = Σ_{t ≤ v} Σ_z min(rows(t,z), capped columns(t,z))`. This is the block
cover of `ThirdOrderOriginBlocks`, with the column side restricted by `b₃ ≤ c`. The support has
`capSourceBudget = Σ_{t ≤ v} C₃ᶜ(t, W+1)(mA - Dt)` exponents, where `C₃ᶜ` counts the triples with
`b₃ ≤ c`. The truncation removes the cut condition `mA ≤ D(v+1)`, so `v` can sit below the
natural jet cap `⌊(mA-1)/D⌋`. A lower `v` lowers the charge, since every stage is charged at a
jet weight at most `v`. At seven of the nine profiles below, the dropped slices have
`t ≥ W + m`, so they add columns but no rank, and the truncation is paid for by the charge alone.
At the two rate-1/2 profiles the dropped slices lie below `W + m` and add rank as well
(COMPUTED).

**KERNEL-CHECKED**
([`CappedPartitionSupport`](../../../ArkLib/Research/ProximityGap/Frontier/CappedPartitionSupport.lean),
any order `d`):

- `translate_mem`: the value translations preserve the capped support.
- `rank_le_origin`: every local matrix of the capped support has rank at most the origin rank.
- `supported_certificate_of_origin_rank`: a capped origin rank `r` with `n·r` below the size of
  the capped support gives a certificate of jet degree at most `v`. The certificate equation lies
  in the capped support.
- `close_list_le_tiered_of_top_le`: a constant-curve certificate whose equation has degree at
  most `e` in `Y_d` bounds the close list by `tieredSum n A k (max k (d+1)) ν e d`.

**KERNEL-CHECKED**
([`ThirdOrderCappedLists`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderCappedLists.lean)):

- `card_capSlice3`, `countBelow3_split`: the capped triple count, and the identity
  `C₃(t,l) = C₃ᶜ(t,l) + C₃(t-c-1, l-3(c+1))` for `c < t`.
- `capped_origin_rank`, `capped_source_card_lower`: the rank and support bounds above.
- `countBelow3_eq_fastX`: the closed form `fastBelow3` on `t ≤ 320`, `l < 216`. This extends
  `ThirdOrderTieredLists.countBelow3_eq_fast'` by a kernel replay of about 9,100 new cases.
- `CapSound.scalar`, `CapSound.all_width`: every field of characteristic `0` or at least `2^30`,
  and every prime field at every width.
- `bls_production` (`P_BLS ≤ p`), `production_budget` (`2^255 ≤ p`) and `production246`
  (`2^246 ≤ p`, rate 1/16). Each holds for every prime in its class, every injective domain
  `Fin (2^30) ↪ ZMod p` and every interleaving width.
- `bls_errors`, `errors`, `errors246`, `gain`, `strict`, `strict246`. The last two check that
  every profile truncates strictly below its natural jet cap and caps strictly below `⌊W/3⌋`.

| Budget | Rate | Errors safe | Gain | m | W | v (natural cap) | c (`⌊W/3⌋`) | r | N | tiered / B |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B_BLS` | 1/2 | 344,324,636 | +131,507 | 107 | 60 | 144 (145) | 17 (20) | 24,945,937 | 26,785,495,911,439,902 | 0.998 |
| `B_BLS` | 1/4 | 590,526,857 | +179,375 | 103 | 81 | 183 (185) | 21 (27) | 46,135,300 | 49,537,401,184,534,142 | 0.986 |
| `B_BLS` | 1/8 | 753,349,117 | +347,271 | 101 | 97 | 239 (241) | 23 (32) | 67,152,728 | 72,104,692,681,664,795 | 0.995 |
| `B_BLS` | 1/16 | 859,955,369 | +452,044 | 98 | 110 | 310 (312) | 25 (36) | 84,773,222 | 91,024,554,317,216,689 | 0.993 |
| `2^127` | 1/2 | 344,383,241 | +138,756 | 110 | 62 | 147 (149) | 17 (20) | 28,786,993 | 30,909,798,372,775,620 | 0.988 |
| `2^127` | 1/4 | 590,607,528 | +174,030 | 104 | 82 | 186 (187) | 22 (27) | 48,826,942 | 52,427,529,830,540,829 | 0.992 |
| `2^127` | 1/8 | 753,414,014 | +334,753 | 102 | 98 | 242 (243) | 24 (32) | 70,896,605 | 76,124,650,155,778,224 | 0.983 |
| `2^127` | 1/16 | 860,010,727 | +443,246 | 100 | 112 | 315 (318) | 26 (37) | 93,426,198 | 100,315,616,779,477,470 | 0.995 |
| `2^118` | 1/16 | 853,449,477 | +667,354 | 30 | 32 | 94 (98) | 7 (10) | 265,504 | 285,082,750,945,737 | 0.962 |

The gains are over `ThirdOrderTieredLists`; for the last row, over `SecondOrderSponsorLists` at
rate 1/16. The coarse degree is `D = k-1` and the cutoff is `L = mA` throughout.

**COMPUTED**:

- `order3_capped_trunc_search.py` reproduces every row as the optimum of a wide window. The
  windows are `m` in a range of 71 to 76 values, `W` in 66 to 96, `c ∈ [0, ⌊W/3⌋]` and every
  `v` up to 230 / 300 / 380 / 470 (`capped_trunc_r*_{bls,255}.out`). For the `2^118` row they
  are `m ∈ [4, 120]`, `W ∈ [2, 140]` (`capped_trunc_r16_246_wide.out`). Every optimum is
  interior.
- `verify_capped_profiles.py` checks every Lean literal twice: through `fastBelow3` (the kernel
  route) and through the defining sums. It also checks the surplus, the charge, `c ≤ W/3`,
  `Dv < mA`, and that `A - 1` fails with the same `(m, W, v, c)`. At `A - 1` the charge still fits
  and the surplus fails.

## 4. Earlier floors

### Tiered order three: `p ≥ P_BLS` and `p ≥ 2^255`

These floors are superseded by section 3; they remain kernel-checked.

Profiles: `D = k - 1`, `L = mA`, `v = ⌊(mA-1)/D⌋`, `r = blockBudget m W v`, `N = sourceBudget`,
surplus `2^30 r < N`. The condition `tieredSum (2^30) A k k v (W/3) 3 ≤ B` replaces the
common-order condition.

| Budget | Rate | Errors safe | Gain | m | W | v | r | N | Tiered charge / B | Common-order charge / B |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B_BLS` | 1/2 | 344,193,129 | +475,452 | 104 | 59 | 141 | 22,447,966 | 24,103,319,997,731,935 | 0.990 | 1.920 |
| `B_BLS` | 1/4 | 590,347,482 | +555,148 | 99 | 77 | 178 | 37,522,012 | 40,288,953,795,312,222 | 0.996 | 1.874 |
| `B_BLS` | 1/8 | 753,001,846 | +536,351 | 95 | 91 | 227 | 50,848,482 | 54,598,142,025,235,588 | 0.977 | 1.923 |
| `B_BLS` | 1/16 | 859,503,325 | +544,565 | 92 | 102 | 293 | 62,637,067 | 67,256,038,999,468,134 | 0.995 | 2.161 |
| `2^127` | 1/2 | 344,244,485 | +452,509 | 106 | 59 | 144 | 23,511,945 | 25,245,758,786,088,400 | 0.982 | 1.934 |
| `2^127` | 1/4 | 590,433,498 | +536,016 | 101 | 80 | 181 | 43,184,061 | 46,368,532,537,729,605 | 0.998 | 1.847 |
| `2^127` | 1/8 | 753,079,261 | +513,970 | 97 | 93 | 231 | 56,390,345 | 60,548,672,004,780,100 | 0.978 | 1.903 |
| `2^127` | 1/16 | 859,567,481 | +518,288 | 94 | 104 | 299 | 69,178,786 | 74,280,155,959,912,437 | 0.984 | 2.169 |

The gains are over `ThirdOrderAllWidthLists.bls_errors` and `errors`.

**KERNEL-CHECKED**
([`ThirdOrderTieredLists`](../../../ArkLib/Research/ProximityGap/Frontier/ThirdOrderTieredLists.lean)):

- `countBelow3_eq_fast'` extends the closed form to `t ≤ 300`, `l < 200`. This is a kernel replay
  of `countBelow3_succ` on 60,000 cases in five chunks.
- `TieredSound.scalar` and `TieredSound.all_width` (every field of characteristic `0` or at least
  `2^30`; every prime field at every width).
- `bls_production` (`P_BLS ≤ p`) and `production_budget` (`2^255 ≤ p`).
- `bls_errors`, `errors`, `gain`.
- `common_exceeds`: at every BLS profile the old common-order charge exceeds `B_BLS`, by a factor
  between 1.874 and 2.161. So the tiered charge is what certifies these profiles.

**COMPUTED**: `verify_tiered_profiles.py` (pure integer) checks every literal, that
`fastBlock = blockBudget`, and minimality: for each `(m, W)`, the agreement `A - 1` has no
certificate. `order3_tiered_search.py` reproduces every row as the optimum of
`m ∈ [70, 140]`, `W ∈ [20, 140]` (`tiered_r*_{bls,255}.out`). Every optimum is interior.

### Order two at large multiplicity: `p ≥ 2^224`, hence `p ≥ 2^246`

| Rate | Errors safe | Gain over `SecondOrderAllWidthLists` | m | W | v | Charge | Kernel blocks |
|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | 340,677,306 | +1,725,114 | 300 | 131 | 409 | 6.03e28 | 92,865 |
| 1/4 | 583,726,647 | +1,766,967 | 256 | 161 | 467 | 4.52e28 | 87,153 |
| 1/8 | 745,667,914 | +1,703,242 | 240 | 183 | 586 | 4.98e28 | 89,676 |
| 1/16 | 852,782,123 | +2,124,843 | 220 | 197 | 724 | 5.29e28 | 87,153 |

Every charge is below `2^96 ≈ 7.92e28` (COMPUTED).
[`SecondOrderSponsorLists`](../../../ArkLib/Research/ProximityGap/Frontier/SecondOrderSponsorLists.lean)
proves `production_budget` for every prime `p ≥ 2^224` (KERNEL-CHECKED). The multiplicity is
limited only by kernel time, at about 1 ms per block. The order-two continuum reach is 0.31818 at
rate 1/2 (scoping note).

COMPUTED (`order2_search.py`, `order2_r2.out`, `order2_fine.out`), errors at rate 1/2 as `m`
grows: 338,961,808 (`m = 107`), 340,198,048 (200), 340,511,819 (256), 340,677,306 (300),
340,738,154 (320).

## 5. Variants (COMPUTED)

- **Coarse degree `D > k - 1`** (`order3_dfree_probe.py`, `dfree_r2.out`). At `D = 1.1(k-1)` the
  best natural tiered rate-1/2 BLS radius drops from 0.32056 to 0.28198. A larger coarse degree
  only shrinks the support. Truncating the jet degree does better than raising `D`: it keeps the
  same jet cap with more columns.
- **Capping `b₃ ≤ c` helps** when `c` is 3 to 11 below `⌊W/3⌋` (section 3). Small caps lose. With
  truncation allowed (`capped_trunc_r2_bls_allc.out`, `m ∈ [10, 150]`), the rate-1/2 BLS
  optimum for each cap is:

  | c | 1 | 2 | 4 | 8 | 16 | 17 | 18 | `⌊W/3⌋` (no cap) |
  |---|---:|---:|---:|---:|---:|---:|---:|---:|
  | errors | 329,088,366 | 333,548,014 | 338,137,172 | 341,876,000 | 344,307,690 | 344,324,636 | 344,281,816 | 344,243,382 |
  | m | 25 | 31 | 42 | 69 | 108 | 107 | 106 | 105 |

  Without truncation (`order3_capped_search.py`, `capped_r2_wide.out`, `m ∈ [10, 150]`,
  `W ∈ [3, 90]`) the caps `c = 1, 2, 4, 8` give 329,088,366 / 333,548,014 / 338,137,172 /
  341,871,860 errors, at the interior multiplicities `m = 25, 31, 42, 70`. The first version of
  this note quoted 0.29687, 0.30384, 0.31058 and 0.31763 n (318,757,155 to 341,047,406 errors) for
  these caps. Those values sat at the window edge `m = 90`.
- **Truncating the jet degree helps.** The first version of this note said that taking
  `Dν < mA ≤ D(ν+1)` loses nothing. That holds only for the full partition support. A
  truncation one to four below the natural jet cap lowers the charge, so `m` can grow. When the
  dropped slices lie below `t = W + m` it can also improve the surplus.
  Truncation without a cap gives 344,243,382 at rate 1/2 with `B_BLS`, and every capped optimum
  of section 3 truncates (`strict`, `strict246`).
- **A better order-three rank bound** (`tight_rows_probe.py`, `exact_block_rank.py`). The row
  encoding forgets `τ ≥ 0`. Restoring it (`c₂ + 2c₃ ≥ W - z - t`) gives the same block budget,
  because the dropped rows lie in blocks where the columns are the minimum.
  `exact_block_rank.py` computes the rank of the origin matrix modulo the prime `2^61 - 1`,
  block by block. That rank is a lower bound on the rank over ℚ, and `blockBudget` is an upper
  bound. At `(m, W, v) = (4,3,4), (6,4,6), (8,5,8)` the two agree, so the rank over ℚ equals the
  block-min bound. At `(10,6,10)` they are 775 and 776, so the rank over ℚ is 775 or 776. The
  rank side has essentially no slack.
- **Order three below `P_BLS`** (`crossover_r2.py`, `crossover_r2.out`). Rate 1/2, against
  order two at `m = 300` (340,677,306):

  | Budget (primes) | natural tiered order three | capped / truncated order three |
  |---|---:|---:|
  | `2^118` (`p ≥ 2^246`) | 336,887,046 | 337,181,100 |
  | `2^120` (`p ≥ 2^248`) | 339,058,207 | 339,385,495 |
  | `2^122` (`p ≥ 2^250`) | 341,094,639 | 341,293,793 |
  | `2^124` (`p ≥ 2^252`) | 342,590,226 | 342,767,188 |

  So at rate 1/2 the crossover lies between `2^120` and `2^122` for both families. At the other
  rates capped order three wins earlier:
  - at `2^118`: 581,665,577 / 745,477,261 / 853,449,477 against 583,726,647 / 745,667,914 /
    852,782,123 (rates 1/4, 1/8, 1/16);
  - at `2^120`: 584,538,293 / 748,020,765 / 855,626,372, all above order two.

  Only the `2^118`, rate-1/16 profile is formalised (`production246`). Order-three floors for
  `p ≥ 2^248` or `p ≥ 2^250` would beat order two at more rates; they are not formalised here.
- **Order three at `2^96`** (`capped_trunc_r*_224.out`): at most 321,238,167 / 551,533,353 /
  714,438,466 / 826,545,736 errors, far below order two. Order two remains the floor for
  `p ≥ 2^224`.

## 6. Kernel-checked brackets

[`SponsorRegimeBracketV3`](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV3.lean)
reuses the ceilings, MCA floors and failure theorems of `SponsorRegimeBracketV2` and replaces the
list floors (KERNEL-CHECKED):

| Range | Rate 1/2 | Rate 1/4 | Rate 1/8 | Rate 1/16 |
|---|---|---|---|---|
| `P_BLS ≤ p` (`bls_bracket_v3`) | [344,324,637; 524,288,001] | [590,526,858; 796,917,761] | [753,349,118; 931,135,489] | [859,955,370; 1,002,438,657] |
| `2^255 ≤ p` (`prime255_bracket_v3`) | [344,383,242; 524,288,001] | [590,607,529; 796,917,761] | [753,414,015; 931,135,489] | [860,010,728; 1,002,438,657] |
| `2^246 ≤ p` (`prime246_bracket_v3`) | [340,677,307; 524,288,001] | [583,726,648; 796,917,761] | [745,667,915; 931,135,489] | [853,449,478; 1,002,438,657] |
| `2^224 ≤ p`, lists (`prime224_list_bracket_v3`) | [340,677,307; 524,288,001] | [583,726,648; 796,917,761] | [745,667,915; 931,135,489] | [852,782,124; 1,002,438,657] |

The MCA brackets are unchanged from the second version. `improvement_v3`, `gain_v3` and
`safe_beyond_johnson_v3` record the comparisons with V2, the gains (606,959 to 996,609 errors
for `P_BLS ≤ p`) and that every certified count is beyond the Johnson count.

## Kernel cost and checks

| Module | `lean-check.sh` | Main cost |
|---|---|---|
| `TieredSeparantLists` | OK, 6 s | none (pure proofs) |
| `FourthOrderListObstruction` | OK, 4 s | `decide` on four 130-bit comparisons |
| `ThirdOrderTieredLists` | OK, 117 s | recurrence replay (60,000 cases) and 8 block sums of 13,135–19,701 blocks |
| `CappedPartitionSupport` | OK, 6 s | none (pure proofs) |
| `ThirdOrderCappedLists` | OK, 131 s | recurrence replay (about 9,100 new cases) and 9 capped block sums |
| `SecondOrderSponsorLists` | OK, 356 s (unchanged file, checked by the referee) | 4 block sums of 87,153–92,865 blocks |
| `SponsorRegimeBracketV3` | OK, 15 s | none |

All report 0 warnings, and every `#print axioms` lists only `propext`, `Classical.choice` and
`Quot.sound`.

**Negative controls.**

- First version: a temporary module, since deleted, stated three claims that are each off by
  one, and all three were rejected. The claims were the rate-1/2 BLS block literal minus one
  (`fastBlock 104 59 141 = 22447965`), the matching top-stage literal plus one, and the surplus
  `2^30 r < N` at agreement `729548694` with the same `(m, W)`.
- This revision: a temporary module, since deleted, claimed the surplus
  `2^30 r < fastCapSource (k-1) (m(A-1)) W v c` for all nine capped profiles. That is one error
  beyond each new floor, with the same `(m, W, v, c)` and `r`. It also claimed the rate-1/2 BLS
  capped block literal minus one. The kernel rejected all ten claims: `lean-check.sh` reported
  FAIL in 25 s with exactly ten errors, each a `decide` that proved its claim false.

## What is not proved

- None of the windows is closed; neither endpoint is claimed sharp.
- The capped and tiered floors are optimal only within the searched windows (sections 3 and 4).
- The order-two floors for `p ≥ 2^224` are not optimal; they are limited by kernel time.
- The order-four statements of section 1 beyond `order_four_exceeds` are COMPUTED and use the
  order-four block-min rank bound, which is not formalised at order four.
- MCA is untouched: order three and higher pay `(2k)^{r+1}` per stage there (scoping note).

## 7. Corrections against the first version

- "Order four does not fit any sponsor budget" is replaced by the kernel-checked statement: jet
  weight at least `j₀` does not fit. Order four of smaller jet degree fits and loses to order
  three (section 1).
- The order-four computed bounds held only for the full partition support. Truncated supports
  reach 198,229,260 / 467,597,246 / 669,719,072 / 813,207,488 without a budget, and the rate-1/16
  value passes the Johnson count. With the BLS budget, order four reaches 694,901,464 at rate
  1/16. Every value stays below order three.
- "Caps `b₃ ≤ c` help nothing" and "taking `Dν < mA ≤ D(ν+1)` loses nothing" were false. Both
  are now kernel-checked improvements (section 3). The small-cap numbers quoted for them were
  window-limited.
- "Order three does not help below `P_BLS`" was false at rate 1/16 for `p ≥ 2^246`. It is also
  false at more rates for `p ≥ 2^248` (computed).
- Rank modulo `2^61 - 1` is a lower bound on the rank over ℚ; section 5 states what it proves.
- The Johnson count now uses the least `e` with `(n-e)^2 ≤ n(k-1)`.
- `common_exceeds`: the factor range is 1.874 to 2.161; the `2^127` profiles, which that theorem
  does not cover, reach 2.169.
- The crossover script, the missing `tiered_r2_bls.out`, command lines in every output, and a
  `dfree_r2.out` without a traceback are now saved.

## Reproduce

```
cd scripts/probes/fourth_order_lists
python3 capcore.py                       # capped count replica self-test
python3 verify_capped_profiles.py        # section 3 literals
python3 order3_capped_trunc_search.py 2 bls 75 145 30 95 0 31 230 3   # one search of section 3
python3 order4_truncated.py              # section 1, truncated order four
python3 crossover_r2.py 2                # section 5, order three below P_BLS
./reproduce.sh                           # every output of the directory
cd ../../..
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/ThirdOrderCappedLists.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV3.lean
```
