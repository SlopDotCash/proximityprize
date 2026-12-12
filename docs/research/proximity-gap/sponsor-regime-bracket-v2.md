# Sponsor-regime bracket, second version

> **Superseded (2026-11-29).** The list floors are raised by `SponsorRegimeBracketV3` (capped
> order-three interpolation, [note](fourth-order-list-bounds.md)) and the rate-1/2 ceilings for
> `p < 2^255` by `SponsorRegimeBracketV4` ([note](sponsor-regime-ceilings.md)). The MCA floors
> below are unchanged.

Module: [`SponsorRegimeBracketV2.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV2.lean).
It imports the first version, [`SponsorRegimeBracket.lean`](sponsor-regime-bracket.md), and
leaves it unchanged. The setting is the same: `n = 2^30`, tolerance `2^-128`, budget
`floor(p/2^128)`, and rate index `j` for the rates 1/2, 1/4, 1/8 and 1/16. The exact answers are
`RankReview.listAnswer` and `RankReview.mcaAnswer`.

## What changed

1. **List floors for `P_BLS <= p`.** These now come from the order-three bound
   `ThirdOrderAllWidthLists.bls_production` (see the
   [third-order list bounds](third-order-list-bounds.md)). The order-two bound is no longer used
   there.
2. **Rate-1/2 list ceiling.** It is now 524,288,001, from
   `AnchoredHalfRateSponsorList.sponsor_first_failure_le` (see the
   [anchored half-rate list](anchored-half-rate-sponsor-list.md)). It was 528,482,305.
3. **Rate-1/2 MCA ceiling.** It is also 524,288,001 (`half_mca_fail`). It was 528,482,305.

Every other endpoint is the same as in the first version. That covers the MCA floors, and the
list and MCA ceilings at rates 1/4, 1/8 and 1/16.

## Kernel-checked statements

The module passes `lean-check.sh` with 0 warnings. Every `#print axioms` reports
`[propext, Classical.choice, Quot.sound]`.

- `bls_bracket_v2`: for a prime `P_BLS <= p < 2^256`, a smooth domain
  `D : Fin (2^30) ↪ ZMod p`, any `j`, and any positive width, both answers are `some e`. The
  list answer lies in `[blsListFloor j, listCeiling j]` and the MCA answer lies in
  `[blsMcaFloor j, mcaCeiling j]`.
- `prime246_bracket_v2`: the same for `2^246 <= p < 2^256`. The list floors are the order-two
  `SponsorRegimeBracket.listFloor`, from `SecondOrderAllWidthLists.production_budget`, which
  needs `2^222 <= p`. The MCA floors are `mcaFloor246`. No order-three result covers the whole
  range `[2^246, 2^256)`: `bls_production` needs `P_BLS <= p` (about `2^254.86`), and
  `ThirdOrderAllWidthLists.production_budget` needs `2^255 <= p`.
- `prime255_bracket_v2` (extra): for `2^255 <= p < 2^256`, the list floors come from the
  budget-`2^127` order-three profiles. The MCA floors are the BLS ones, since `P_BLS < 2^255`.
- `bls_field_bracket_v2`: the case `p = P_BLS`. `domain30_bracket_v2`: the full BLS bracket on the
  explicit smooth domain `SponsorRegimeBracket.domain30`, with no hypotheses.
- `bls_mca_deltaStar_v2`, `prime246_mca_deltaStar_v2`: at every positive width,
  `safe/n <= MCAThresholdLedger.mcaDeltaStar (RS[D,k]^width) 2^-128 <= mcaCeiling j / n`.
- `half_scalar_list` and `half_mca_fail`: the general rate-1/2 failure statements. They hold
  for any field with `|F| < 2^256` and any smooth domain of size `2^30`.
- `improvement`, `safe_beyond_johnson_v2`: the endpoint arithmetic. Both rate-1/2 ceilings drop
  by `2^22`. Every new safe count lies beyond the Johnson count.

### Brackets (first failing error count, and the count divided by `n`)

| Rate | List, `P_BLS <= p` | List, `2^246 <= p` | List floor, `2^255 <= p` | MCA, `P_BLS <= p` | MCA floor, `2^246 <= p` |
|---|---|---|---|---|---|
| 1/2 | [343,717,678; 524,288,001] = [0.32011; 0.48828] | [338,952,193; 524,288,001] | 343,791,977 (0.32018) | [332,922,881; 524,288,001] = [0.31006; 0.48828] | 332,922,881 |
| 1/4 | [589,792,335; 796,917,761] = [0.54929; 0.74219] | [581,959,681; 796,917,761] | 589,897,483 (0.54938) | [570,425,345; 796,917,761] = [0.53125; 0.74219] | 570,163,201 |
| 1/8 | [752,465,496; 931,135,489] = [0.70079; 0.86719] | [743,964,673; 931,135,489] | 752,565,292 (0.70088) | [734,003,201; 931,135,489] = [0.68359; 0.86719] | 731,119,617 |
| 1/16 | [858,958,761; 1,002,438,657] = [0.79997; 0.93359] | [850,657,281; 1,002,438,657] | 859,049,194 (0.80005) | [843,055,105; 1,002,438,657] = [0.78516; 0.93359] | 839,385,089 |

All three theorems share the same ceilings. In the BLS range the window widths shrink from
0.17651 / 0.20020 / 0.17432 / 0.14136 to 0.16817 / 0.19290 / 0.16640 / 0.13363 for lists. For
MCA they shrink from 0.18213 to 0.17822 at rate 1/2, and the other three rates are unchanged.

## The rate-1/2 MCA ceiling

`SameDomainListMca.from_list` turns a scalar list of `L + 1` codewords into one pair of words.
That pair has a set `G` of bad folding scalars with `(L+1)(q+1) <= |G| (q + 1 + L(k-1))`. The
test fails once `|G| > floor(q/2^128)`. With `k = 2^29` and `q < 2^256`, this needs
`(L + 1 - B)(q + 1) > B L (k - 1)` with `B = floor(q/2^128) < 2^128`. So `L` must exceed
`2^128` by more than about `2^29`. A list of size `2^128 + 1` fails this when `q` is within
about `2^157` of `2^256`. A class-size version of the anchored pigeonhole was therefore
needed, and this file proves it:

- `quotient_family_large`: if `512 B < N`, some exponent-sum class modulo 512 has more than `B`
  members. Here `N = 217086736916601413743052182360046649429240` is the exact size of the
  anchored triple-block family (`AnchoredHalfRateSponsorList.card_members`). The original
  `quotient_family` asks for `B < 2^128`. The file takes `B = 2^128 + 2^125`, and
  `512 B < N` holds because `N / 512` is about `1.246 * 2^128`.
- `cyclic_failure_large` and `smooth_failure_large`: the anchored lifting proofs, run again
  with this hypothesis in place of `B < 2^128`.
- `half_scalar_list`: the width-one list, mapped to the scalar code by
  `Code.Lambda_le_of_injective_comp` with the symbol map `x ↦ x 0`. It exceeds `2^128 + 2^125`
  at `524288001` errors (agreement `549453823`).
- `count_room`: the counting inequality for every `q < 2^256`.
- `half_mca_fail`: puts these together with `MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set`
  and `BoundarySecurityBudget.count_ratio_le_iff`.

`epsMCA_interleaved_eq` carries the failure to every width. The `mcaDeltaStar` upper ends use
it.

## Checks

- Negative control: in a temporary copy, the rate-1/2 MCA ceiling was set to 524,288,000 and the
  BLS rate-1/2 safe list count to 343,717,678. The copy was rejected at `mca_fail_v2` (no failure
  is proved at 524,288,000) and at `list_safe_bls` (the order-three certificate covers
  343,717,677 errors, not 343,717,678). It was also rejected at the `rfl`/`decide` bookkeeping
  lemmas. The file was then restored and recompiled.
- The dependency `SameDomainListMca` had no olean in the shared build. It was compiled first
  (OK, 0 warnings).

## What is not proved

- The windows remain open. Neither endpoint is claimed to be sharp.
- No order-three list floor is proved for `2^246 <= p < P_BLS`. That would need new
  order-three profiles at a budget near `2^118`.
- The MCA floors are unchanged. Order three does not reach MCA.
- The theorems are stated on `Fin (2^30)` only, as in the first version.
- The module is not imported by `ArkLib/Research/ProximityGap/All.lean`. Adding that import is
  the integration step, and it also needs `SameDomainListMca` to be built.

## Reproduce

```
scripts/pg-warm.sh
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SponsorRegimeBracketV2.lean
```

This needs oleans for `SponsorRegimeBracket`, `ThirdOrderAllWidthLists`,
`AnchoredHalfRateSponsorList`, `SameDomainListMca` and their Frontier dependencies.
