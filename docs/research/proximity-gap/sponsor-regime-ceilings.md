# Sponsor-regime ceilings: a partial second anchor at rate 1/2, and why the other rates do not move

Snapshot of 2026-11-29. Modules:
[`SponsorRegimeTwoAnchor.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeTwoAnchor.lean),
[`SponsorRegimeCeilingsFamily.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilingsFamily.lean),
[`SponsorRegimeCeilings.lean`](../../../ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilings.lean).
Scripts: [`scripts/probes/sponsor_ceilings/`](../../../scripts/probes/sponsor_ceilings/).

Setting as in the [version-2 bracket](sponsor-regime-bracket-v2.md): `n = 2^30`, tolerance
`2^-128`, budget `B = ⌊p / 2^128⌋`, rates 1/2, 1/4, 1/8, 1/16. The version-2 ceilings are
524,288,001 / 796,917,761 / 931,135,489 / 1,002,438,657 for lists and for MCA.

## Results

| Statement | Range | Standing |
|---|---|---|
| Rate 1/2, lists and MCA: first failure `≤ 524,287,992` (was 524,288,001) | every prime `p < 2^255`, every smooth `D : Fin (2^30) ↪ ZMod p`, every width | **KERNEL-CHECKED** (`bls255_half_ceilings`, `zmod255_list_ceiling`, `zmod255_mca_fail`, `zmod255_mca_ceiling`) |
| Rate 1/2 brackets `[343,717,678; 524,287,992]` (lists) and `[332,922,881; 524,287,992]` (MCA) | every prime `P_BLS ≤ p < 2^255`; non-vacuous on the explicit BLS12-381 domain | **KERNEL-CHECKED** (`bls255_half_bracket`, `domain30_half_bracket`; floors from `SponsorRegimeBracketV2.bls_bracket_v2`) |
| Same, for every finite field with `\|F\| < 2^255` (list form, prize form, list answer, scalar MCA) | general fields | **KERNEL-CHECKED** (`sponsor255_list_failure`, `sponsor255_prize_failure`, `sponsor255_first_failure_le`, `sponsor255_mca_fail`) |
| Rate 1/2, lists and MCA: `≤ 524,287,996` | every `p < 2^256` (the whole sponsor range) | **COMPUTED** + proof sketch (depth-3 family below; not formalised; the referee checked a complete argument) |
| Rate 1/2: `≤ 524,287,991` in the range `p < 2^255` | `p < 2^255` | **COMPUTED** + proof sketch (depth-3 family, separable cost, `g = 10`; margin 1.3%). The non-separable pair-key search of `flat_depth3_search.py` gives `g = 11`, i.e. `≤ 524,287,990` (COMPUTED, recounted by the referee) |
| Rates 1/4, 1/8, 1/16: no construction of the anchored-locator type found that lowers the ceilings (excluded at rates 1/8 and 1/16; heuristic, with a margin of a few bits, at rate 1/4) | all `p < 2^256` | **COMPUTED** (exact class sizes) + the accounting below; an obstruction for this construction family only, not a lower bound on the true threshold |

The range `p < 2^255` contains the BLS12-381 scalar field `P_BLS ≈ 2^254.86`, so the BLS bracket
of `SponsorRegimeBracketV2.bls_bracket_v2` becomes `[343,717,678; 524,287,992]` for lists and
`[332,922,881; 524,287,992]` for MCA at rate 1/2 for every prime `P_BLS ≤ p < 2^255`. The gain is
9 errors out of `2^30`; it is real but tiny. Its interest is the mechanism, and the fact that
nothing larger is available in this family (next sections).

## The construction (rate 1/2, level 256, `h = 2^22`)

* **Two anchors and a roots fibre.** Reserve the quotient exponents `0` (anchor `y = 1`), `128`
  (anchor `y = -1`) and `64` (the `h - 1` common roots). Each listed word `H(X) q_T(X^h)` agrees
  with the centre on its 129 root fibres, the roots, the **whole** fibre over `1`, and `g` sites
  of the fibre over `-1`. The generic lift is `SponsorRegimeTwoAnchor.locator_list_lower_pq`
  (summed gains; the earlier lemmas give each word one slot only). Errors:
  `256h - (129h + (h-1) + h + g) = 125h + 1 - g`.
* **Family.** Cut the pair-node tree of `μ_256` (pair nodes `{j, 256-j}`, children of `{2a,-2a}`
  are `{a,-a}`, `{128-a,128+a}`) into 18 depth-2 blocks (16 rooted at level 2, 2 at level 5) and
  the top pair `{64,192}` (only `192` is used). A block state picks multiplicities with every
  root-to-bottom path summing to 3 (272 oriented states, 17 types). Then every member has
  constant leaf vector 7 at the anchor `1`, so `L_T(1)` is fixed by `Σ j mod 512`
  (`member_weight`, `locator_one`).
* **Anchor `-1`.** The shift by `128` sends every pair node to its sibling. For a sibling pair of
  blocks `(c, 32-c)` the weight product at `-1` is a leaf monomial whose exponents
  `3 ∓ d1 - δ`, `3 ∓ d2 + δ` depend only on the d-triple `(d1, d2, δ)` (internal sibling
  differences and the root difference). So `L_T(-1)` is fixed by `Σ j mod 512`, one sign, and
  the nine d-triples (`locator_neg_one`, the exponent identities `eSide` checked by `decide`).
* **Slots.** Only the members whose nine d-triples have total cost `≤ 4` (an integer table of
  rounded saddle-point log-ratios, `costTab`) are kept: exactly
  `51,421,584,063,013,983,279,802,427,472,414,605,574,144 ≈ 2^135.24` assignments
  (`card_chosen`, Kronecker-digit count evaluated in the kernel), with at most
  `2 · 225,037 = 450,074` values at `-1` (`card_Dball`, `card_palette`). Every member has an even
  exponent sum, so one of the 256 even classes modulo 512 holds more than `2^127 + 2^124`
  members (`quotient_class`). With `g = ⌊2^22 / 450074⌋ = 9`: `125h + 1 - 9 = 524,287,992`.
* **MCA.** `SameDomainListMca.from_list` with the scalar list of size `> 2^127 + 2^124` and
  `count_room` (every `q < 2^255`) gives more than `⌊q/2^128⌋` bad scalars at the same radius
  (`sponsor255_mca_fail`, `zmod255_mca_ceiling`).
* **Why only `p < 2^255`.** The full range needs a class of size `> 2^128 + 2^125`, i.e. more
  than `256 (2^128 + 2^125) ≈ 2^136.17` kept members; this family has `2^141.93` members in all
  and keeping `2^136.17` of them needs about `3.5 · 10^6` d-vectors, so `g = 0`
  (`flat_cost_search.py`).

Checks: lean-check OK on all three modules (0 warnings; every `#print axioms` is
`[propext, Classical.choice, Quot.sound]`; 9 s, 62 s, 49 s). Negative control: in a temporary
module the claim at 524,287,991 errors and a count off by one were both rejected. The anchor
identities were also checked numerically in `F_12289` on random members
(`verify_flat_family.py`).

## Computed extension: depth-3 blocks reach the whole range

Replace the 16 level-2 blocks and the 2 level-5 blocks by 8 depth-3 blocks rooted at level 3
(path sum 4) and 2 depth-1 blocks rooted at level 5 (path sum 2). Each depth-3 block is the
level-3 node `{8c, 256-8c}` over the old depth-2 pair `(c, 32-c)`. The family has `2^144.05`
members; the d-vector has 29 coordinates. With the separable cost `0, 1, 3` for `|d| = 0, 1, 2`
and total cost `≤ 4` (`flat_depth3_separable.py`):

* `N = 109,368,439,134,982,326,274,573,233,848,718,408,393,882 ≈ 2^136.33 > 256 (2^128 + 2^125)`,
  `|D| = 414,237`, `g = ⌊2^22 / 828,474⌋ = 5`: rate-1/2 lists and MCA fail at
  **524,287,996** errors for **every** `p < 2^256` [COMPUTED + proof sketch];
* for `p < 2^255` the same family gives `g = 10` (524,287,991 errors) with costs
  `(0,1,3), (0,1,3), (0,2,5), (0,2,5)` for the four coordinate kinds.

The anchor identities for this family were checked numerically in `F_12289`
(`verify_depth3_family.py`, 920 same-key comparisons). The Lean formalisation is not done: a
depth-3 block has 207,826 oriented states, so the table-driven proof used above does not scale;
the natural route is to describe a depth-3 state as a root choice plus two depth-2 states of
path sum `4 - x_root` (tables for path sums 2, 3, 4), reusing the depth-2 identities.

## Obstruction: what anchored-locator families can and cannot do in the sponsor regime

All counts below are exact integers (log2 shown), for uniform leaf targets, from
`explore_modes.py` and `mu4_anchor_dp.py` (the latter validated by brute force on `M = 16, 32`).
"Unsigned" counts are before the `≤ 2M` root-of-unity label classes; a class must exceed
`B ≈ 2^128` (`2^128 + 2^125` for MCA transfer).

| level `M` | roots `t` | all subsets | one anchor | anchors ±1 |
|---|---|---|---|---|
| 256 | 129 (rate 1/2) | 249.63 | 147.57 | 126.24 |
| 256 | 65 (rate 1/4) | 204.28 | 112.96 | 85.94 |
| 256 | 33 (rate 1/8) | 137.78 | 67.60 | 48.13 |
| 512 | 129 (rate 1/4) | — | 229.22 | 174.37 |
| 512 | 65 (rate 1/8) | — | 137.20 | 98.63 |
| 512 | 33 (rate 1/16) | 172.58 | 74.87 | 51.56 |
| 1024 | 65 (rate 1/16) | — | 152.15 | 105.65 |

Accounting [WRITTEN PROOF]: at level `M` with `t = ρM + 1` roots, one roots fibre and
`R - 1` full anchors, the error count is `(M - t - R) h_M + 1`; one fibre of a slot palette of
`K` values adds `⌊h_M / K⌋`. Halving `M` gains `2 h_M` per level but takes roughly the square root of the population;
the current ceilings sit at the coarsest level whose plain family exceeds `B` (`M = 256, 256,
256, 512`), plus one full anchor at rate 1/2. Consequences [COMPUTED]:

* **Rate 1/4.** One anchor at level 256 holds at most `2^104.96` per class, and at most `h` slot
  values fit one fibre, so even `h` slots of the best mode reach only `2^126.96 < 2^128`. At
  level 512 the anchors ±1 hold `2^174.37` but only **tie** the current ceiling
  (`380 h_512 + 1`); a third anchor costs about 40 bits at level 256 (`2^84.94 → 2^45.03` for
  `t = 64`, `mu4_anchor_dp.py`); at level 512 the cost is extrapolated, not computed, and the
  conclusion there needs it to exceed about 58 bits. The single-fibre bound above does not
  cover a multi-anchor allocation over the three non-root `μ_4` fibres: `3h · 2^104.96 = 2^128.54`
  exceeds `2^128`. At the BLS budget, about `2^126.857`, it does not even exclude the
  single-fibre case. A sampling estimate of the near-uniform mode mass puts the best one- and
  three-fibre palettes at about `2^123.8` and `2^125.4` per class, so rate 1/4 is probably not
  improvable this way, but only by a few bits (heuristic).
* **Rate 1/8.** The plain family at level 256 has only `2^129.8` per product class (1.8 bits of
  slack); one-anchor modes hold `2^59.6`. At level 512 even the ±1 pair (`2^98.6`) cannot tie.
* **Rate 1/16.** One-anchor modes at level 512 hold `2^65.9` per class; at level 1024 two full
  anchors (±1) tie and three would improve.
* **Rate 1/2.** A second full anchor (±1 together) leaves `2^126.24` before labels, short by
  about 12 bits; only partial second anchors remain, which is the result above. Over the full
  dynamic-programming class (not only flat families) the best ball found gives `g = 3`
  (`half_partial_anchor_ball.py`), the flat depth-3 family `g = 5`.
* **Structural lemma** [stated; checked against the DP and brute force; the referee supplied an induction proof]: constant leaf vectors at
  both anchors ±1 force equal multiplicities on every pair of sibling pair-nodes and equal
  targets; hence `|T| ≡ x_top (mod 2)`, and with all of `μ_4` reserved `|T|` must be even. The
  ±1 pair costs 21.3 bits at rate 1/2 because 31 sibling pairs lose their freedom.
* **MCA.** Without a list of size `> B`, the remaining MCA mechanism is a "fat spike" on an anchor
  fibre: one bad scalar per distinct anchor value. In characteristic 0 there are many distinct
  values (an estimate of `2^146`–`2^157` is not backed by a saved script), but distinctness modulo `p` cannot be certified for every
  prime in the range (cyclotomic units may have small multiplicative order modulo special
  primes), so this gives no uniform theorem. Circuit counts at the next coarser level fall short
  (`C(127,65) ≈ 2^123.13` at rate 1/2, `C(127,33) ≈ 2^101.33` at rate 1/4).

So within anchored-locator constructions (dyadic quotients, product classes, cyclotomic-unit
anchor constraints, slot palettes) no improvement was found beyond a few errors at rate 1/2. At
rates 1/8 and 1/16 the accounting excludes one; at rate 1/4 it is heuristic, with a margin of only a
few bits. This is an obstruction for the construction
family only; it says nothing about the true thresholds, which may lie anywhere in the brackets.

## What would finish the job

* Formalise the depth-3 family (full range, 524,287,996) through nested depth-2 states.
* Any further ceiling improvement at rates 1/4–1/16 needs a list construction outside this
  family: an agreement surplus between consecutive dyadic levels whose constraint costs fewer
  than about `0.4 log2(population)` bits per fibre of surplus, valid for every prime (only
  characteristic-0 coincidences are available uniformly). None is known.
* An MCA ceiling below the list ceiling at these budgets needs a certificate of many distinct
  bad scalars that holds for every prime; the fingerprint lemma provides distinctness only at
  points where the codewords do not share anchor values.

## Reproduce

```
python3 scripts/probes/sponsor_ceilings/gen_lean_tables.py   # tables + exact constants
python3 scripts/probes/sponsor_ceilings/verify_flat_family.py
python3 scripts/probes/sponsor_ceilings/flat_depth3_separable.py
python3 scripts/probes/sponsor_ceilings/explore_modes.py one 8 129
python3 scripts/probes/sponsor_ceilings/mu4_anchor_dp.py check
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SponsorRegimeTwoAnchor.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilingsFamily.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/SponsorRegimeCeilings.lean
```

Not done here: the modules are not in `ArkLib/Research/ProximityGap/All.lean`, and the ledgers
and `SponsorRegimeBracketV2` are unchanged (integration step).
