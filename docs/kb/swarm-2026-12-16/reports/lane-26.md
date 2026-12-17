STATUS: IN PROGRESS (tasks 1-2 done in Lean; task 3 profile probe done, Lean in progress)

# Lane 26: Lean MCA floors on extension fields (swarm 2026-12-16)

Branch `claude/pp1216-l26-extension-field-floors`, based on `origin/main`. Labels: **[L]** Lean,
axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only); **[P]** reproducible probe;
**[A]** analysis only. Every bracket names its field class. A bracket for an extension field is
not a bracket for the prime fields.

## Headline

1. **[L] Task 1: the floor step holds on every finite field.** `RankReview.mcaAnswer` and
   `mcaAnswer_correct` were already field-generic; only `SponsorRegimeBracket.mca_floor_of_safe`
   and `mca_le_of_fail` were stated over `ZMod p`, and their proofs never used `ZMod p`. Nothing
   in the generalisation is intrinsic to `ZMod p`. New: `mca_floor_of_safe_field`,
   `mca_le_of_fail_field` (any finite field, any tolerance `ε`), the `epsMCA` forms
   `mca_floor_of_eps_field`, `mca_le_of_eps_fail_field`, and the `ZMod p` instances
   `mca_floor_of_safe_zmod` (proof term definitionally equal to the in-tree one,
   `mca_floor_of_safe_zmod_agrees` is `rfl`) and `mca_le_of_fail_zmod`. No existing statement
   changed.
2. **[L] Task 2: first above-Johnson MCA brackets for a non-prime field.**
   `field_bracket`: for **every finite field `F`** with `limit·2^128 ≤ |F| < 2^256`
   (`limit = ⌊P_BLS/2^128⌋`, window `[2^254.857, 2^256)`, `limit_window`), characteristic at
   least the dimension, and **every smooth domain** `D : Fin (2^30) ↪ F`, the first failing MCA
   error count at tolerance `2^-128` exists and lies in

   | rate | floor | ceiling |
   |---|---:|---:|
   | 1/2 | 334,447,657 | 520,093,680 |
   | 1/4 | 576,430,942 | 792,723,457 |
   | 1/8 | 739,320,307 | 926,941,185 |
   | 1/16 | 847,967,371 | 1,000,341,505 |

   The floor half (`field_floor`) needs only an injective domain. All floors are beyond the
   Johnson count (`floor_beyond_johnson`). Ceilings are the field-generic
   `McaPoleFailure.production_all` and `SponsorPaddedDeepMca.production`.
   - **Named instance: Goldilocks⁴** (`F = GaloisField (2^64−2^32+1) 4`, class (b): extension
     field, its `μ_{2^30}` lies in the base field). `goldilocks4_bracket` (every smooth domain),
     `goldilocks4_smooth_domain` (one exists; non-vacuity). Primality of the Goldilocks prime by
     a Lucas certificate (`goldilocks_prime`).
   - **No other named field of lane 21's table is in this window** (`p0_pow_eight_lt`):
     `𝔽_{(3·2^30+1)^8}` (2^252.68), `M31^8` (2^248), BabyBear⁸ (2^247.3), KoalaBear⁸ (2^247.9)
     and `𝔽_{(2^127−1)^2}` (2^254) are all below `limit·2^128`. The obstruction is the count
     `limit`, not the characteristic (all have characteristic `≥ 2^29`).
   - Lane 21's lower CS25 ceilings for Goldilocks⁴ (791,360,787 at rate 1/4) are [P] only; the
     Lean bracket uses the field-generic ceilings.

## Files and commits

| file | content | commit |
|---|---|---|
| `ArkLib/Research/ProximityGap/Frontier/_S16L26ExtensionFieldFloors.lean` | tasks 1-2 | `a40d2d7eb3` |
| `scripts/probes/s16_l26_rebudget_profiles.py`, `_out_…txt` | task 3 profile search | pending |

`#print axioms` for every theorem in `_S16L26ExtensionFieldFloors.lean`: `[propext,
Classical.choice, Quot.sound]` or a subset (`limit_window`, `p0_pow_eight_lt`: `[propext]`).
Checked with `lake env lean` on the box.

## Task 3: smaller fields (in progress)

[P] `s16_l26_rebudget_profiles.py` keeps every cover-shape parameter of the in-tree profiles
(multiplicity, weight, first-jet shapes, degree caps, the `topCut` table) and moves only the
agreement `A`, the incidence cut `L` (and hence `H` and the charges). For the count
`budget8 = ⌊p0^8/2^128⌋ ≈ 2^124.68` (4.52 times smaller than `limit`) the radius loss is only
4.7M / 5.9M / 5.0M / 4.6M errors: floors 329,762,982 / 570,487,854 / 734,333,780 / 843,351,463.
The loss is small because the height `H` falls from 1141 to 262 (rate 1/2) when `A` rises by
0.6%: the source surplus `dim − n·rank` is a small difference and grows fast with `A`.
For the M127² count `2^126`: floors 333,414,607 / 575,133,634 / 738,224,256 / 846,954,172.
For `M31^8` (`2^120`) and BabyBear⁸ (`2^119.3`) the fixed shapes fail: with `H` pinned at the
degree cap the cost stays above `2^120.0` at any useful radius; a reshaped profile (smaller
caps and multiplicity) is needed.

## Task 4: list side

[A] The list floors (`FlagBlsHalf104`, `LowerRateExchange`, `FlagBlsEighth`,
`FlagBlsSixteenth`) go through `FlagStaircaseLists.OutputSound.scalar` /
`StaircaseLists.OutputSound.scalar`, which are stated for **any field** with
`ringChar F = 0 ∨ 2^30 ≤ ringChar F`. Only the wrappers `OutputSound.all_width` and
`list_floor_of_safe` are `ZMod q`-specific, and their proofs do not use it. Their budgets are
literals just below `limit`, so they transfer to fields with `budget·2^128 ≤ |F|` and
characteristic at least `2^30` (Goldilocks⁴ yes; `𝔽_{p0^8}` needs re-budgeted list profiles).
Lean pending.

## Open leads

1. Lean for the re-budgeted MCA profiles (`𝔽_{p0^8}`, `𝔽_{M127^2}` and every field of order at
   least `2^252.68`), in progress.
2. Field-generic list floors (task 4), Goldilocks⁴ list bracket.
3. Reshaped MCA profiles for budgets near `2^120` (`M31^8`, BabyBear⁸).
