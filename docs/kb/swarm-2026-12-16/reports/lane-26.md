STATUS: DONE (tasks 1-4 Lean-proved; upward re-budget raises the floors for every field of order at least 2^255, prime fields included)

# Lane 26: Lean MCA floors on extension fields (swarm 2026-12-16)

Branch `claude/pp1216-l26-extension-field-floors`, based on `origin/main`. Labels: **[L]** Lean,
axiom-clean (`propext`, `Classical.choice`, `Quot.sound` only, checked by `#print axioms` with
`lake env lean`); **[P]** reproducible probe; **[A]** analysis only. Every bracket names its
field class. **A bracket for an extension field is not a bracket for the prime fields.**

## Headline

1. **[L] Task 1: the floor step holds on every finite field.** `RankReview.mcaAnswer` and
   `mcaAnswer_correct` were already field-generic. Only `SponsorRegimeBracket.mca_floor_of_safe`
   and `mca_le_of_fail` were stated over `ZMod p`, and their proofs never use `ZMod p`. Nothing
   in `mcaAnswer` or `prizeThreshold` is tied to `ZMod p`; the generalisation is a restatement.
2. **[L] Task 2: first above-Johnson MCA brackets on non-prime fields**, for every smooth
   length-`2^30` domain, tolerance `2^-128`, first failing error count in `[floor, ceiling]`:

   | field (class) | `log2 |F|` | 1/2 | 1/4 | 1/8 | 1/16 | theorem |
   |---|---:|---|---|---|---|---|
   | any `F`, `limit·2^128 ≤ |F| < 2^256`, char `≥ k` | ≥ 254.86 | [334,447,657; 520,093,680] | [576,430,942; 792,723,457] | [739,320,307; 926,941,185] | [847,967,371; 1,000,341,505] | `field_bracket` |
   | Goldilocks⁴ (b: domain in base field) | 256.0 | same | same | same | same | `goldilocks4_bracket` |
   | any `F`, `budget8·2^128 ≤ |F| < 2^256`, char `≥ k` | ≥ 252.68 | [329,762,982; 520,093,680] | [570,487,854; 792,723,457] | [734,333,780; 926,941,185] | [843,351,463; 1,000,341,505] | `field_bracket8` |
   | `𝔽_{p0^8}`, `p0 = 3·2^30+1` (b) | 252.68 | same as row 3 | | | | `p0Eight_bracket` |
   | `𝔽_{(2^127−1)^2}` (c: domain in no proper subfield) | 254.0 | same as row 3 | | | | `m127Sq_bracket` |
   | any `F`, `budgetBB·2^128 ≤ |F| < 2^256`, char `≥ k` | ≥ 247.26 | [324,940,016; 520,093,680] | [563,916,157; 792,723,457] | [727,426,099; 926,941,185] | [837,711,718; 1,000,341,505] | `field_bracketBB` |
   | BabyBear⁸ (c: domain in no proper subfield) | 247.26 | same as row 6 | | | | `babyBear8_bracket` |
   | `M31^8` (b: domain in `𝔽_{q^2}`) | 248.0 | same as row 6 | | | | `m31Eight_bracket` |
   | Goldilocks⁴ at its own count `⌊p^4/2^128⌋` (b) | 256.0 | [335,124,177; 520,093,680] | [577,274,455; 792,723,457] | [740,032,180; 926,941,185] | [848,624,028; 1,000,341,505] | `goldilocks4_bracket_own` |

   Each named field also has a `*_smooth_domain` theorem: a smooth length-`2^30` domain exists
   and carries the bracket (non-vacuity), from `exists_smooth_domain` (any finite field with
   `2^30 ∣ |F| − 1`). All floors are beyond the Johnson count (`floor_beyond_johnson`,
   `floor8_beyond_johnson`, `floorBB_beyond_johnson`). Floors need only an injective domain
   (`field_floor`, `field_floor8`, `field_floorBB`). The characteristic condition is
   `prizeDimension j ≤ ringChar F` (`2^29 ≤ ringChar F` suffices at every rate).
   Ceilings are the field-generic `McaPoleFailure.production_all` (rate 1/2) and
   `SponsorPaddedDeepMca.production`. Lane 21's lower CS25 ceilings for these fields are [P]
   only and are not used.
3. **[L] Task 3: smaller fields.** The count `limit = ⌊P_BLS/2^128⌋`, not the characteristic,
   was the obstruction. Regenerating the `PositiveJetCoverMca` profiles for a smaller count works:
   - Same cover shapes, larger agreement (`_S16L26RebudgetedJetCover`): at `⌊p0^8/2^128⌋`
     (4.52 times smaller) the loss is only 4.7M / 5.9M / 5.0M / 4.6M errors. The height `H`
     falls from 1141 to 262 (rate 1/2) when `A` rises by 0.6%, because the source surplus
     `dim − n·rank` is a small difference that grows fast with `A`.
   - At `2^120` and below the in-tree shapes give only below-Johnson radii (height pinned at the
     degree cap). Smaller shapes work (`_S16L26ReshapedJetCover`): uniform caps 23/31/40/51,
     multiplicities 17/17/16/15, weights 6/10/11/13, 3/5/5/5 first-jet classes, block covers by
     the smaller of all rows and all columns. Floors 324.9M / 563.9M / 727.4M / 837.7M, 10.4M /
     27.0M / 33.3M / 32.4M errors beyond Johnson.
   - [A] Limit of the method: the charge contains `H·c3·j^3` with `j ≈ 2k·cap ≥ 2^31`, so counts
     below about `2^108` cannot be met. `𝔽_{p0^7}` (`2^221`, count `2^93`) and smaller fields are
     out of reach. The probe confirms no profile at `p0^7`.
4. **[L] Task 4: list side transfers.** `FlagStaircaseLists.OutputSound.scalar` and
   `StaircaseLists.OutputSound.scalar` are stated for any field with characteristic 0 or
   `≥ 2^30`; only the `all_width` wrappers and `list_floor_of_safe` used `ZMod q`, without need.
   `_S16L26ExtensionFieldLists`: `field_list_floor` (any injective domain, any width) and
   `field_list_bracket` (smooth, `|F| < 2^256`) for every finite field with `ringChar F ≥ 2^30`
   and `B_j·2^128 ≤ |F|` (`B_j ≤ limit`, the profile's literal budget). List brackets
   `[345,008,792; 528,482,305]`, `[591,291,769; 796,917,761]`, `[753,993,936; 931,135,489]`,
   `[860,761,853; 1,002,438,657]`; instance `goldilocks4_list_bracket` (Goldilocks⁴, class b).
   The list profiles have the same budget obstruction for smaller fields; re-budgeting them was
   not attempted.

5. **[L] Upward re-budget (prime fields too).** `PositiveJetCoverMca` uses the count
   `limit ≈ 2^126.86` on every field it covers. Every field with `2^255 ≤ |F|` has count at least
   `2^127`. Re-budgeting the same shapes to `2^127` (`_S16L26UpwardRebudget`) gives
   `field_bracket255`, and for **prime fields `2^255 ≤ p < 2^256`, class (a)**,
   `prime_bracket255`: floors `334,564,990 / 576,578,227 / 739,444,613 / 848,082,460`, which
   exceed the `PositiveJetCoverMca` floors by `117,333 / 147,285 / 124,306 / 115,089` errors
   (`gain255`). The rate-1/8 profile comes from a wider cut scan than the probe's default
   (which stops at 739,444,330). This covers the upper half of the sponsor range only; primes in
   `[P_BLS, 2^255)` keep the `PositiveJetCoverMca` floors.

## Files and commits (all on `claude/pp1216-l26-extension-field-floors`)

| file | content | commit |
|---|---|---|
| `ArkLib/Research/ProximityGap/Frontier/_S16L26ExtensionFieldFloors.lean` | tasks 1-2, Goldilocks⁴ | `a40d2d7eb3` |
| `ArkLib/Research/ProximityGap/Frontier/_S16L26RebudgetedJetCover.lean` | `recover_gen`, `profile8`, `𝔽_{p0^8}`, `𝔽_{M127^2}` | `a9d50a0cce` |
| `ArkLib/Research/ProximityGap/Frontier/_S16L26ReshapedJetCover.lean` | `recover_any`, `profileBB`, BabyBear⁸, `M31^8` | `b1e82bc109` |
| `ArkLib/Research/ProximityGap/Frontier/_S16L26ExtensionFieldLists.lean` | task 4, Goldilocks⁴ lists | `b1e82bc109` |
| `ArkLib/Research/ProximityGap/Frontier/_S16L26UpwardRebudget.lean` | `Recovers` packaging, counts `2^127` and Goldilocks⁴ | see branch head |
| `scripts/probes/s16_l26_rebudget_profiles.py` + `_out_` | fixed-shape re-budget search (both directions), replays `profile8` | `a9d50a0cce`, `8b20967c99` |
| `scripts/probes/s16_l26_reshape_profiles.py` + `_out_` | reshape descent, `--finalize` emits `profileBB` | `b1e82bc109`, `8b20967c99` |

`#print axioms` for every theorem in the four files: `[propext, Classical.choice, Quot.sound]`
or a subset. Primality: Goldilocks, `3·2^30+1`, BabyBear by Lucas certificates (binary powers
evaluated by `decide`), `2^127−1` and `2^31−1` by Mathlib's Lucas–Lehmer `norm_num` extension.
No `native_decide`, no `sorry`.

## Refuted / limits

- [L] `p0_pow_eight_lt`: no `(3·2^30+1)^e`, `M31^e`, BabyBear or KoalaBear extension, and not
  `𝔽_{(2^127−1)^2}`, reaches `limit·2^128`; Goldilocks⁴ is the only named field in lane 21's
  table where the in-tree count applies unchanged.
- [P] At `P_BLS` the reshape search (no sparse corrections) reaches only 333.77M at rate 1/2,
  below the in-tree 334.45M: the in-tree shapes are right at that count, the smaller shapes win
  only at small counts.
- [A] KoalaBear⁸ has no length-`2^30` smooth domain (2-adicity of `p^8 − 1` is 27).
- [A] Lane 21's pole-line ceiling argument needs `m > |F|/2^128` and `m^2 k < |F|`, impossible at
  `e = 8`; so no Lean ceiling below the field-generic one is available for `𝔽_{p0^8}` from it.

## Open leads

1. Finer slices of `[2^255, 2^256)`: a prime near `2^256` has count near `2^128`, where the same
   shapes give about +677k / +844k / +712k / +657k (the Goldilocks⁴ profile is exactly this
   case). Slicing at, e.g., `2^255.5` would give intermediate gains; each slice costs one
   kernel count evaluation (minutes). The slice `[P_BLS, 2^255)` has only 1.1 times the count
   range and cannot gain more than about 117k.
2. Re-budgeted list profiles for `𝔽_{p0^8}`, BabyBear⁸, `M31^8` (the list analogue of task 3).
3. Sparse cover corrections (`topCut`-style) for the reshaped profiles: at `P_BLS` they were
   worth about 0.1% of the rank; a few hundred thousand errors at most.
4. A Lean version of the CS25 ceilings for class (b) fields of large base (`M31^8`, Goldilocks⁴)
   would tighten the upper ends at rates 1/2 and 1/4 by 0.5M–1.8M.
