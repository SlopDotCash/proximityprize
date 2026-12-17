# Lane 26 — Lean MCA floors on extension fields

Branch: `claude/pp1216-l26-extension-field-floors` (based on `origin/main`)

## Why this lane exists

Lane 21 established that the challenge takes the field as an input and that extension fields with
a base-field smooth domain are in scope (ABF26 §2.6, §6.4), and proved kernel-checked MCA
**ceilings** for `F_{(3·2^30+1)^6}`. For extension fields the only floors are the published
field-generic ones (unique decoding, Johnson range), so there is no bracket above Johnson for any
extension field.

The synthesis lane (25, `NEXT.md` lead 1) noticed that `main` already has most of a floor:
`ArkLib/Research/ProximityGap/Frontier/FieldSizeProjection.lean` proves `absolute_error` and
`binary_bound` — `epsMCA ≤ 2^-b` at the `PositiveJetCoverMca` safe radii on **any finite field
`F`** with `prizeDimension j ≤ ringChar F` and `limit · 2^b ≤ |F|`. What is missing is the step from
that error bound to the answer: `SponsorRegimeBracket.mca_floor_of_safe` (and
`RankReview.mcaAnswer`) are stated for `ZMod p` only.

## Tasks

1. **Generalise the floor step.** State and prove `mca_floor_of_safe` (and whatever
   `mcaAnswer` / `prizeThreshold` plumbing it needs) for an arbitrary finite field, against the
   in-tree definitions, without changing the `ZMod p` statements (add a general version and
   derive the old one, or add it alongside).
2. **First extension-field brackets.** With `b = 128`, combine with `binary_bound` to get the
   floors `334,447,657 / 576,430,942 / 739,320,307 / 847,967,371` (the `PositiveJetCoverMca.safe`
   values; check them on `main`) for every finite field with `limit · 2^128 ≤ |F| < 2^256` and
   characteristic at least `k`, with any smooth domain of length `2^30`. Instantiate for named
   fields that admit a length-`2^30` domain: Goldilocks⁴ (domain in the base field, since
   `2^32 | p − 1`), `F_{(3·2^30+1)^e}` for the `e` that reach `|F| ≥ limit · 2^128`, and any other
   class lane 21's table lists. Pair each with the matching ceiling (field-generic
   `520,093,680 / 792,723,457 / 926,941,185 / 1,000,341,505`, or lane 21's lower ones where they
   apply) and state the resulting bracket.
3. **Smaller fields (synthesis lead 3).** For fields below `limit · 2^128` (e.g.
   `F_{(3·2^30+1)^8}`, `M31^8`), the obstruction is the count `limit = ⌊P_BLS / 2^128⌋`, not the
   characteristic. Determine whether the `PositiveJetCoverMca` profile can be regenerated for a
   smaller budget, and if so the floors it gives.
4. **List side.** Check whether the list floors (`FlagBls*`, `LowerRateExchange`) have the same
   field-generic error step and can be transferred the same way.

## Honesty

A bracket for an extension field is not a bracket for the prime fields; state the field class in
every headline. Label every claim Lean-proved, probe-backed or analysis only.
