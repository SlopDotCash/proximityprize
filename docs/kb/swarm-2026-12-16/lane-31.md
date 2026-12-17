# Lane 31 — Region embedding and large profiles on the list side

Branch: `claude/pp1216-l31-list-region-profiles` (based on the integration branch)

## Why this lane exists

Lanes 27 and 30 raised the Lean MCA floors of the BLS cell by 2.5M–3.8M errors
(`S16L30LargeProduction.production`: 338,165,785 / 580,540,356 / 742,834,877 / 850,690,764) with
two tools: the index-capped monomial-region embedding (step 1b, `_S16L30RegionExponents`,
`affineDegree_comap_region_le`) and large interpolation profiles certified by chunked
`decide +kernel` tables (`_S16L30Large*`). The Lean **list** floors on `main` are the
`PinnedBls{Half,Quarter,Eighth,Sixteenth}.bracket` theorems: 347,262,784 (or `adaptiveFloor p`) /
594,075,857 / 756,446,319 / 862,745,374, built on `PinnedLocalTests`, `PinnedCappedList` and the
`PinnedProfile*` certificates. The written list floors are 351,445,312 / 599,662,225 / 763,069,706
/ 869,444,372 (lane 19), so the Lean list brackets are 4.2M–6.7M below them.

## Tasks

1. Read the list chain (`PinnedBls*`, `PinnedCappedList`, `PinnedLocalTests`, `PinnedProfile*`)
   and decide whether it charges its stages with the bidegree embedding; if so, the region
   embedding of lane 30 applies as in step 1b of the MCA chain. Probe (exact integers) what the
   region price and lane 30's large-profile generator give for the four list floors.
2. If the probe gains at some rate, certify the profiles (chunked tables, under ~12 GB per
   declaration) and prove a production theorem of the same shape as `PinnedBlsSixteenth.bracket`
   (`listAnswer`, every width, every prime `P_BLS ≤ p < 2^256`) at the floors the kernel accepts.
   Do one rate end to end first, the cheapest.
3. If the list chain has no analogue of the step (e.g. its bottleneck is elsewhere), say exactly
   where it binds and stop.

Lane 30 is working on MCA step 1d on another box; do not edit `_S16L30*` files (import them).

## Honesty

Floors only; no cell closes. Label every claim Lean-proved, probe-backed or analysis only.
