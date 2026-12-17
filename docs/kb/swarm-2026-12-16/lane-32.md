# Lane 32 — §6 covers and step 1e of the shortened-jet MCA chain

Branch: `claude/pp1216-l32-mca-covers-1e`, based on lane 30's tip (f7b622d93b, itself based on
`origin/main`).

## Why this lane exists

Lane 30 formalised steps 1b, 1c and 1d of the written chain in
`docs/research/proximity-gap/sponsor-mca-interpolation-progress.md`. Its production theorem
`S16L30OneCubicProduction.production` gives 339,297,731 / 582,159,338 / 744,433,326 / 852,074,255
safe errors (MCA, every prime `P_BLS ≤ p < 2^256`, every smooth length-`2^30` domain). The note's
headline, 340,291,878 / 583,491,433 / 745,437,551 / 852,680,510, also needs the §6 covers and
step 1e. Lane 30's report (`reports/lane-30.md`, fourth pass) says 1d is now tight in its own
terms, so the remaining gain is on the interpolation side.

## Tasks

1. **§6 rank bounds.** Formalise the block cover and quadratic-kernel rank bounds of §6
   (lane 30 called them `split_rank` and `conic_kernel`) as Lean statements, certified with the
   same chunked `decide +kernel` enumeration lane 30 used. Probe first: report the floor each
   rate would get from the covers alone before spending kernel time.
2. **Step 1e.** Several interpolants, gcd and coprime combination, on top of `top_card_le` and
   the two-cut degree input `sum_affineDegree_twoCut_region_le`. It needs the §6 second profiles
   (`W + m` up to 430, depth-nine `balanced`, as in lane 30's `slots9`).
3. End in a production theorem of the same shape as lane 30's, at whatever floors the kernel
   accepts, with every numeric hypothesis decided in Lean. Certify a rate only if it gains over
   `S16L30OneCubicProduction.safe`; do one rate first.

Do not edit lane 30's `_S16L30*` files; add new leaf files `_S16L32*`. Keep each file's kernel
check under about 10 GB.

## Honesty

Floors only; no cell closes. If a written step is wrong, the counterexample is the result.
Label every claim Lean-proved, probe-backed or analysis only.
