# Lane 30 — Formalise steps 1b and 1e of the shortened-jet MCA chain

Branch: `claude/pp1216-l30-monomial-region-embedding` (based on `origin/main`)

## Why this lane exists

Lane 27 proved the first swarm production floor (`S16L27PinnedMcaProduction.production`, MCA,
every prime `P_BLS ≤ p < 2^256`): 335,774,477 / 577,781,692 / 740,321,721 / 848,883,043 safe
errors, by formalising step 1c (shortened Taylor cut) of the written chain in
`docs/research/proximity-gap/sponsor-mca-interpolation-progress.md`. The same note's headline is
340,291,878 / 583,491,433 / 745,437,551 / 852,680,510 — 3.8M–5.7M errors higher — and needs two
further steps (lane 27's report, Task 1 table):

- **1b** (§2): the affine monomial embedding of `(Z, U_0, U_1, U_2)` by the index-capped region
  `B = {0 ≤ c ≤ H, b_i ≥ 0, Σb_i ≤ v, b_1 + 2b_2 ≤ q}`, whose projective closure has degree at
  most `D_* = 3Hq²(2v−q)`, with the derivative recursion `M_{l+1} = S·T(M_l) − (2l−1)·M_l·T(S)`
  keeping embedding degree `≤ 2l−1`. The library has the bidegree case
  (`affineDegree_comap_bidegreeMap_span_singleton_le`) and capped-bidegree mixed volumes, not this
  region.
- **1e** (§6): several profiles, gcd and residual intersection.

Lane 27 is still running (stacking its 1c price on newer `ShapedCubicMca` profiles); do not edit
its files.

## Tasks

1. Read §§1–6 of the note and the Lean counterparts lane 27 used (`LocalIncidence`,
   `PinnedLocalTests`, `CubicParentMca`, `CubicParentSlots`, `SeparantChain`, `ClassCapMixedChain`,
   and lane 27's `_S16L27PinnedMca*` files). Map exactly which statement 1b needs downstream: very
   likely not general projective Bézout but an affine incidence count of the form already used for
   the bidegree map, with the degree replaced by a lattice-point count of `lB`. Prove that
   specialised statement.
2. Formalise 1e on top of it, or report precisely why it needs more.
3. End in a production theorem of the same shape as lane 27's, at whatever floors the kernel
   accepts, every numeric hypothesis decided in Lean. If only 1b lands, say what floor 1b + 1c
   alone gives (probe first).

## Honesty

Floors only; no cell closes. If a written step is wrong, the counterexample is the result. Label
every claim Lean-proved, probe-backed or analysis only.
