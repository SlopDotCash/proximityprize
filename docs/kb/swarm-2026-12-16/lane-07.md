# Lane 07 — Stepanov's method and sum-product incidence bounds for multiplicative subgroups

Branch: `claude/pp1216-l07-stepanov-sum-product`. Report: `docs/kb/swarm-2026-12-16/reports/lane-07.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2611.28533 (Cochrane–Cochrane–Spencer: `|A+A| ≥ |A|^{3/2}/8` for subgroups
`|A| < q^{2/3}` uniformly in arbitrary finite fields via Stepanov; no exponent above 5/3
uniformly in `F_q`); 2611.24034 (`|AA+A| ≫ N^{129/85}` for `N ≤ p^{1/2}`); 2611.26661
(Möbius expansion, pointwise energy transfer, `|A+λA^{-1}| ≫ N^{10/9}`); 2609.05652 (value
sets via incidences and arithmetic projections, Katz–Tao exponent).

**Target (C).** The decoder ladder is discharged through depth four using G103F Stepanov
(`_FBDepthFourSectorDischarge.lean`); **depth five is the first open sector**, and G102
proves it is out of reach of every (cardinality, pair-sum concentration) input. Production
shape: `n = 2^30`, `p ≈ 2^158…2^256`, so `|μ_n| = p^{θ}` with `θ` between about 0.12 and
0.19 — a *thin* subgroup, far below `p^{1/2}`.

**Do:**
1. Read `docs/kb/deltastar-fable-depth4-decoder-2026-09-06.md` and the G102/G103F files.
   Determine exactly which quantity a depth-five discharge needs (a signed or
   relation-weighted mass, not a cardinality).
2. From 2611.28533 take the way Stepanov is run uniformly (auxiliary polynomial design);
   from 2611.26661 the *pointwise* energy transfer (pointwise, not averaged, is what the
   wall needs); from 2611.24034 the incidence input for `N ≤ p^{1/2}`. For each, compute
   the exponent it gives at prize thinness and compare with the depth-five budget. Probe
   numerically first (exact energies of `μ_n` for small `n`, `p`-sweep).
3. If a bound clears depth five, formalize it; if not, record the exact exponent deficit as
   a no-go with the calculation.
4. Then creative alternatives: Stepanov with multiplicities adapted to the smooth (2-power)
   tower `μ_2 ⊂ μ_4 ⊂ … ⊂ μ_n`, which generic-subgroup arguments never use.
