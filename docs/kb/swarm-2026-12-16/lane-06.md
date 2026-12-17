# Lane 06 — Deep holes, covering radius, worst-case OPI, additive interpolation certificates

Branch: `claude/pp1216-l06-deep-holes-certificates`. Report: `docs/kb/swarm-2026-12-16/reports/lane-06.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2610.31460 (deep holes of RS/PRS, classification via annihilating binary forms
and apolarity, `n ≥ q/2`-type ranges); 2610.16643 (hyperderivative RS, NRT metric, deep
holes via MDS-extension and polynomial-remainder criteria); 2604.09533 (worst-case OPI
beats the semicircle law, via local leakage resilience); 2612.20690 and 2612.22617 (Hu:
additive/linearized certificates for multiplicity interpolation with affine-subspace
lists; least multiplicity is a power of `p`); 2610.34377 (repair extension degrees).

**Do:**
1. Deep holes are the radius-extreme words; the repo's upper endpoints come from far words
   with many close codewords. Use the apolar/annihilating-form machinery of 2610.31460
   (the repo already has `apolar-degree-one.md`) to push the half-rate "single zero of the
   syndrome section" argument to the outstanding predecessor case at `2^30`
   (`full-prize-review.md`: "the analogous section has no zero in the outstanding
   predecessor case"). That is a concrete open item.
2. Hyperderivative RS under NRT is the natural home of the repo's Taylor/jet equations.
   Check whether the NRT covering-radius theorem gives an exact statement for the
   prolonged-jet systems (`mca-prolonged-jets.md`, `mca-thirds*.md`).
3. OPI: lists `S_i` with `|S_i| = ρp` and a polynomial meeting many — this is list recovery
   / agreement with structured lists. The leakage-resilience argument is a Fourier-analytic
   existence proof beyond the semicircle (Johnson-like) law: extract it and test it as an
   **upper-endpoint** construction for MCA/list size at prize rates.
4. Hu's certificates: restricting `Y`-exponents to `p`-powers is free below a threshold.
   Over prime fields `F_p` with `p ≈ 2^256` this is extreme sparsity. Test whether an
   analogous sparsity reduction holds for the repo's interpolation systems and what it
   does to the counting.
5. Then creative alternatives on certificates beyond Johnson.
