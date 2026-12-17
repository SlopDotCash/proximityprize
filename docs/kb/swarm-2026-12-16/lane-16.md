# Lane 16 — Adversary lane: exact probes, upper endpoints, and refutation of the headline claims

Branch: `claude/pp1216-l16-adversary-exact-probes`. Report: `docs/kb/swarm-2026-12-16/reports/lane-16.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2611.39688 (cryptanalysis of permuted RS: exact agreement-count distributions);
2603.29942 (bit-sliced `F_p` arithmetic for minimum-distance computation); 2612.17488;
2611.32240. Plus the headline claims of lanes 01–04 (2609.05870, 2612.20746, 2610.38862,
2612.20259).

**Your job is to break things and to compute exactly.**

**Do:**
1. Ground truth for the headline claims. 2609.05870 asserts line-MCA error `n^{O_γ(1)}/q`
   up to capacity on arbitrary evaluation sets over prime fields; 2612.20746 asserts error
   `ℓL(δn+1)/p` for geometric progressions with primitive ratio. Compute the **exact**
   number of MCA-bad scalars for smooth RS on `μ_n` at small `n` (16, 32, 64 where feasible)
   at all four rates for radii from Johnson up to capacity, sweeping `p` across many primes
   with `n | p-1` up to large `p` (small-field discipline), using and extending the repo's
   exact tools (`scripts/probes/probe_syz53_p_scaling.py`,
   `probe_sixteen_list_thresholds.py`, the affine-pair-deletion and census probes, the
   rank criteria of `RankReview.lean`). Fit the growth in `n` at fixed relative radius:
   polynomial with what exponent? Does the bad count stay bounded as `p → ∞` at each
   radius below capacity? This directly tests the papers and estimates the true `C`.
2. Compare subgroup versus primitive-ratio geometric progression versus `0..n-1` versus
   random points at the same `(n, k, p)`. The difference isolates what smoothness costs.
3. Upper endpoints: use the exact agreement-count distribution method of 2611.39688 and
   fast distance/weight enumeration ideas of 2603.29942 to search for far words with more
   close codewords than the repo's current constructions, lowering an upper endpoint.
4. Any discrepancy between a paper's theorem and an exact count is a first-class result:
   minimize the counterexample, verify it independently (two implementations), and report.
5. Then creative adversarial constructions against the current lower endpoints.
