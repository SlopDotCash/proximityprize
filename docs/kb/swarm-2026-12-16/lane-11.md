# Lane 11 — Low moments, multiplicative chaos, better-than-square-root cancellation

Branch: `claude/pp1216-l11-low-moments-chaos`. Report: `docs/kb/swarm-2026-12-16/reports/lane-11.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2608.15807 (Harper-type better-than-square-root cancellation on
Piatetski-Shapiro sequences; multiplicative energy criterion); 2611.05492 (low moments of
extended Rademacher random multiplicative functions); 2609.15937 (low moments of Hecke
eigenvalue sums); 2508.18394 (exponential sums over primes are unbounded); 2611.18825
(ratios of L-functions).

**Target (C).** One equivalent form of the missing certificate is signed control of `K+1`
prefix deviations of `b·μ_n`, equivalently near-uniform small-difference pair statistics of
every dilate. The repo bounds high moments (Wick ladder); the wall is that high moments
cannot be controlled at depth `r ~ log p` by cardinalities.

**Do:**
1. Harper's method controls **low** moments (`E|S|^{2q}`, `q < 1`) through a multiplicative
   chaos / conditioning argument rather than high moments. Ask the inverse question for the
   Gauss-period family `{η_b}` of `μ_n`: can the max over `b` be controlled from low or
   fractional moments plus a structural (multiplicative-energy) input, bypassing the deep
   rung window? Work out what Markov/union over `(p-1)/n` dilates needs and whether any
   low-moment information helps a sup bound (a priori it does not — find out whether the
   *martingale/branching* structure along the 2-adic tower `μ_2 ⊂ … ⊂ μ_n` changes that).
2. The multiplicative-energy criterion of 2608.15807 decides between Gaussian and
   sub-Gaussian behaviour: evaluate that criterion for `μ_n` exactly and by probe.
3. Model: the tower gives `η` at level `2n` as a sum of two level-`n` periods (a branching
   random walk on the tree of cosets). Branching-random-walk maxima are sharply understood
   (Bramson correction). Derive the exact recursion for Gauss periods along the tower and
   test numerically (with `p`-sweep) whether the BRW heuristic predicts the max; then try to
   prove a one-sided barrier estimate.
4. Then creative alternatives from probabilistic number theory.
