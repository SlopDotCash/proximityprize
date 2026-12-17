# Lane 09 — Paley graphs: optimal eigenfunctions, Fourier bases, association schemes

Branch: `claude/pp1216-l09-paley-graphs`. Report: `docs/kb/swarm-2026-12-16/reports/lane-09.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2611.25727 (Fourier bases on `F_{q²}^×` from multiplicative translates of the
minimum-support optimal eigenfunction of `P(q²)` — supported on the norm-one subgroup with
±1 on the cosets of its index-two subgroup); 2609.32077 (strongly regular graphs,
characteristic/chromatic polynomials of Paley graphs as two-level polynomials); 2611.30231
(Jordan schemes from Singer difference sets and Paley graphs); 2612.06772 (Lin–Lu–Yau
curvature closed formulas).

**Target (C)** and the generalized Paley problem (clique/independence numbers and
character sums over subgroups, i.e. generalized Paley graphs `Cay(F_p, μ_n)`).

**Do:**
1. Read the `paley-*.md` notes in `docs/research/proximity-gap/` and the Paley sections of
   `AGENTS.md` and `docs/wiki/deltastar-programme.md` to pin the exact open statement.
2. 2611.25727: a basis of functions on `F_{q²}^×` built from translates of a function
   supported on a **subgroup of order `q+1`** — a thin-subgroup-adapted Fourier basis. The
   repo's wall is the absence of a non-Fourier certificate for `μ_n`. Work out the analogue
   for `μ_n ⊂ F_p^×` (and for `F_{p²}` where the norm-one group contains `μ_n` when
   `n | p+1`): does expanding the indicator of a dilate of `μ_n` in such a basis give a
   positive-definite or sparse representation of the orbit-class mass profile? Probe exactly.
3. Generalized Paley graph `Cay(F_p, μ_n)`: eigenvalues are Gauss periods; clique number
   bounds (Hanson–Petridis, Yip) use Stepanov and binomial coefficients mod `p`. Check
   which of these are already in-repo, and whether the Hanson–Petridis polynomial method
   gives the signed cross-arc control when applied to *pairs* of dilates.
4. Association-scheme view (2611.30231, 2609.32077): the cyclotomic scheme of `μ_n` and its
   Krein/absolute bounds, Delsarte LP for the relevant configuration. Try the LP numerically
   for small cases with `p`-sweep.
5. Then creative alternatives on the Paley face. A proved improvement of a generalized
   Paley clique bound is a result in its own right: formalize it.
