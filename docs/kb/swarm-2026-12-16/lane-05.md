# Lane 05 — Inverse theorems for Schur squares, higher-order MDS, non-GRS structure

Branch: `claude/pp1216-l05-inverse-theorems-mds`. Report: `docs/kb/swarm-2026-12-16/reports/lane-05.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2612.22790 (Couvreur–Tanısalı–Zémor: if `dim C² = 2 dim C` and `C²` is not MDS
with small distance, a puncturing of `C` is RS; if `C²` is MDS, `C` is elliptic AG or a
codimension-one subcode of RS); 2612.07795 (explicit MDS(3) RS, lower bound `q ≥ n²-7n+11`,
points in a 2-dim subspace); 2612.22235 (non-GRS MDS from modified RS matrices);
2611.30048, 2611.38114 (self-orthogonal MDS); 2611.34835 (structure recovery of linearized RS).

**Idea.** An over-budget MCA or list configuration beyond Johnson is a family of codewords /
witness supports with abnormally small "product" structure. Inverse theorems convert small
Schur-square dimension into rigid algebraic structure (RS on a subset, elliptic). The repo's
open faces — union-rank `hrank`, Hilbert–Burch near-balance `ι ≤ 1`, the above-Johnson
incidence input — are structure statements about exactly such families.

**Do:**
1. Formulate the Schur-square of the span of a bad list (or of the witness-support code)
   and compute `dim C²` on the repo's known extremal configurations (three-family
   constructions, the `F_41` `μ_20` middle-slot occupant, the breakdown curves). Is it at
   or near `2 dim C`? Probe exactly.
2. If yes: apply the inverse theorem to classify extremal configurations, and turn the
   classification into a count (target: an upper endpoint improvement or a proof that the
   current upper constructions are the only ones in a range).
3. Higher-order MDS: MDS(ℓ) is equivalent to optimal list decodability. Smooth RS is far
   from MDS(3); quantify the defect for `μ_n` (which concurrency patterns of secants occur)
   and relate to the first-failure radius. The `q ≥ n²-7n+11` bound argument is an
   upper-endpoint tool.
4. Use the Overbeck/shortening techniques of 2611.34835 only if they yield a rank identity
   on `μ_n`; otherwise record and move on.
5. Then creative alternatives: additive-combinatorics-style inverse theorems (Freiman,
   Balog–Szemerédi–Gowers analogues for codes) applied to bad lists.
