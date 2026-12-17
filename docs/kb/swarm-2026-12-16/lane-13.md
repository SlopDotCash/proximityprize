# Lane 13 — Algebraic geometry: Nagata-type multiplicity bounds, Gröbner specialization, curves

Branch: `claude/pp1216-l13-curves-groebner-multiplicity`. Report: `docs/kb/swarm-2026-12-16/reports/lane-13.md`.
Read `docs/kb/swarm-2026-12-16/README.md` first; its rules bind this lane.

**Papers:** 2612.18883 (elementary proof of Nagata's inequality `Σ mult_{P_i}(f) < d√r` at
generic points, all characteristics); 2611.39419 (specialization of Gröbner bases, a
criterion for the Moreno-Socías conjecture); 2609.19546 (new maximal curves); 2610.13279
(Artin–Schreier curves of prescribed `p`-rank); 2405.12020; 2612.19804.

**Do:**
1. Nagata. Guruswami–Sudan interpolation is exactly a multiplicity problem: a curve of
   weighted degree `d` through points with multiplicities. Johnson's radius is the
   `d√r`-type threshold. Nagata's inequality says generic points cannot beat it; beyond
   Johnson one needs **special position** — and the points `(x, f(x))`, `x ∈ μ_n`, are
   special. Use the elementary proof (it works in characteristic `p`) to obtain an
   *upper bound on multiplicity sums at the specific non-generic point sets of the MCA
   problem*, or to characterize which received words admit beyond-Johnson interpolants.
   Target: a statement feeding the repo's "above-Johnson incidence input"
   (`_S2PuncturedJohnsonDischarge.lean` discharges the within-Johnson side only).
2. Gröbner specialization. The repo's F1 face is Hilbert–Burch near-balance `ι ≤ 1` for the
   syzygy module of the witness-support family, proved generically (μ-basis column
   SYZ61→SYZ65) and open at the specialization to `μ_n`. 2611.39419 gives a criterion for
   when leading monomials of the generic Gröbner basis survive a single specialization.
   Apply it: is the specialization to `μ_n` (or to roots of `x^n - 1`) "safe" for the
   degrees that matter? Read `docs/kb/deltastar-466-one-question-map-2026-07-11.md` and the
   SYZ54/SYZ67 addenda first; the parity-corrected target is `δ₂-δ₁ ≤ 2` (even total
   degree) / `∈ {1,3}` (odd).
3. Curves: an AG reformulation where the bad set is the rational points of a curve whose
   genus is controlled (Weil gives `O(g√p)`), maximal curves as extremal cases, `p`-rank
   constraints. Only pursue with explicit genus bookkeeping at prize shape.
4. Then creative alternatives from algebraic geometry (Seshadri constants, Waldschmidt
   constants of the specific point configurations, tropical/degeneration arguments).
