# Lane 24 — The unproved rigidity band: ternary vectors with consecutive vanishing power sums

Branch: `claude/pp1216-l24-rigidity-band`

## Why this lane exists

Two lanes working from different papers ended at the same coding-side open statement and
neither attacked it.

* Lane 08 (report §6): in the monomial-centre list problem of
  `docs/research/proximity-gap/low-degree-center-list-rigidity.md`, two agreement sets around a
  centre of low interpolation degree share `K` consecutive power sums, so the difference of their
  indicators is a ternary vector in the Construction-A lattice of a cyclic MDS code. The in-tree
  norm descent proves rigidity for `K/n ≥ 1/8` when `p > (2n)^4`; the norm inequality itself
  reaches `K/n > log₂(2n) / (2 log₂ p) ≈ 0.098`; counting predicts accidental solutions only
  below `K/n ≈ log₂ 3 / log₂ p ≈ 0.010`. **The band `0.010 < K/n < 0.098` is unproved.**
* Lane 17 (lead 1, files `_S16L17OddNewtonAccidentFree.lean`, probe
  `s16_l17_odd_window_census.py`): in the folded model, a weight-`σ` vector with entries in
  `{−2..2}` cannot vanish at `z` consecutive odd frequencies when `z ≥ σ/2` (Lean, any field of
  large enough characteristic). The first uncovered weight is `2z + 2`; the complete exception
  lists on `μ_64` are in the probe output, with Fermat-divisor primes and one unexplained prime
  (65456257 on `μ_128`).

This is a statement about the list-decoding target directly, not about Gauss periods.

## Tasks

1. **One statement.** Put the two formulations in a single precise form against the in-tree
   definitions: the object (ternary or `{−2..2}` vector, weight, which frequencies vanish, which
   field), what "rigid" means, and exactly which `(K/n, p)` region is proved, which is refuted by
   known accidents, and which is open. State what closing the band would give for the list
   brackets at rates 1/2, 1/4, 1/8, 1/16 — a number, or the reason there is none.
2. **Exact data in the band.** For `n = 64, 128, 256` and `p` swept well past the small-field
   regime, enumerate (or search by lattice reduction in the Construction-A lattice) the shortest
   ternary vectors with `K` consecutive vanishing power sums for `K/n` inside the band. Record
   the minimum weight as a function of `K/n` and `log p`, against the MDS bound `K + 1` and the
   counting heuristic. The question is whether the truth follows the counting threshold or the
   norm threshold.
3. **Attack.** The norm inequality loses because it uses only the size of the norm of one
   algebraic integer. Try what uses more: (a) several independent norms (the vector vanishes at
   `K` frequencies, giving `K` conjugate conditions — a determinant or resultant of several
   relations, as in lane 20's averaging mechanism but for a fixed prime); (b) the BCH / Roos /
   Hartmann–Tzeng family of bounds for cyclic codes, which use non-consecutive zero sets;
   (c) the 2-power tower: fold the vector to `μ_{n/2}` and use the lane-17 odd-window theorem as
   the base case of an induction; (d) a weight-sensitive bound (Mahler measure of a sparse
   polynomial instead of `(2n)^{n/2}`).
4. **Lean.** Formalise whatever extends the proved region, with the exact new region in the
   statement; or a kernel-checked counterexample inside the band if the data finds one.
5. **Verdict.** Say whether the band is narrowed, closed, or shown to contain accidents at
   production size, and what that does to the list-decoding brackets.

## Honesty

A rigidity statement for monomial centres is not a list bound for arbitrary words. State the
class of centres in every headline. Label every claim Lean-proved, probe-backed or analysis only.
