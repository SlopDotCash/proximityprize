# Swarm lane 03 (transfer-overdetermined): running log

Lane goal: split pencils with three completely split fibres on `mu_n` in `F_p` (Step D of
[grand-challenge-theory.md](grand-challenge-theory.md), no-go map S2). Use the number of independent
conditions, not norm size. Evidence labels: [L] Lean, [P] written proof, [C] exact computation,
[H] heuristic. Nothing in this log proves a prize statement or moves a benchmark endpoint.

Probes: `scripts/probes/transfer_overdetermined/`. Result note:
[split-pencil-accident-census.md](split-pencil-accident-census.md).

## State (2026-12-17)

| Item | Status | Evidence |
|---|---|---|
| "All primes at once": complete list of primes with an accident, from characteristic-0 norms | method proved; run at `n = 16` (`d = 3, 4, 5`, all triples) and on the four reflection strata at `n = 32` | [P] lemma, [C] `allprimes.py`, `sym_allprimes.py`; matches per-prime censuses |
| Largest accident prime at `n = 16`, over all primes | 449 (`d = 3`), 337 (`d = 4`), 17 (`d = 5`) | [C] |
| Production shape `(32, 6)` (`d = n/4 - 2`), reflection strata, all primes | largest accident prime **9697** (previous record at this shape 1153); "`p > n^C` implies the char-0 classification" false for `C <= 2.65` | [C] + `verify_certs.py` |
| Production shape `(32, 7)` (`d = n/4 - 1`), all symmetric strata, all primes | largest accident prime 353 (the known certificate) | [C] |
| Moebius maps preserving `mu_n` in `F_p` (`p = 1 mod n`, `n >= 3`) are dihedral | so the five strata (reflection fix/swap with `s = 0, 1`, half-turn swap) are all symmetric accidents; no `F_p`-only symmetries | [P] note section 4 |
| Tails of the complete strata lists vs. the stratified first moment | fitted `r = 2.0-2.1` as predicted; at most about one class predicted beyond each observed maximum; no excess tail | [C] `fit_strata.py` |
| Census strata at `(32, 5)`, complete below `10^5` | largest accident prime: generic (4 conditions) 1697, equal products (3) 4801, reflection (2) 9697 | [C] `strata_max.py` |
| One-condition strata | `(32, 4)` reflection fixing all fibres: accidents up to 2,289,697, set by norm size | [C] |
| Characteristic-0 near-pencils (R exactly constant on `d - k` points) | `(32, 6)`: none of defect 1; defect 2 complete over all primes, largest 2657. `(32, 5)`: defect 1 largest 257, defect 2 largest 449 | [C] `nearpencil.c`, `np_primes.py` |
| `(32, 6)` census complete below 20,000 | generic accidents end at 449, Case II at 353; every accident above 449 has a reflection symmetry (largest 9697) | [C] |
| `(32, 3)`, all triples, all primes | largest accident prime 753,793 (2 conditions) | [C] `allprimes.py` |
| `(32, 7)` near-pencils | none of defect 1 or 2 exist in characteristic 0 | [C] |
| "One real line" lemma: for non-antipodal `(B, C)`, every multiplicative relation among the values of `R` on one parity class has `beta(c)` on one real line in each embedding; hence all coincidence pairs in a parity class share one sum `a + b mod n` | proved; checked numerically (208 relations) and the corollary on 270 classes | [P] + [C] `line_lemma_check.py`, `chord_check.py` |
| Causes of rank deficiency among accidents | reflection, value coincidence, or product coincidence `R(a)R(b) = R(c)R(e)`; at `(32, 6)` (census to 15,000) non-symmetric accidents end at 449 | [C] `rank_mech.py` |
| Coincidences absorb at most 3/4 of the conditions unless `B, C` are antipodal on a parity class | corollary of the in-tree three-centre lemma; no violations in any class found | [P] + [C] `np_check.py` |
| `(32, 5)` reflection stratum, all primes | largest 9697 (previous `(32, 5)` record 4801, generic) | [C] |
| Tail of accidents | comes from the strata with fewest conditions (reflections: about `(d-1)/2`) | [C] + [H] |
| Obstruction group `Q(T)` | 78% of `(32, 5)` accident classes have `Q = Z/32 + Z/(p-1)` exactly; no finite-`Q` class is a pencil at two rational primes | [C] `qtype.py`, `multi.py` |
| Direction (c): move an unramified pencil to large `e_inf` | closed, short proof | [P] note section 4 |

Finished: `(32, 5)` census below `10^5`, `(32, 6)` below 20,000, all symmetric strata at
`(32, 4..9)`, all-primes at `(16, 3..5)` and `(32, 3)`, near-pencils at `(32, 5..7)`.
Still running when this lane stopped (bx_9d85bjh5, `~/l3`, deleted with the box): `penum` census
at `(32, 7)` to 5000, `(32, 8)` to 2500, `(32, 4)` to `2 * 10^5` (`census_job.log`, raw files
`raw/`); defect-1 near-pencils at `(32, 8)` (`npjob.log`). Rerun with `census_job.sh` and
`nearpencil.c` if needed.

## What died and why (do not repeat)

- Direction (c), Lagrange weights with large `e_inf`: `e_0`, `e_inf` are source ramification
  indices; target Moebius maps and the choice of fibre pair do not change them, maps preserving
  `mu_n` only move them to other points whose index is at most 2 for simply branched accidents,
  and pulling back by `x^k` only reproduces the `j = 1` identity.
- "Multiplicative rank of the relation lattice is the condition count": not exactly. Equal fibre
  products (Case II) remove an *additive* condition that the rank does not see (`(32, 5, 4801)`
  has full rank and is Case II).
- "Accidents at large `p` share a relation": the `(32, 5)` and `(32, 6)` accidents at the same
  prime above 9697 have different relation spaces; the clustering at 9697 is one Galois class per
  degree.

## Live / next (updated)

- The open stratum at production: triples whose relation lattice has small rank without a
  Moebius symmetry. At `n = 32` the only such mechanisms seen are value coincidences and product
  coincidences `R(a)R(b) = R(c)R(e)`. The line lemma (note section 3c) forces all relations on a
  parity class to have `beta(c)` on one real line, but the target space has dimension `n/8`, so
  it does not bound the rank alone. Next: combine the line lemma over both parity classes and
  over the three fibres (the line is fixed by `F`, i.e. by `B, C`), or prove that a relation
  lattice of rank deficiency `> c n` forces `F` to be real up to a unit (the reflection case).

## Live / next (first pass)

- Finish the `n = 32` tables (`d = 7, 8`, generic census bounds) and fit
  `p_max(n, d)` per stratum against `(N_s n/2)^{1/r_s}`.
- The only strata that could feed a large-`p` tail at production are those with few conditions
  relative to their size. A characteristic-0 classification of triples whose relation lattice has
  small rank (or with additive degeneracies) is a well-posed characteristic-0 problem; it would
  turn the transfer heuristic into "only generic strata remain", still not a proof.
