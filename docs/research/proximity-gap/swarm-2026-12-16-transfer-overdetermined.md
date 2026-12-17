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
| `(32, 5)` reflection stratum, all primes | largest 9697 (previous `(32, 5)` record 4801, generic) | [C] |
| Tail of accidents | comes from the strata with fewest conditions (reflections: about `(d-1)/2`) | [C] + [H] |
| Obstruction group `Q(T)` | 78% of `(32, 5)` accident classes have `Q = Z/32 + Z/(p-1)` exactly; no finite-`Q` class is a pencil at two rational primes | [C] `qtype.py`, `multi.py` |
| Direction (c): move an unramified pencil to large `e_inf` | closed, short proof | [P] note section 4 |

Running on the box (bx_9d85bjh5, `~/l3`): per-prime `penum` census at `n = 32`
(`d = 5` to `10^5`, `d = 6` to `2 * 10^4`, `d = 7` to 5000, `d = 8` to 2500, `d = 4` to
`2 * 10^5`; log `~/l3/census_job.log`); all-primes run at `(32, 3)` (`~/l3/ap_32_3.out`);
reflection strata at `(32, 7..9)` and `(32, 4)` (`~/l3/symjob.log`).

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

## Live / next

- Finish the `n = 32` tables (`d = 7, 8`, generic census bounds) and fit
  `p_max(n, d)` per stratum against `(N_s n/2)^{1/r_s}`.
- The only strata that could feed a large-`p` tail at production are those with few conditions
  relative to their size. A characteristic-0 classification of triples whose relation lattice has
  small rank (or with additive degeneracies) is a well-posed characteristic-0 problem; it would
  turn the transfer heuristic into "only generic strata remain", still not a proof.
