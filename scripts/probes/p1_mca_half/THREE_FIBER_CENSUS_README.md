# Three-fibre pencil census (half-rate MCA first-count object)

These probes census the critical finite-field object of the P1 rate-1/2 MCA cell: a
**three-full-fibre pencil of fibre size `m = n/4 - 1`** on `μ_n ⊂ F_p` — three pairwise-disjoint
`m`-subsets `Z, P, V` whose monic degree-`m` locators are collinear (three complete fibres of one
degree-`m` rational map lie in `μ_n`). Over `C` this exists iff the odd part of `m` is `1` or `3`;
the punctured four-word list at `268,435,457` would need the `n = 2^30`, `m = 2^28-1` case, which
is char-0 impossible, so only a **sporadic finite-field** pencil could realise failure at `P1`.

See [../../../docs/research/proximity-gap/half-three-fiber-sporadic-census.md](../../../docs/research/proximity-gap/half-three-fiber-sporadic-census.md).

## Files

- `three_fiber_pencil_census.py` — self-contained (stdlib only), exact `F_p` arithmetic.
  - `three_fiber_pencil_census.py N M PMAX` — complete census for `n = N`, fibre size `M`, over
    all primes `p ≡ 1 (mod N)` up to `PMAX` (Plücker line-ids for `M = 3`, rank test otherwise).
  - `--verify N p  e... / e... / e...` — check one named `(p, Z, P, V)` triple is a pencil.
  - `--selftest` — n=16 (char-0 allowed) counts and the n=32 p=97 sporadic witness.
- `cbsearch_three_fiber.c` — the exhaustive `n = 32` engine (pigeonhole-pruned DFS, compile-time
  prime `P`). `gcc -O2 -o cb cbsearch_three_fiber.c`, then
  `./cb N M RMIN G REPFILE START END` finds degree-`≤M` pencils with coincidence score `≥ RMIN`;
  `N=32 M=7 RMIN=21` is the three-full-fibre case. `G` = a primitive `N`-th root mod `P`.
- `reps_subsets.c` — orbit representatives of `a`-subsets of `Z/n` under `i ↦ ti+b` (`t` odd),
  `gcc -O2 -o reps reps_subsets.c`, `./reps 32 7 > reps_32_7.txt` (6903 reps, the first-fibre set).
- `four_from_three.py` — groups three-fibre hit records by pencil line and reports any
  four-full-fibre pencils (the `M_31 = n-4` configuration).

## Result summary

`n = 16, m = 3`: pencils at every prime (expected, odd part 3). `n = 32, m = 7`: sporadic pencils
only at small primes (97: 162, 193: 2, 257: 2; none at the other tested primes up through ≈2³¹),
no four-fibre pencils — decaying as the `#triples / p^{m-1}` heuristic predicts.
