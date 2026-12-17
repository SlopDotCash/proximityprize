# Circle-walk probes (lane 08, fewhead-cells)

Exact tools for the circle-walk condition of
[`fewhead-circle-walk.md`](../../../docs/research/proximity-gap/fewhead-circle-walk.md): a
necessary condition, over the complex numbers, for disjoint exponent sets `A, B, C` of `mu_n`
(`n = 2^nu`) to be the grid parts of the fibres over `0, oo, 1` of a rational map of degree `m`.
Labels in strings: `A` (value 0, zeros of `P`), `C` (value 1, zeros of `P - Q`), `B` (value
infinity, zeros of `Q`), `.` unused; position `j` is the exponent of `zeta_n^j`.

| File | Purpose |
|---|---|
| `cw_cnf.py` | Builds the walk automaton (`build_nfa`), a forward-run CNF encoding, and `check_labelling` (runs the automaton on every unit word of one labelling). `--check STRING` tests one labelling. |
| `cw_dfa.py` | Determinised, minimised automaton with exactly-one state variables (the fast encoding). `--enum` enumerates walk-feasible labellings, decides each by rank modulo `p = 2013265921`, and blocks every labelling agreeing on a full-rank row basis together with all affine images. |
| `cw_enum.py` | Rank test helpers (`nullity_mod_p`, `orbit`, `prim_root`) and the older single-labelling enumerator. |
| `circwalk2.py` | Independent depth-first implementation of the walk test; `circwalk2.py n m trials seed` cross-checks it against `check_labelling` on random and periodic labellings. |
| `test_known.py` | Every configuration known to exist over C must pass, under all six assignments of fibres to values. |
| `twist.py`, `cw_cegar.py` | The twist inequality of the cubic-benefit survey (4.2) and a lazy combination with the walk CNF. |
| `cw_rmax.py` | Largest `r = |A|+|B|+|C|` admitted by the walk condition at given `(n, m)`. |
| `certify.sh` | Writes DIMACS, runs CaDiCaL with a DRAT proof, and checks it with drat-trim. |

Requirements: Python 3 with `python-sat` (pysat); for certificates the `cadical` binary and
`drat-trim` (https://github.com/marijnheule/drat-trim).

Reproduction of the validation:

```
python3 test_known.py                       # all known configurations pass
python3 circwalk2.py 16 4 3000 11           # the two implementations agree
python3 cw_rmax.py 16 4 5 6 7               # walk-only maxima on mu_16 (not sharp above n/4)
python3 cw_dfa.py 16 3 3 3 3 --s 0 --enum   # 10 walk-feasible orbits, 4 with a kernel (the cubic)
python3 cw_dfa.py 16 5 5 5 4 --s 0 --enum   # 25 walk-feasible orbits, none with a kernel
```
