# Lane 05 regular-stage — swarm log (2026-12-16 run)

Goal: a list technique whose cost does **not** grow like `(2kj)^r` (the
hidden-derivative Bezout factor that caps the sponsor rate-1/2 list floor at
`0.3207 n` against the ceiling `0.4883 n`); higher-order MDS / GM-MDS on `mu_n`.

Evidence classes: [L] Lean, [P] written proof, [C] exact computation, [H] heuristic.

## Live / done this run

- **[C/P] Arc folding + subspace-design + linear-size-field RS do NOT reach the
  prize subgroup.** Resolved the lane's arc-folding seed and the triage of
  arXiv:2612.20746 (Yuan-Zhu). All of Yuan-Zhu Thm 1.1/1.3, AGG26b, and
  Guruswami-Wang folded RS rest on a root-equidistribution step
  `sum_i min{r, ord_{x_i} F} <= n D/p + o(n)` for the subspace-design minor `F`,
  proved by spreading roots over the full orbit of a **primitive** ratio. For
  `E = mu_n` (single coset, ratio `g` of order exactly `n`) both the dilation
  hypothesis (`|mu_n*S| = 30n`, not `<= 2n`) and the root bound (violated by the
  factor `p/n`, since a divisor of `X^n-1` has all roots in `mu_n`) fail. No
  hybrid beats order three: the advantage is on arc-aligned errors, the binding
  attacks are coset-aligned (J6). Note
  [`arc-folding-subgroup.md`](arc-folding-subgroup.md); probe
  [`scripts/probes/regular_stage/arc_equidistribution.py`](../../../scripts/probes/regular_stage/arc_equidistribution.py)
  (`--cases` PASS, exit 0).

- **[C] Unified H1 with the arc defect.** The in-tree HOMDS certificate
  `det(zeta^{beta_j i})` (H1, `HOMDSSmoothObstruction`) vanishes iff the
  beta-numbers collide mod n (n-core nonempty) — the same coset/`x^n=1` condition
  that concentrates roots of a divisor of `X^n-1` in `mu_n`. Probe Part (C) checks
  it exactly: capacity rectangle `a^{n/2}` has nonempty n-core (corank `n/2-1` at
  `n=16`), generic staircase is distinct mod n. So the generic HOMDS route is dead
  (`mu_n` MDS(L) needs field `n^{Theta(n)}`, H2 / MDS(3) lower bound) and the list
  is governed by counting n-core-nonempty configs with per-stage cost = corank, not
  `(2kj)^r`.

- **[C/P] Target D05 REFUTED (this run, 2026-12-17).** The coset dichotomy for
  the subspace-design minor on `mu_n`, proposed last run as the next step, is
  false. Instantiating the in-tree over-budget list construction
  (`list-volume-obstruction.md` Sec. 1: all `(k+1)`-subsets of `mu_n` with a fixed
  `e_1`) exactly on `mu_n` and verifying end to end (actual received word +
  codewords, agreement checked): the largest beyond-Johnson closed-ball list has
  **non-coset** agreement sets, robustly across a prime sweep to saturation
  (`n=16`: `L=35 >> 16`, all non-coset, up to `p=61441`; `n=32`: `L=574`; `n=64`:
  `L=504`). Refutes D05(ii) literally. The rectangle `n`-core (`RectNCore`) is
  nonempty for every such list yet does not imply coset agreement sets, so
  D05(ii)'s "equivalently" is false (R2); the lists are `L >> n` and
  super-polynomial, beyond any single `n x n` GM-MDS / `n`-core shape, so D05(i)
  fails too (R3). Both horns fail. Note
  [`d05-coset-dichotomy-refuted.md`](d05-coset-dichotomy-refuted.md); probe
  [`scripts/probes/regular_stage/d05_coset_dichotomy.py`](../../../scripts/probes/regular_stage/d05_coset_dichotomy.py)
  (`--cases` PASS). The real regular-stage quantity is the open `F_p` codeword-list
  bound `SubJohnsonListBound`'s `L`; the `n`-core enumeration counts supports, not
  that list. The extremal over-budget list is quantified exactly: at the capacity radius (agreement `k+1`, rate 1/2) the saturated worst-case structured list on `mu_n` has size exactly `C(n/2-1, n/4)` (exponential), driven by the antipodal relation `w^{n/2}=-1`, and is non-coset by a parity argument — probe `scripts/probes/regular_stage/capacity_spike.py`. This is at radius ~1/2 (capacity), far above the ~0.32 floor, so it does not move the floor; it refines the in-tree "spike approx generic/random" observation (mu_n is exponentially larger, an exact non-genericity witness).

- **[open] Target D05** (most promising next step): the coset dichotomy for the
  Yuan-Zhu subspace-design minor `F` of an over-budget list on `mu_n` — either
  `sum_i min{r,ord} <= C D log_p n` (poly-log loss, feeds a list bound `n^{O(1)}`
  at the sponsor gap, cost `D*polylog` per stage, not `(2kj)^r`) **or** the
  agreement sets are unions of cosets of `mu_D` (counted by the Section-4 quotient
  formulas, bounded by the ceiling). This is seed (a) expressed through the minor,
  with H2's corank formula as the rigidity input. Exact test designed in the note.

## Reading digested

- grand-challenge-theory sections 3 (sponsor bracket), 4 (attack side), 5.1
  ((2kj)^r cap), 6, 8 (regular-stage ask). fourth-order-list-bounds (the
  `(1+2k(j-1))^r ~ (2kj)^r` stage charge; order 4 never fits `2^128`). secant-rank
  (seed c, lanes 01/10). no-go map sections 3.9 (H1-H4 HOMDS), 6.1(3), 8 (filter).
- Papers (box `~/papers`): 2612.20746 Yuan-Zhu (above). 2612.07795 Feneux-Neri-
  Santonastaso MDS(3): confirms the HOMDS framework and that even MDS(3) at dim 3
  needs `q >= n^2 - 7n + 11`; generic HOMDS at dim `n/2` needs `q = n^{Theta(n)}`
  (matches H2), far beyond `q < 2^256 = n^{~8.5}` — the generic route is dead, only
  the coset-failure dichotomy survives. 2609.05870 Jeronimo already covered by the
  existing note `higher-order-field-budgets.md` (poly list `n^{O_eps(1)}` for
  `p >= n`, but exception fraction not `2^-128`).

## Refuted / abandoned

- Generic higher-order MDS (mu_n is MDS(L)): dead — field needs `n^{Theta(n)}`
  (H2, MDS(3) paper lower bound). Only coset-failure counting can survive.
- Yuan-Zhu / AGG26b / GW folded RS applied directly to `mu_n`: refuted [C], above.
- Arc-folding+pruning hybrid beating order three: refuted [P] by alignment
  mismatch + J6.

## Jobs running on box

- none persistent. Probe runs in <1s.
