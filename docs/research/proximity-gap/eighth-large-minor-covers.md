# Sharp Face-Cost and Linear-Twist Obstructions for Large Eighth-Rate Projective Minor Covers

At `n = 2^{30}`, `k = 2^{27}`, `d = k - 1 = 134,217,727`, and `e = 5k = 671,088,640` (`0 \le s \le 4`), the written argument of [`eighth-quartet-minor-covers.md`](eighth-quartet-minor-covers.md) (whose counting, integer descent and finite list of degrees are checked in `EighthQuartetMinorCovers.lean`) constrained all non-dihedral proper rational right factors `f = g \circ \phi` of the projective triangle-minor map to 14 large pairs `(q, m)` (`a = d \bmod q \in \{1, 2, 3, 4\}`, `q m + 2a = 2d`, `q \ge 3,273,603 > 5s`), with `M = 2m` simple downstairs pair-zero fibers `Y` and total fiber-splitting defect `\Delta = 2mq - |\phi^{-1}(Y) \cap H| \le 18`.

This note sharpens those constraints using the Cramer factorization `V(X, Z) = L(X, Z) \cdot M'(X, Z) \cdot R(\phi(X, Z))` (`\deg L = k \le a`, `\deg M' = a' = a - k`, `M'(p) \ne 0` everywhere on `\mathbb{P}^1`) and the simple zero structure of `g = [f_0 : f_1 : f_2]` on `Y`.

Formalization: [`EighthLargeMinorCoverObstructions.lean`](../../../ArkLib/Research/ProximityGap/Frontier/EighthLargeMinorCoverObstructions.lean) · Independent verifier: [`probe_eighth_large_minor_covers.py`](../../../scripts/probes/probe_eighth_large_minor_covers.py)

## Verification status

The Lean module imports only `Mathlib.Tactic`. It defines no cover, matrix, curve or code, and none of its theorems mentions `ReedSolomon.code`, `epsMCA` or `mcaDeltaStar`. It is an arithmetic and finite-combinatorics certificate for the written argument in this note:

- `local_minor_cover_cost` and `global_large_minor_cover_bound` are inequalities between natural numbers. The order formula `8\ell + 4\mu + 2e` is a definition, and the degree sums `\sum \ell = k` and `\sum \mu = 2(a - k)`, the face total `\le 8d`, the incidence count, and the legality constraints of Section 1 are **hypotheses** of these theorems.
- `large_minor_cover_exclusions` is linear arithmetic from the resulting bound together with the hypothesis `k + 1 \le a`. `surviving_counts_by_slack` counts entries of a hard-coded list of 14 triples.
- `two_regular_fin4_is_four_cycle` and `multi_fresh_two_map_cap` are genuine but elementary combinatorial lemmas (a 2-regular graph on four vertices; a pigeonhole count).
- `m2_linear_twist_exclusion` and `m2_nondihedral_overlap_exclusion` are budget arithmetic. The bounds `|S_1| \le d + 10`, `|\mathrm{Bad}| \le 6`, the head mass `\le 3(5k + 1)`, the residual `\le 110,297`, the fibre bounds `r_A = r_B = 1`, and the exceptional-set bound `3,143,679` are hypotheses.

So every exclusion below is a statement of the form "if a cover satisfied the modelled constraints, the numbers would not fit". That an actual large minor cover of an over-budget quartet satisfies those constraints is the written geometric argument. No kernel-checked MCA bound changes: the second-prime rate-`1/8` first failing error count on the named subgroup is still only known to lie in `[671,088,640, 679,477,248]`.

## 1. Sharp Local and Global Face-Cost Law

Because `M = 2m` marked points `Y` already use all `4m` zeros of the four downstairs faces `\{f_0, f_1, f_2, f_3\}` simply (two faces vanish at each `y \in Y`, zero faces vanish off `Y`), at every point `p \in \mathbb{P}^1` with `\ell_p = \operatorname{ord}_p(L)` and `\mu_p = \operatorname{ord}_p(\det M')`:

- Total four-face order is `\mathrm{total}_p = 8\ell_p + 4\mu_p + (2 e_p \text{ if } \phi(p) \in Y)`.
- Because `M'(p) \ne 0` has `\dim \ker M'(p) \le 1`:
  - `\ell_p = 0 \implies w_p \le 3` (a 1-dimensional kernel cannot annihilate all three columns of `R(\phi(p))`),
  - `\ell_p = 0 \land \phi(p) \notin Y \implies w_p \le 2` (and `w_p = 2 \implies \mu_p \ge 1`),
  - `\ell_p = 0 \land \phi(p) \in Y \land w_p = 3 \implies \mu_p \ge 1`.

Taking the order formula and the legality constraints above as hypotheses, `local_minor_cover_cost` and `global_large_minor_cover_bound` prove the global inequality:
$$
2a - k + x_0 + \Delta + \sum_p \mathrm{extraDet}_p + 3 \sum_p (\ell_p - 1)_+ + \sum_{\ell_p \ge 1,\, \phi(p) \in Y} 1 \;\le\; s,
$$
where `\mathrm{extraDet}_p = \mu_p` off `H` and `(\mu_p - 1)_+` on `H`.

If `k = a` (`a' = 0`), then `M'` is a constant invertible `2 \times 2` matrix, so after stripping the degree-`a` common scalar locator `L` the primitive 6-tuple of head differences factors through `\phi` of degree `q \ge 3,273,603 \ge 3`. The written argument excludes this case by reduction to `CarbonMCAP2EighthCovers.no_cover_deg_ge_three`; that module is not imported here and the reduction is not formalized, so `k + 1 \le a` enters Lean as a hypothesis. Granting it, the arithmetic gives (`large_minor_cover_exclusions`, `surviving_counts_by_slack`):

| Profile `(1,1,1,s+1)` | Slack `s` | Surviving `(a, q, m)` from 14 | Max `\Delta` | Allowed `a' = a - k` |
|---|---:|---:|---:|---|
| `(1,1,1,1)` | `0` | **`0 / 14`** (all killed) | — | — |
| `(1,1,1,2)` | `1` | **`0 / 14`** (all killed) | — | — |
| `(1,1,1,3)` | `2` | `4 / 14` (`a = 1` only) | `0` | `a' = 1` (`k = 0`) |
| `(1,1,1,4)` | `3` | `7 / 14` (`a \in \{1, 2\}`) | `1` (`0` for `a = 2`) | `a' = 1` only |
| `(1,1,1,5)` | `4` | `11 / 14` (`a \in \{1, 2, 3\}`; **all 3 `a = 4` killed**) | `2` (`0` for `a = 3` and `a = 2, k = 0`) | `a' = 1` (or `a' = 2` at `a = 2, k = 0`) |

In particular, whenever `2a - k = s` (all `a = 3` covers, all `a = 2, s = 3` covers, `a = 2, k = 0, s = 4`, and all `a = 1, s = 2` covers), **`\Delta = 0`** (all `2m` fibers over `Y` split completely and unramified inside `H = \mu_{2^{30}}`), every root of `\det M'` is simple and lies in `H`, and every root of `L` is simple and lies in `H \setminus \phi^{-1}(Y)`.

## 2. Linear-Downstairs (`m = 2`, `t = 1`) Exclusions

When `m = 2` (`t = 1`, i.e., `q \in \{134217726, 134217725, 134217724\}`), each of the four faces `f_0, f_1, f_2, f_3` has degree `2`, so each head belongs to exactly two of the four coinciding pairs in `Y`. Because a nonzero linear vector `\widetilde{W}_i(y) - \widetilde{W}_j(y)` cannot vanish at two distinct points, the four coinciding pairs form a simple 2-regular graph on `4` vertices — uniquely a **4-cycle** (`two_regular_fin4_is_four_cycle`).

On that 4-cycle, the deficient head (requiring `q_{\mathrm{head}} = s + 1` fresh sites per bad scalar) has two adjacent edges whose downstairs difference directions are constant, so their upstairs direction maps `h_{30}, h_{32}` have degree `\le a'`. Outside `C_3` and at most `6` zeros of `L \det M'`, only the opposite vertex's singleton set `S_1` (`|S_1| \le d + 10`) uses the diagonal direction `h_{31}`:

- **`a' = 1`, `s \in \{3, 4\}` (`multi_fresh_two_map_cap`, `m2_linear_twist_exclusion`)**: `h_{30}, h_{32}` are injective (`r_A = r_B = 1`), forcing `(q_{\mathrm{head}} - 2)|M_3| \le |S_1| + 6` and capping total bad scalars (using `other \le 110,297` from `EighthCoreMultiplicityWindow.lean`) at **`2,080,485,091`** (`s = 3`, `66.99\text{M}` slack) and **`2,058,115,467`** (`s = 4`, `89.36\text{M}` slack). Within the written model this **eliminates `(134217724, 2)` across all `0 \le s \le 4`** with no further case split (`a = 3` forces `s = 4` and `a' = 1`); the exclusion still rests on the unformalized inputs listed under "Verification status".
- **Non-dihedral `m = 2` branches at `s = 2, a' = 1` and `s = 4, a' = 2` (`m2_nondihedral_overlap_exclusion`)**: whenever at most `3,143,679` labels (`MobiusSubgroupBound`) achieve `q_{\mathrm{head}} - 1` hits from `h_{30}, h_{32}` (covering every non-dihedral relative Möbius map at `s = 2` and every non-dihedral quadratic Sylvester involution at `s = 4, a' = 2`), `2(|M_3| - 3,143,679) \le |S_1| + 6` caps total bad scalars at **`2,083,628,770 < 2^{31}`** (`63.85\text{M}` slack).

## What this note does not exclude

Even within the written model, the arguments above do not address, among the 14 large pairs:

- any surviving pair with `m \ge 4`: three at `s = 2`, five at `s = 3`, eight at `s = 4`;
- the branches of `(134217726, 2)` at `s = 2` and of `(134217725, 2)` with `a' = 2` (`k = 0`) at `s = 4` in which the overlap map is dihedral, since these lie outside the hypothesis of `m2_nondihedral_overlap_exclusion`.

## Honesty Boundary

Lean verifies, as integer and finite-set statements, the local and global face-cost inequalities from their stated hypotheses, the survival counts across `0 \le s \le 4`, the 4-cycle structure of a 2-regular graph on `Fin 4`, and the multi-fresh pigeonhole and budget caps (`#print axioms \subseteq \{\mathrm{propext}, \mathrm{Classical.choice}, \mathrm{Quot.sound}\}`).

Written and not formalized: the Cramer factorization `V = L M' R(\phi)` and the simple pair-zero structure on `Y` (following `docs/research/proximity-gap/eighth-quartet-minor-covers.md`); the completeness of the list of 14 large pairs as a classification of covers (`EighthQuartetMinorCovers.lean` checks the counting, the integer descent and the finite list of degrees, not the geometric reduction); the local legality constraints derived from `M'(p) \ne 0`; the exclusion of `k = a` by reduction to `CarbonMCAP2EighthCovers.no_cover_deg_ge_three`; the passage from the 4-cycle to injective direction maps and to `|S_1| \le d + 10`, `|\mathrm{Bad}| \le 6`; the use of `MobiusSubgroupBound.production_graph_graded` to bound the exceptional labels by `3,143,679`; and the residual allowance `110,297`, which is itself the output of the conditional allocation certificate in `EighthCoreMultiplicityWindow.lean`.
