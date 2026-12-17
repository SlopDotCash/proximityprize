STATUS: EXHAUSTED. S5 is closed as a route to any bracket endpoint. The MCA rank test and the failure condition of syndrome-based collaborative decoding are two different conditions on one linear system, not the same linear algebra. The part that is common is already in the tree under other names.

# Lane 23 report: collaborative decoding of interleaved Reed–Solomon codes against the MCA rank criterion

Branch `claude/pp1216-l23-collaborative-decoding-mca`. Main line read at `origin/main` = `9354e1c246`.
Evidence labels: **[L]** Lean theorem in this branch, axioms `propext`, `Classical.choice`, `Quot.sound` only; **[C]** exact probe with script and recorded output in this branch; **[A]** written analysis only; **[ext]** statement of a paper, with a note on what was checked. Nothing here closes or moves a prize statement.

## 0. Verdict in five lines

1. Both sides are conditions on the pair of Hankel syndrome matrices `A = H_t(a)`, `B = H_t(b)` of the two received rows. The collaborative decoder asks whether the **stacked** matrix `[A; B]` has a one-dimensional kernel. MCA asks, for each scalar `z`, whether the kernel of the **pencil member** `A + zB` contains a *split* locator that is not in the kernel of the stacked matrix [L, C].
2. The decoder's failure locus is exact and elementary: at burst support `E`, `|E| = t`, the stacked system is ambiguous iff the column directions of the error follow a pair of polynomials of degree `< 2t - (n-k)` [L both directions, C]. This is the tree's "second head / split pencil / Möbius map" configuration, reached from the other side.
3. Every failure bound in the decoding literature is an average over error values at a fixed common support. For two rows the exact count is independent of the evaluation points [A, C]; a 2-power subgroup neither improves nor destroys it. No such count bounds the worst-case number of bad scalars of one pair.
4. The only worst-case statement that transfers is the guaranteed radius: the key equation is unambiguous for `2t <= n-k` [L]. For the bad count this means heads at radius `t = e+1`, so `2e < n-k`, where the tree's exact results already give `e+1`. All four production brackets start far above it.
5. Beyond that radius the pencil is wide and bad scalars are split points on a moving kernel scroll. That is the "kernel-scroll divisor rigidity" problem of `docs/kb/deltastar-466-syndrome-kronecker-pencil-2026-07-09.md` and the June ledger's "reduces to GG25 curve-degree". The June verdict stands; the reason is now written down and checked.

## 1. Task 1: both sides stated exactly, and the dictionary

Notation. `F = F_q`, distinct points `alpha_1..alpha_n`, `C = RS[n,k]`, `r = n-k`. `v_i = 1/prod_{j != i}(alpha_i - alpha_j)`, syndrome `s_j(u) = sum_i v_i alpha_i^j u_i` for `0 <= j < r`. For a support `E` of size `h <= r`, `Lambda_E = prod_{i in E}(X - alpha_i)` with coefficient vector `lambda_E`, and `H_h(s) = (s_{j+l})` is the `(r-h) x (h+1)` Hankel matrix. `W_E` is the span of the syndrome columns of `E`.

### 1.1 The MCA side, in the three forms present in the tree

* **Lean rank formula (era 3).** `SimultaneousSupportRank.simultaneous_rank`, `budget_failure_iff`, used by `RankReview.mcaFails` and `mcaAnswer_correct`: more than `B` bad scalars at `e` errors iff there are `B+1` scalars `g` and supports `S_g` of size `>= n-e` such that, with `X = {(u0,u1) : u0 + g u1 has a codeword on S_g for all g}`, every `g` has `dim(X ∩ joint(S_g)) < dim X`. The unknowns are the two **rows**; the supports are fixed. `SimultaneousSupportParity` writes `X` as the kernel of stacked Lagrange-residual matrices.
* **Syndrome line.** `mca-projected-supports.md`, `octagon-mca-threshold.md`: with `a = s(u0)`, `b = s(u1)`, `z` is bad on the complement of `E` iff `a + zb in W_E` and `b notin W_E`.
* **Hankel pencil.** `deltastar-466-syndrome-kronecker-pencil-2026-07-09.md`, equations (2), (4), (5): `s in W_E` iff `H_h(s) lambda_E = 0`; hence `z` is bad at `e` errors iff some `E`, `|E| = e`, has `(H_e(a) + z H_e(b)) lambda_E = 0` and `H_e(b) lambda_E != 0`. Written, not Lean, before this lane. Checked here against a direct implementation of the definition of `mcaEvent` (all agreement sets, Lagrange interpolation) [C, section 2 of the dictionary probe, 3,552 (pair, scalar) tests, zero mismatches], and proved in Welch–Berlekamp form against the Lean definition (section 4).

The first form is linear in the rows with the locators fixed. The third is linear in the locator with the rows fixed. They are the two readings of one bilinear pairing, `<s, X^j Lambda_E>`: `W_E` is the annihilator of the multiples of `Lambda_E` of degree `< r`.

### 1.2 The decoding side

An `m`-interleaved RS codeword is corrupted in `t` columns (a burst error with column support `E`, `|E| = t`). Syndrome-based collaborative decoding (Schmidt–Sidorenko–Bossert, arXiv cs/0610074) finds the error locator as the common shortest linear recurrence of the `m` syndrome sequences. For homogeneous rows and `m = 2` its linear system (their (4)) is, up to the reciprocal convention for the locator,

    [H_t(a); H_t(b)] lambda = 0,        2(r-t) equations, t+1 unknowns.

The true locator `lambda_E` is always a solution. **Decoding failure** means the system has more than one solution up to scaling (their Lemma 5: a failure of the algorithm implies multiple solutions; the converse is not claimed).

* Guaranteed radius: `t <= r/2`. Maximum radius: `t_max = m r/(m+1)`; `2r/3` for two rows.
* Failure bound [ext, Theorem 6 of SSB; I read the statement and the proof structure through Lemma 6, and checked it numerically below]: for a burst error whose `t` non-zero columns are independent and uniform on `F^m \ {0}`,

      P_f(t) <= ((q^m - 1/q)/(q^m - 1))^t * q^{-(m+1)(t_max - t)} / (q-1).

* Bleichenbacher–Kiayias–Yung and Coppersmith–Sudan use the Welch–Berlekamp form `Lambda(alpha_i) u_j(i) = N_j(alpha_i)`, `deg N_j < k+t`, with one `Lambda` for all rows; eliminating `N_j` gives the same stacked Hankel system. [ext, quoted from the introductions of SSB and Puchinger–Rosenkilde; originals not fetched.]
* Wachter-Zeh–Zeh–Bossert (virtual extension) and Puchinger–Rosenkilde (arXiv 1701.06555, power decoding with multiplicities) add key equations for products of rows and reach relative radius `1 - R^{m/(m+1)}` for random errors. Failure probability: bounded in WZZB for their scheme, conjectured from simulation in Puchinger–Rosenkilde. [ext, abstracts and the failure sections read; proofs not checked.]
* Worst case: Roth–Vontobel (arXiv 1302.1931) decode every burst error with `2t <= d - 2 + mu`, `mu` the rank of the error matrix [ext, condition (ii) read in the text]. For two rows this is `2t <= r + 1`: half a step beyond `r/2`.

### 1.3 The dictionary

| Object | Decoding side | MCA side |
|---|---|---|
| Data | received pair = codeword pair + burst error on `E` | arbitrary pair `(u0, u1)` |
| `a, b` | syndromes of the two error rows | syndromes of the two rows |
| Stacked matrix `[H_t(a); H_t(b)]` | the decoder's system | the joint-agreement test: a split `lambda_E` in its kernel is a pair of codewords agreeing with both rows off `E` (a *head* with core `E^c`) |
| Pencil member `H_e(a) + z H_e(b)` | the single-row decoder's system for the combination `u0 + z u1` | the folded-agreement test at `z` |
| Decoding failure at radius `t` | stacked kernel of dimension `>= 2` | the pair has a second solution of the joint key equation at degree `t`. If that solution is split over the domain: a second head, i.e. the interleaved list at burst radius `t` has size `>= 2` |
| Bad scalar `z` at `e` errors | a combination `u0 + z u1` that the single-row decoder explains with `e` errors on a support `E_z` although the pair is not explained on `E_z`: "decode then combine" differs from "combine then decode". For a head on `E` and `e < t` the simplest instances are the cancellation scalars `z_i = -e0(i)/e1(i)` taken by `t-e` columns at once | `mcaEvent` |
| Counted quantity | error-value matrices on a fixed support for which the system is ambiguous | scalars `z` for one fixed pair |

Formal statements.

* **[L]** `explained_iff_keySol`: a row has a codeword of `ReedSolomon.code D k` on `S` iff `Lambda_{S^c}` solves its key equation `Lambda(alpha_i) u_i = N(alpha_i)` with `deg N < k + |S^c|`.
* **[L]** `mcaEvent_iff_fold_not_joint`: the in-tree `mcaEvent (ReedSolomon.code D k) δ u0 u1 z` holds iff there is `S` with `|S| >= (1-δ) n` such that `Lambda_{S^c}` solves the key equation of `u0 + z u1` and does not solve the pair of key equations of `(u0, u1)`.
* **[L]** `direction_of_solution`, `solution_of_direction`, `second_solution_ne_zero`: for a burst error pair `(e0, e1)` supported on `E` with no zero column, the stacked system with numerator bound `|E^c| + kappa` has a solution that is not a multiple of `Lambda_E` iff there are polynomials `(g0, g1)`, of degree `< kappa` and not both vanishing on `E`, with `e0(i) g1(alpha_i) = e1(i) g0(alpha_i)` for all `i in E`. With the decoder's bound `k + t` this is `kappa = 2t - r`.
* **[A, C]** Exact form: `nullity [H_t(a); H_t(b)] = 1 + dim G`, `G = {(g0,g1) : deg < 2t-r, e0 g1 = e1 g0 on E}` (section 3 of the dictionary probe: 7,200 error pairs at lengths 8, 16, 32, subgroup and non-subgroup domains, zero mismatches).

So the decoder is ambiguous exactly when the cancellation scalars `z_i` are the values `-g0(alpha_i)/g1(alpha_i)` of one rational function of degree `<= 2t-r-1-c`, up to `c` free columns. Degree 0 is a rank-one error matrix. Degree 1 at `t = r/2 + 1` is a Möbius map. A second **head** is the special case in which the second solution is itself a split locator `Lambda_{E'}`; then `(g0, g1)` is the difference of the two codeword pairs divided by `Lambda` of the common core, and the two locators span a pencil with two totally split members. This is the object the tree already works with: in `quarter-successor-split-pencil.md` ("Seven units of slack") the pair differences of three heads are written as polynomial multiples of a common primitive vector `(a, b)` with `s = max(deg a, deg b)`, the case `s = 0` is the rank-one error and `s = 1` the Möbius case, and the multipliers are the totally split members of the pencil; `quarter-successor-mobius-progressions.md` studies the fibres; on the octagon it is the `3+3+2` fibre partition.

### 1.4 Are the two rank conditions the same linear algebra? No.

Same matrices, three differences, each of which alone prevents a transfer.

1. **Stacked kernel against pencil kernel.** Failure is `dim ker [A; B] >= 2`, a property of the constant part of the kernel. Badness of `z` is a property of `ker(A + zB)` outside `ker [A; B]`. Neither implies the other [C, section 5 of the dictionary probe, `mu_8`, `k = 2`, `e = 3`, `t = 4`, primes 17, 41, 73]:
   * rank-one burst error: stacked nullity 3 (maximal ambiguity), one bad scalar;
   * error with cancellation scalars 2, 3, 5, 7: stacked nullity 1 (the decoder succeeds), four bad scalars `= e+1`;
   * error whose cancellation scalars are the Möbius values `(x+1)/(x+3)`, with column multipliers 1, 2, 5, 11: stacked nullity 2 (the decoder is ambiguous), three or four bad scalars, no more than the previous case;
   * two heads with disjoint cores: stacked nullity 2, eight bad scalars `= 2(e+1)`.
2. **Any solution against a split solution.** A decoder solution is any polynomial of degree `<= t`. An MCA witness must be a product of `e` distinct linear factors over the domain. The second condition is arithmetic, not rank. It is the only place where the evaluation domain enters (section 3).
3. **Average over values against worst case over scalars.** Failure bounds fix the support and count error values. The MCA budget fixes one pair and counts scalars. The in-tree rank formula quantifies over rows for fixed supports, the decoder over locators for fixed rows, and a count of failing error matrices cannot exclude an over-budget pair unless it falls below the size of that pair's orbit under the symmetries of the problem (affine changes of the scalar, scaling, rotation: at most about `n q^3` syndrome pairs), which no failure count does.

There is also a range mismatch. Rank-drop counting on the pencil needs `nullity(H_t(a) + z H_t(b)) >= t-e+1` at a bad `z` to exceed the normal nullity `>= 2t+1-r` for some `t >= e`, hence `2e < r` [A]. Past `r/2` the pencil is wide for every pair. And two bad scalars only give a head of burst weight up to `2e`, which is inside the decoder's range `2e <= 2r/3` only when `e <= r/3`.

Per the brief, the transfer programme stops here. Sections 2 and 3 record what the failure counts do give and the exact computation that backs the statements above.

## 2. Task 2: what the failure counts give for the bad-scalar count

**Random-error statement [ext + A].** For a uniformly random burst error pair on a fixed support of size `t`, `r/2 < t <= 2r/3`, the probability that the pair has a second head at radius `t` is at most the probability that the stacked system is ambiguous, which is exactly (two rows, any distinct evaluation points, `kappa = 2t-r`)

    P_amb(t) = (q+1)^{-t} * sum_{D=0}^{kappa-1} R(D) * sum_{c=0}^{kappa-1-D} C(t,c) q^c,
    R(0) = q+1,  R(D) = q^{2D+1} - q^{2D-1}  (rational functions of exact degree D),

of order `q^{-3(t_max - t) - 1}`, in agreement with and slightly below the SSB bound [A; C in every enumerated cell, section 3]. This is a statement about most pairs near a codeword pair. It is silent about the pair that maximizes the number of bad scalars, which lies in the failure locus whenever it is a multi-head configuration.

**Worst-case statement [L, and exact in the tree].** For `2t <= r` the key equation has a unique solution up to the rational function `N/Lambda` (`keySol_cross`) and the decoder cannot be ambiguous at radius `t`. The bad count at `e` errors is governed by heads at radius `e+1`, so this covers `2e < r`, where the tree's exact results give `e+1` (`affine-pair-deletion.md` for `k = 2` at lengths 16 and 32; the four-rate formula for budgets up to 9). At `2e = r` the count already jumps: 6 or 7 on the octagon at `e = 2`, and `2(e+1) = 16` at length 16, `k = 2`, `e = 7`. With the rank of the error matrix (Roth–Vontobel) the unique-decoding statement extends to `2t <= r+1` for two rows. Nothing else is worst-case.

**Higher interleaving and folding.** For `m` rows the radius `m r/(m+1)` and the bounds are again averages over error values. In the worst case interleaving gains nothing: the tree proves that the list threshold is the same at every width (`InterleavedListProjection.lean`) and that affine-line MCA is stable under interleaving (`InterleavingStabilityMCA.lean`). Rank-one error matrices are the reason on both sides.

**Radii against the brackets at `n = 2^30`** (brackets from `full-prize-review.md` on `origin/main`; fractions of `n`).

| Rate | Worst-case transfer `e < r/2` | Random-error radius `2r/3` (two rows) | Random-error radius `1 - rho^{2/3}` (power decoding, two rows) | MCA bracket |
|---|---:|---:|---:|---|
| 1/2 | 268,435,455 (0.2500) | 357,913,941 (0.3333) | 397,326,860 (0.3700) | [344,548,886, 520,093,677] (0.3209, 0.4844) |
| 1/4 | 402,653,183 (0.3750) | 536,870,912 (0.5000) | 647,627,098 (0.6031) | [588,098,623, 792,723,457] (0.5477, 0.7383) |
| 1/8 | 469,762,047 (0.4375) | 626,349,397 (0.5833) | 805,306,368 (0.7500) | [751,766,825, 926,941,185] (0.7001, 0.8633) |
| 1/16 | 503,316,479 (0.4687) | 671,088,640 (0.6250) | 904,638,083 (0.8425) | [860,030,152, 1,000,341,505] (0.8010, 0.9316) |

The worst-case column is below every lower endpoint by 76 to 357 million errors and gives only `#bad <= e+1`, which is no information at budgets `>= n`. The random-error columns are not bounds on anything the prize asks; that some of them fall inside a bracket has no consequence. **No endpoint moves.**

## 3. Task 3: the smooth domain, exact small cases

Scripts `scripts/probes/s16_l23_cd_dictionary.py`, `scripts/probes/s16_l23_cd_cells.c` (+ `.sh`); outputs `scripts/probes/_out_s16_l23_cd_dictionary.txt`, `scripts/probes/_out_s16_l23_cd_cells.txt`.

**3.1 The rank statistics do not see the domain [A, C].** For `r/2 < t <= 2r/3` two distinct direction functions cannot fit the same pattern (they would agree on more points than the sum of their degrees), so the number of ambiguous column-direction patterns in `(P^1)^E` is the closed formula of section 2 for every support and every set of distinct points. Exhaustive enumeration of all patterns:

| `(n, k, t, q)` | `kappa` | Formula | `mu_n`, all supports tried | Random points | SSB bound |
|---|---:|---:|---|---|---:|
| (8, 3, 3, 17), (…, 41), (…, 73) | 1 | 18, 42, 74 | 18, 42, 74 on all 7 rotation classes | same, 6 supports each | 3.7e-3, 6.1e-4, 1.9e-4 against exact 3.1e-3, 5.7e-4, 1.8e-4 |
| (8, 2, 4, 17) | 2 | 6,138 of 104,976 | 6,138 on all 10 classes | 6,138 on 6 supports | 6.33e-2 against 5.85e-2 |
| (9, 3, 4, 19) | 2 | 8,380 of 160,000 | 8,380 on all 14 classes | 8,380 on 6 supports | 5.61e-2 against 5.24e-2 |
| (10, 2, 5, 11) | 2 | 1,992 of 248,832 | 1,992 on all 26 classes | (field too small) | 9.44e-3 against 8.01e-3 |
| (8, 2, 4, 41) | 2 | 75,810 of 3,111,696 | 75,810 on 2 classes | 75,810 on 1 support | 2.51e-2 against 2.44e-2 |
| (12, 3, 6, 13) | 3 | 578,228 of 7,529,536 | 578,228 on 2 classes | (field too small) | 8.61e-2 against 7.68e-2 |

Cyclic shifts and the squaring map of a 2-power subgroup act on the supports; the count does not depend on the support, so they have nothing to act on. Beyond `2r/3` the stacked system is underdetermined for every error.

**3.2 The worst-case count does see the domain, through splitness only [C].** For each syndrome line the program computes the number of distinct labels at `e` errors (projective count; equal to the affine bad-scalar maximum over pairs spanning the line when it is at most `q`), the number of heads at radius `t = e+1`, and the stacked nullity at degree `t`.

*Octagon, `n = 8`, `k = 4`, `e = 2`, all lines of `P^3(F_p)`* (the in-tree cell of `octagon-mca-threshold.md`: 7 in characteristics 3, 17, 31, else 6).

| `p` | Lines | Max labels on `mu_8` | Max labels on `{1..8}` | Stacked nullity at `t = 3` |
|---:|---:|---:|---:|---|
| 17 | 89,030 | 7 (24 lines) | 7 (21 lines) | 2 on every line |
| 41 | 2,898,086 | 6 (280) | 7 (5) | 2 on every line |
| 73 | 28,797,990 | 6 (280) | 7 (8) | 2 on every line |
| 97 | 89,460,870 | 6 (280) | 7 (2) | 2 on every line |

The in-tree cell is reproduced, including the line count 89,030. The maximizers have two heads at radius 3. Here `t = 3 > 2r/3`, so the decoder's rank condition is vacuous (nullity 2 on all lines): the whole cell lies outside the range of collaborative decoding. The subgroup has a *smaller* maximum than the arithmetic progression for `p = 41, 73, 97`; the difference is whether a third pencil fibre has two points in the domain, an arithmetic condition.

*`n = 8`, `k = 2`, `e = 3`, `t = 4 = 2r/3`, all lines with at least two labels* (the one length-8 cell inside the decoder's range; not in the tree's tables, which give the same pattern `2(e+1)` at lengths 16 and 32). For `p >= 41` strata are tabulated only for lines with at least three labels.

| Stratum (stacked nullity, heads at radius 4) | `p = 17`, `mu_8` | `p = 17`, `{1..8}` | `p = 41`, `mu_8` | `p = 73`, `mu_8` |
|---|---:|---:|---:|---:|
| nullity 1, no head | 4 | 4 | 4 | 4 |
| nullity 1, one head (decoder succeeds) | 5 | 5 | 5 | 5 |
| nullity 2, one head | 5 | 5 | 5 | 5 |
| nullity 2, two heads | **8** | **8** | **8** | **8** |
| nullity 2, no head (non-split second solution) | 2 | 2 | (below threshold) | (below threshold) |
| nullity 2, five heads (pair jointly 3-close) | 3 | 3 | 3 | 3 |
| nullity 3 (rank-one error) | 2 | 2 | (below threshold) | (below threshold) |
| Lines enumerated | 36,941,359 | 295,530,872 | 1,163,725,087 | 11,443,378,527 |

In this cell the maximum `8 = 2(e+1)` is attained exactly on the lines where the decoder is ambiguous with two heads, a decoder-unique pair has at most `e+2 = 5` labels, and the maximally ambiguous pairs have the fewest. The bound `e+2` for one head has a short proof in this cell [A]: a label not among the cancellation scalars of the head `E` needs a support `E'` with `|E ∪ E'| >= r+1 = 7`, so `E'` is three of the four sites of `E^c`, and the fold must agree on all of `E` with a codeword `c (X - alpha_j)`, `j` the remaining site; the two error rows restricted to `E` span a plane that meets the plane of linear polynomials in a line unless the error pair is itself a codeword pair on `E` (a second head), so at most one such label exists. This is the tree's "one additional scalar" phenomenon at length 8. So within its range the rank condition organizes the count, but as a stratification by number of heads, which is the tree's head/core calculus (`affine-pair-deletion.md`), and the same on the subgroup and on a generic domain. At `p = 17` the full label histogram on `{1..8}` is exactly eight times the rotation-reduced histogram on `mu_8`: in this cell the two domains are indistinguishable.

Small-field discipline: three or four primes per cell, 17 to 97; the one prime-dependent value (octagon, 7 at 17) is the known characteristic exception. These are length-8 cells and say nothing about production.

## 4. Task 4: Lean

`ArkLib/Research/ProximityGap/Frontier/_S16L23CollaborativeDictionary.lean` (new leaf; imports `Frontier/ProjectedMcaSupports` and `Mathlib.LinearAlgebra.Lagrange`). `scripts/pg-iterate.sh` reports OK; every `#print axioms` line is `[propext, Classical.choice, Quot.sound]`. All unconditional.

| Theorem | Statement |
|---|---|
| `explained_iff_keySol` | `u ∈ explained (ReedSolomon.code D k) S ↔ KeySol D (k + Sᶜ.card) u (locator D Sᶜ)` |
| `joint_iff_fold_and_direction` | the stacked system and "fold at `z` plus direction row" have the same solutions |
| `mcaEvent_iff_fold_not_joint` | the dictionary against the in-tree `mcaEvent` (section 1.3) |
| `keySol_cross` | `d + e ≤ n`, two solutions of degree `≤ e` with numerators of degree `< d` ⟹ `N * Λ' = N' * Λ` (guaranteed radius `2e ≤ n-k` at `d = k+e`) |
| `direction_of_solution` | a common solution for a burst error on `E` gives `(g₀, g₁)` of degree `< κ` with `Λ' e_j = Λ_{Eᶜ} g_j` at every site and `e₀ g₁ = e₁ g₀` on `E` |
| `solution_of_direction` | conversely such `(g₀, g₁)` give a common solution of degree `< |E|` |
| `second_solution_ne_zero` | that solution is non-zero and not a multiple of `locator D E` as soon as `(g₀, g₁)` does not vanish on `E` |

Not formalized: the dimension formula `nullity = 1 + dim G`, the closed count of section 2, and any count of bad scalars. No transferred bound beyond the guaranteed radius exists to formalize.

## 5. Task 5: verdict on S5

* **Moves a bracket endpoint: no.** Rates 1/2, 1/4, 1/8, 1/16 unchanged.
* **Equivalent to something in the tree: yes, in three pieces.** (a) Below `r/2`: the unique-decoding count `e+1`. (b) The failure locus of the stacked system: the multi-head / split-pencil / Möbius configurations of era 3; the decoder's rank failure is the necessary linear condition for a second head, and the tree already works with the split condition that is actually needed. (c) Beyond `r/2` for a single fold: points of the domain-split locus on the kernel scroll of a wide Hankel pencil, the open problem stated in section 9 of the July Kronecker note, which is curve (line) decodability. The June line "reduces to GG25 curve-degree" was correct in substance.
* **Closed: yes**, with the reason of section 1.4. The premise of S5 as worded in the no-go map ("the same linear algebra") is false. The accurate sentence is: *the same linear system, read as a pencil instead of a stack, with a splitness condition and a worst-case quantifier that the decoding literature does not address.*

A correction for the no-go map, section 6.2, row "Collaborative decoding": status should read "Analysed 2026-12-17 (lane 23): average-case only; worst-case content coincides with the head calculus and the Kronecker-pencil note."

## 6. Per-paper table

| Paper | Mechanism | In-repo object | Tried | Outcome |
|---|---|---|---|---|
| Schmidt–Sidorenko–Bossert, cs/0610074 | common shortest recurrence of the syndrome rows; Theorem 6 failure bound | stacked Hankel = joint key equation; heads | exact failure locus (Lean), exact count, enumeration on `mu_n` and generic points | bound confirmed and slightly sharpened to an exact formula for two rows [A, C]; average-case, no MCA consequence |
| Bleichenbacher–Kiayias–Yung; Coppersmith–Sudan; Parvaresh | Welch–Berlekamp system with one locator for all rows | `KeySol`, `explained` | used as the Lean form of the dictionary | same system; not fetched, quoted second-hand |
| Wachter-Zeh–Zeh–Bossert | virtual rows from products of rows | none as a rank test: the square of a fold `u0 + z u1` is a degree-2 curve in `z` through `(u0^2, u0 u1, u1^2)` over the code of dimension `2k-1`, i.e. curve decoding, not a pencil | read | random-error radius only [A]; cited already by `mca-projected-supports.md` for row dependence |
| Puchinger–Rosenkilde, 1701.06555 | power decoding with multiplicities, radius `1 - R^{m/(m+1)}` | the tree's interpolation in `F(Z)` | compared radii (section 2) | failure probability conjectured by its authors; for one row the method reaches at most the Johnson radius, and all four lower endpoints are already above Johnson [A] |
| Roth–Vontobel, 1302.1931 | worst-case radius `2t <= d - 2 + rank` | rank-one errors as the worst case; interleaving stability | compared | gain of half a step for two rows; consistent with the tree's width-independence theorems |

## 7. Refuted routes (reusable)

* *"A decoder failure bound bounds the bad-scalar count."* False: witnesses (i)-(iii) of section 1.4; the bound counts error values, the budget counts scalars.
* *"Decoder success implies few bad scalars."* False as an implication to `<= e+1`: decoder-unique pairs with `e+2` labels exist at `(8, 2, e = 3)` for `p = 17, 41, 73` [C].
* *"The subgroup structure changes the failure statistics."* False for two rows in the whole range `r/2 < t <= 2r/3`: the count is a function of `(t, 2t-r, q)` only [A, C].
* *"Rank-drop counting on the syndrome pencil reaches past `r/2`."* False: it needs `2e < r` (section 1.4).
* *"Higher interleaving helps in the worst case."* Refuted in the tree already (`InterleavedListProjection.lean`, `InterleavingStabilityMCA.lean`).

Alternatives inside the theme that were considered and dropped, with the reason:

* *Failure patterns as attack generators.* The failure locus is the set of polynomial-direction errors; its members with many split second solutions are pencils of locators with several totally split fibres in the domain. On a 2-power subgroup the supply of such pencils is the quotient maps `x -> x^s` and their relatives, which the tree's upper endpoints already use (tower lifts, padded quotients). Nothing new to try.
* *Curves instead of lines.* The virtual-extension and power-decoding equations concern products of rows, i.e. polynomial curves `sum z^j u_j`. The prize generator is the affine line; a curve statement is a different problem (and is where GG25 lives).
* *"Decode then combine" as a count.* Bounding bad scalars by the number of codewords near folds that are not folds of joint list elements is the line-list bound; the tree has it with radius doubling (`InterleavedListMCACollapse.lean`, no-go map J2) and has a counterexample at equal radius.

## 8. Open leads, ranked (none is a route to an endpoint that I can defend)

1. **(low)** Prove the stratification of section 3.2 in general inside the decoder's range: for `t = e+1 <= 2r/3`, a pair whose stacked system has nullity 1 has at most `e + c` labels with an explicit `c`. This would be a clean worst-case use of the rank condition, but it only restates "one head" and covers `e < 2r/3`, below three of the four lower endpoints; at rate 1/2 the window `[0.3209, 0.3333]` is the only overlap and budgets there are far above `e + c`.
2. **(low)** The exact two-row count generalizes to `m` rows (`G` becomes polynomial curves of degree `< 2t-r` in `P^{m-1}`); of interest to coding theory, not to the prize.
3. **(very low)** Formalize `nullity = 1 + dim G` in Lean. No downstream consumer.

## 9. Artifacts

| Artifact | Path | Commit |
|---|---|---|
| Lean dictionary and failure locus | `ArkLib/Research/ProximityGap/Frontier/_S16L23CollaborativeDictionary.lean` | see `git log` of this branch (file added in `9297ab6b61`, linter clean-up in the following commit) |
| Dictionary probe and output | `scripts/probes/s16_l23_cd_dictionary.py`, `scripts/probes/_out_s16_l23_cd_dictionary.txt` | same |
| Cell enumerator, runner and output | `scripts/probes/s16_l23_cd_cells.c`, `scripts/probes/s16_l23_cd_cells.sh`, `scripts/probes/_out_s16_l23_cd_cells.txt` | same |

## 10. Reproduction

    python3 scripts/probes/s16_l23_cd_dictionary.py full      # about 25 minutes, one core
    scripts/probes/s16_l23_cd_cells.sh all                    # about 4 core-hours
    scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L23CollaborativeDictionary.lean
