# DRDOS lane: prime-field `d = 1` beyond-Johnson list argument (certificate checker and lemmas)

**Status.** Milestone 1 (already on `main`) includes kernel-checked list bounds for actual
Reed–Solomon codes (`DrdosTightListBounds`). The Milestone 2 modules (`DrdosSylvesterRank`,
`DrdosFarkasClosure`) do **not** bound any list: they are standalone algebra, counting identities
and a verified linear-programming certificate checker for an abstract model. The list-size
figures `9,292` and `12,020` quoted for Milestone 2 are values of a written formula, not Lean
theorems about a code, and **no entry of the threshold table in `full-prize-review.md` changes**
on account of Milestone 2.

The two target counts are Johnson `+ 1` on `2^30` sites: `694,116,763` errors at rate `1/8` and
`805,306,371` at rate `1/16`. They were the first unresolved first-prime list counts when the
modules were written. They no longer are. At review time (`main` at `622f3c924`, 2026-11-27)
`full-prize-review.md` records first-prime list safety through `707,327,426` errors at rate `1/8`
and `819,801,882` at rate `1/16`, and its length-uniform table gives list caps `50,000` and
`79,999` at agreement fractions `3533/10000` and `2499/10000`, which include both target counts.
Those entries rest on other arguments documented there. A completed formalization of the
Milestone 2 argument would therefore not move a table entry; it would add a kernel-checked proof
at these two counts with a smaller list bound.

## Module inventory

| Module | Role | Key theorems |
| :--- | :--- | :--- |
| `DrdosCapOneBarrier.lean` | `M = 1` (linear/Riccati) first-order certificates cannot pass Johnson | `cap_one_exact` (`↔ n * D ≤ A^2`), `two_le_cap_of_beyond_johnson` |
| `DrdosResultantDescent.lean` | Sylvester filtration descent, char-free backward Taylor, 1-parameter Darboux caps, `Z`-multiple obstruction | `resultant_mem_filtration`, `localTVanishingOrder_line_mul`, `sq_dvd_backwardTaylor`, `drdos_ld_list_bound_of_coprime_resultant`, `prize_rate_darboux_curve_caps`, `exists_outside_z_multiple_span` |
| `DrdosTightListBounds.lean` | Unconditional `M = 2` interleaved list bounds on `Code.Lambda` of `ReedSolomon.code` | `four_tight_interleaved_list_bounds` (`163n, 86n, 65n, 52n`), `production_j_plus_one_tight_interleaved_list_bounds` (`162n, 86n, 65n, 49n` at `n = 2^30`, Johnson `+ 1`) |
| `DrdosDiscriminantBarrier.lean` | Local contact vanishing, potential-method Sylvester bound, unit-factor inheritance, Wronskian linear ODE cap, density variance and truncated Cauchy–Schwarz | `local_contact_vanishing_equations`, `pow_dvd_resultant_of_potentials`, `biMult_and_pureY_of_unit_factor`, `wronskian_linear_ode_list_cap`, `agreement_density_variance_le`, `truncated_cauchy_schwarz_coverage`, `exists_active_ms_of_farkas` |
| `DrdosSylvesterRank.lean` (Milestone 2) | Resultant divisibility bounds; closed form and convexity of the counting function `ldRankD1`; quadratic sandwich for `dimD1`; integer cutoffs for `final50Rhs` | `pow_dvd_resultant_resOrdExact`, `pow_dvd_resultant_psiTrue`, `psiTrue_tail_eq`, `pow_dvd_resultant_psiDiscABiMult`, `pow_dvd_resultant_psiDiscA`, `ldRankD1_closed_form`, `ldRankD1_step_mono`, `ldRankD1_sub_le_linear`, `colDim_quad_sandwich`, `dimD1_affine_lower_bound`, `rateEight_final50_cutoff`, `rateSixteen_final50_cutoff`, `rateEight_quotient_threshold`, `rateSixteen_quotient_threshold` |
| `DrdosFarkasClosure.lean` (Milestone 2) | Pure-`Nat` 5D polytope-Farkas certificate checker, its soundness proof, and 178 certificates checked by `decide` | `checkPolytopeCert_sound`, `rate_polytope_closure_of_certs`, `rateEightCerts_valid` (`66/66`), `rateSixteenCerts_valid` (`112/112`), `rateEight_prime_polytope_farkas_closure`, `rateSixteen_prime_polytope_farkas_closure`, `production_prime_list_caps_vs_B1` |

The first four modules were merged earlier. This note accompanies the two Milestone 2 modules.
Certificate generator and independent integer verifier: `scripts/probes/drdos_farkas_closure.py`
(needs `numpy` for the floating-point LP solve; the acceptance checks are exact integer
arithmetic). In two review runs (`numpy 2.3.5`, 9 and 15 seconds) it reported `66/66` and
`112/112` certificates verified and regenerated exactly the 178 certificate tuples embedded in
`DrdosFarkasClosure.lean`, in the same order.

Build cost: `DrdosFarkasClosure.lean` took about 130 seconds on 24 cores in review, and its Lean
process peaked near `7.8` GB of resident memory (sampled every three seconds). The certificates
are checked in seven `decide` batches. The other Milestone 2 module takes about 12 seconds.

## What Milestone 2 proves in Lean

Both modules import only Mathlib, contain no `sorry`, no `native_decide` and no custom axiom, and
their `#print axioms` reports are within `{propext, Classical.choice, Quot.sound}`. Neither
module mentions a Reed–Solomon code, a received word, a list of codewords, or a prime field.

### `DrdosSylvesterRank.lean`

1. **Resultant divisibility (genuine algebra over any commutative ring `R`, any `π : R`).**
   If `π ^ (mf - i) ∣ f.coeff i` for `i ≤ df` and `π ^ (mg - j) ∣ g.coeff j` for `j ≤ dg`, then
   `π ^ resOrdExact df mf dg mg ∣ Polynomial.resultant f g df dg`, where
   `resOrdExact = dg (mf - p) + df (mg - q) + p q`, `p = min df mf`, `q = min dg mg`. The variants
   `pow_dvd_resultant_psiTrue`, `pow_dvd_resultant_psiDiscABiMult` and
   `pow_dvd_resultant_psiDiscA` take the coefficient-divisibility profiles of a local contact
   node. These are **lower bounds on the `π`-adic order**. No matching upper bound is proved, so
   the word "exact" in the function names describes the intended sharpness, not a theorem.
2. **Counting identities.** `ldRankD1`, `colDim`, `dimD1`, `final50Rhs` are defined in the module
   as explicit sums. The module proves a closed form for `ldRankD1 m s` when `2 s ≤ m`, convexity
   of `ldRankD1` in `m`, `M² + w M ≤ 2 w · colDim w M ≤ M² + w M + w²/4`, an endpoint-to-interval
   reduction for an affine lower bound on `dimD1 s w D - dimD1 (s - 1) w (D - W_f)`, and
   antitonicity of `final50Rhs` in `(d_f, W_f)`. That these sums equal the ranks, dimensions and
   cofactor counts of the first-order interpolation problem is **not** proved here.
3. **Integer evaluations at `n = 2^30`** (`decide` / `norm_num`): the two `Final50Order` cutoffs
   and the two quotient-contact affine thresholds in the table below.

### `DrdosFarkasClosure.lean`

The module defines abstract structures `NodeData` (five natural-number labels `k, u, m, ev, sv`
per site with three linear side conditions), `PolytopePoint` (five rationals
`ω, w_uni, w₁, w_M, w_E` in an explicit polytope) and `SatisfiesBounds` (one linear budget per
row, weighted by a density vector `d` on the capped rows). It proves:

- `checkPolytopeCert_sound`: if a certificate passes the Boolean checker, then for every node
  data and polytope point satisfying `SatisfiesBounds`, and every `d` with
  `∑ (d i - α)² ≤ n · V` and `ratio² · V < 1`, the mean of `k` is `< V₀ + V₁ ω`. The proof
  handles all contact orders `k` (a tail-slope inequality replaces truncation), all points of the
  polytope (convex combination of at most 12 vertices), and uses one Cauchy–Schwarz step on
  bounded weights.
- `rateEightCerts_valid`, `rateSixteenCerts_valid`, the two coverage lemmas, and the two
  headline corollaries: all 66 signatures with `da ≤ 4, db ≤ 5` at rate `1/8` and all 112 with
  `da ≤ 5, db ≤ 6` at rate `1/16` have a passing certificate.
- `production_prime_list_caps_vs_B1`: the integer fact that the written formula
  `g_roots + 2 · max(L_CS + 60, res_q, res_pri)` is at most `9,292` and `12,020` (both values
  are attained) and that `9,292 · 115,555 ≤ 2^30`, `12,020 · 89,329 ≤ 2^30`.

The valuation functions `resOrdExact`, `psiTrue`, `psiDiscABiMult`, `psiDiscA` are redefined
verbatim in this module; it does not import `DrdosSylvesterRank`, so no Lean statement links the
checker's rows to the divisibility theorems.

## Numbers (`n = 2^30`, first-prime budget `B₁ = 2^30`)

| Rate | `e` (Johnson `+ 1`) | `Final50Order` `(m_pri, s_pri)`, cutoff | Quotient contact `(m_q, s_q)`, affine bound `V₀ + V₁ ω` | Signatures | `M_cs / slack` | `L_CS` (`ratio² · V < 1` for all `L' ≥ L_CS`) | Written-formula value |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `1/8` | `694,116,763` | `(400, 140)`, `W_f ≥ 751,619,271` | `(500, 32)`, `5953/10000 + (3601/10000) ω` | 66 / 66 | `≤ 90` | `1,852` | `9,292` |
| `1/16` | `805,306,371` | `(400, 140)`, `W_f ≥ 442,918,495` | `(400, 28)`, `6925/10000 + (2560/10000) ω` | 112 / 112 | `≤ 95` | `1,693` | `12,020` |

Every entry is a kernel-checked integer or rational fact about the functions defined in the two
modules. That each `L_CS` is the least value with this property was checked by exact arithmetic
in review, not in Lean. The last column is **not** a proved list size.

**Reach of the variance step.** The certificates and thresholds are computed for the two target
counts only. Independently of that, the hypothesis `ratio² · V < 1` forces
`ρ - (A/n)² < 1/ratio²` whatever the list size. With the ratio caps `90` and `95` this holds only
up to `694,304,276` errors at rate `1/8` and `805,544,421` at rate `1/16` (exact arithmetic), that
is `187,513` and `238,050` errors past the target counts. The first-prime floors recorded on
`main` are about `13.2` and `14.5` million errors past them.

## What is not formalized

The intended reading is: a list of `L'` codewords at `e` errors yields an interpolant
`A Y₁ + B`, whose irreducible factors and local contact orders produce `NodeData`; resultant
degree bounds produce `SatisfiesBounds`; `agreement_density_variance_le` produces the variance
hypothesis; and `k̄ < V₀ + V₁ ω` then forces a quotient-contact interpolant that caps the list.
None of the following steps exists in Lean, and the review found no written proof of them in the
repository either (only the summaries in the module docstrings):

1. construction of `NodeData` from a list and a factor, including the side conditions `h_req`,
   `h_rep`, `h_d1_zero` and the signature bounds `da ≤ 4, db ≤ 5` (resp. `5, 6`);
2. every row of `SatisfiesBounds`, i.e. that each resultant, discriminant and leading-coefficient
   degree is bounded by the stated affine function of `(ω, w_uni, w₁, w_M, w_E)`, and that the
   polytope constraints (for example `ω ≥ max(1, da + 1, db)`) hold for every factor;
3. the variance hypothesis of the two headline theorems. It is centred at a fixed rational
   (`7071/20000`, resp. `24999/100000`) with right-hand side `n · V(L')`, `V` evaluated at `A/n`.
   `agreement_density_variance_le` (on `main`) is centred at a free `α` with `n α ≤ A`. Applied at
   these rationals to a list of `L` codewords, its bound is at most `n · V(1,852)` exactly when
   `L ≥ 1,889` at rate `1/8`, and at most `n · V(1,693)` exactly when `L ≥ 1,773` at rate `1/16`
   (exact arithmetic; at `L = L'` it gives `ratio² · V ≈ 1.019` and `1.045`). So the lemma does
   not supply the hypothesis from `L = L_CS` on, and this instantiation is not in Lean either.
   Neither written total depends on it, because `res_pri` attains the maximum in both;
4. identification of `ldRankD1`, `dimD1`, `final50Rhs` with the actual rank, dimension and
   cofactor counts, and the deduction from `k̄ < V₀ + V₁ ω` to a nonzero quotient-contact
   interpolant. The formal target for the last step exists on `main`:
   `PrimeHDQuotientContact.exists_quotient_contact_interpolant`, stated with `exactDimD1` and
   `exactRankD1`. By inspection `dimD1 s w D` is the same double sum as `exactDimD1 w D s`, and
   `ldRankD1 m s` is `exactRankD1 m s w D` without its truncation `i + (w - 1) j < D`, which is
   inactive at both production parameter sets. A randomized check on 4,000 small parameter sets
   during review found no mismatch. Neither equality is stated in Lean;
5. the list-size formula itself, including the constant `60` and the factor `2`;
6. the hypothesis "every prime `p > k - 1`" (no theorem here has a characteristic assumption
   because none mentions a field).

Until these are supplied, Milestone 2 is a certificate for a written argument. Within the DRDOS
lane, the kernel-checked bounds for actual Reed–Solomon lists at the two target counts are those
of `DrdosTightListBounds`: `65 n` and `49 n` on every prime field, above the first-prime budget
`B₁ = n`.
