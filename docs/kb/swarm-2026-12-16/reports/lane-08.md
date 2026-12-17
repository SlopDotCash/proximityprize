STATUS: EXHAUSTED

# Lane 08 (vinogradov-decoupling): report

Scope: the deep DC-subtracted additive energy of `μ_n ⊂ F_p^×`, `n = 2^m`, at depth
`r ~ log p` (the open window of `ArkLib/Research/ProximityGap/Frontier/_G81DeepRungDCRecovery.lean`),
read through arXiv 2611.34837, 2611.39850, 2611.40098 and 2609.13891.

Nothing in this report closes a prize target. The Paley/BGK core is exactly as open as before.
Evidence labels: [L] kernel-checked Lean in this branch (Lean-proved), [C] exact or validated
floating-point computation with a script and a recorded output (probe-backed), [H] heuristic
model, [A] analysis only (paper argument or recalled literature, not formalized or probed). Statements about the four papers are my reading of
unverified external claims.

Notation: `E_r(p) = rEnergy μ_n r`, `E0_r` its characteristic-zero value (closed `2r`-step walks
in `ℤ^{n/2}`), `Wick_r = (2r-1)‼ n^r`, `D_r(p) = p E_r(p) - n^{2r} = Σ_{b≠0} η_b^{2r}`.
`DCEnergyBound μ_n r` is `D_r(p) ≤ p·Wick_r`.

## Files

| File | Content |
|---|---|
| `ArkLib/Research/ProximityGap/Frontier/_S16L08VinogradovSubgroupSystems.lean` | [L] 13 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/probes/s16_l08_deep_energy.py`, `_out_s16_l08_deep_energy.txt` | [C] exact deep energies by ideal-lattice enumeration, `n = 8, 16` |
| `scripts/probes/s16_l08_dc_fluctuation.py`, `_out_s16_l08_dc_fluctuation.txt` | [C] exact censuses `n = 64 … 1024` (second pass adds `n = 2048, 4096`, depths 1…5), tower doubling constants; [H] production table and model Monte Carlo |
| `ArkLib/Research/ProximityGap/Frontier/_S16L08ConstantOneCounterexample.lean` | [L] `¬ DCEnergyBound μ_32 2` in `F_449` (commit `e81557cb11`) |
| `ArkLib/Research/ProximityGap/Frontier/_S16L08ConstantKPeriodBound.lean` | [L] conditional constant-`K` consumers at the production shape (commits `e81557cb11`, `9616e0bc10`) |
| `ArkLib/Research/ProximityGap/Frontier/_S16L08CubicTwistDepthTwo.lean` | [L] depth-two `{1,3}` solutions are trivial (commit `4f87748778`) |
| `scripts/probes/s16_l08_small_violation.py`, `_out_…` | [C] smallest fields violating the constant-one bound |
| `scripts/probes/s16_l08_cubic_twist.py`, `_out_…` | [C] `S(a,b) = Σ e_p(ax+bx³)`, `J_r`, twisted energies (commit `0a3367bf2d`) |
| `scripts/probes/s16_l08_periods.py`, `_out_…` | [C, float64 validated] Gauss periods, `n = 64 … 4096`, `p < 2^31` (commit `e26b9808df`) |

## Per-paper table

| Paper | Idea | In-repo object | What was tried | Outcome |
|---|---|---|---|---|
| 2611.34837 (Vinogradov systems over arbitrary `A ⊂ F_q`, `q = p^n`, `p` fixed) | `J_{s,k}(A) ≤ |A|^{2s} q^{-k/2-η}` for `|A| ≥ q^ρ`, `ρ > 1/(k+1)`; proof by Bourgain–Gamburd flattening, a Marton/PFR step in bounded torsion and a moment-curve/subspace incidence bound | `rEnergy`, `DCEnergyBound`; earlier no-gos `_VinogradovDecouplingVacuous.lean`, `_QuadraticVinogradovWrongSystemGate.lean` | (a) exact translation of the depth-`r` energy into a system count; (b) the theorem as a black box for `A = μ_n`; (c) the method in a prime field; (d) the degree sets natural for a 2-group | (a) [L] identities below. (b) refuted, three independent reasons, two of them [L]. (c) reduces to the known sum-product flattening, saving `p^{-δ}` only. (d) [L] the characteristic-zero energy is a Vinogradov-type count over `F_p` with the odd degrees |
| 2611.39850 (local `L^p` square-root cancellation for quartic Weyl sums, small-cap decoupling) | a decoupling inequality with constant `1 + o(1)` per scale would make the `2r`-th moment multiplicative along `μ_n ⊂ μ_{2n}` | `_DecouplingTowerNoSaving.lean`, `_AvW16_CosetTowerRecursion`, `_AvW8T_TowerBilinearCrossOrthogonal`, `_CreateTowerVarianceBootstrap` | exact doubling constants `κ = D_r(2n)/(2^r D_r(n))` for 600 primes, levels 64 → 128 → 256 | [C] no induction: `κ` already exceeds 1 in characteristic zero, ranges over more than a factor 10 across primes at `r ≥ 5`, and level `n` carries a `2^{1-r}` share of level `2n` |
| 2611.40098 (circle method, systems of `R` quadratic forms in at least `4R+1` variables) | read `E_r` as a system count and split major/minor arcs | the DC term `b = 0` is the single major arc; `D_r` is the minor-arc integral | mapping only | no mechanism: the method differences over boxes; `μ_n` has no additive translation structure and the minor-arc bound is the Gauss-period sup bound itself |
| 2609.13891 (polynomial corners in `F_p^2`, density `p^{-1/14}`, Katz–Laumon sums) | square-root cancellation from algebraic geometry for complete sums | `η_b` as a complete sum of a monomial of degree `(p-1)/n` | mapping only | no-go: the Weil/Deligne bound for degree `(p-1)/n` is `≈ √p`, trivial for `n < √p` (`θ < 1/2`); the paper's regime is density `p^{-c}`, ours is `p^{θ-1}` |

## 1. The translation (what the energy is as a system count)

For a finite `G ⊂ F`, a degree set `D ⊂ ℕ` and `s`, let
`J_s^D(G) = #{(x,y) ∈ G^s × G^s : Σ x_i^j = Σ y_i^j for all j ∈ D}` (`vinoCount G D s`).

[L] `vinoCount_singleton_one`: `J_s^{{1}}(G) = rEnergy G s`.
[L] `vinoCount_anti`: `D ⊆ D'` gives `J_s^{D'} ≤ J_s^D`.
[L] `vinoCount_le_card_pow_mul`: `J_s^D(G) ≤ q^{|D'|} · J_s^{D ∪ D'}(G)` (Cauchy–Schwarz on
fibres); `rEnergy_le_card_pow_mul_vinoCount`: `E_s(G) ≤ q^{k-1} · J_{s,k}(G)`.
[L] `eq_zero_of_moments_eq_zero`, `mult_eq_of_powerSums_eq`, `card_filter_eq_of_powerSums_eq`,
`vinoSol_eq_of_Icc_subset`, `vinoCount_eq_of_Icc_subset`: on a set of size `n` the system
stabilizes at degree `n-1`. Equal power sums of orders `1 … n-1` force equal multiplicity
functions (equal as natural numbers when `s < char F`), so for `D ⊇ {1,…,n-1}` the count is the
diagonal count. This is the kernel-checked form of "the moment curve closes up" from
`_VinogradovDecouplingVacuous.lean` (there a docstring argument).
[L] `even_of_odd_moments_eq_zero`, `mult_antipodal_of_odd_powerSums_eq`,
`odd_powerSums_eq_of_mult_antipodal`: for `G = -G` in odd characteristic, equality of all odd
power sums of order `< n` is equivalent to antipodal balance of `m_x - m_y`.

Consequence (written, using the in-tree Lam–Leung description of characteristic-zero vanishing
sums of `2^m`-th roots of unity, `_AvX_LamLeungTwoPowerAntipodalBalan.lean`): for `s < p`,

    E0_s = J_s^{odd j < n}(μ_n over F_p),   E_s(p) = J_s^{{1}}(μ_n over F_p),

and the degree sets `D_k = {1, 3, …, 2k-1}` interpolate. In lattice language `J_s^{D_k}` is the
walk sum over the ideal `𝔭_1 𝔭_3 ⋯ 𝔭_{2k-1}` of `ℤ[ζ_n]` (norm `p^k`); `k = 1` is the prime
ideal of the in-tree wraparound files, `k = n/2` is `(p)`. The wraparound excess
`E_s(p) - E0_s` is the number of solutions of the linear equation that violate some odd
equation of degree at least 3. The only symmetries are dilation by `μ_n` and `x ↦ x^a`, `a` odd,
which permutes degrees inside a 2-adic valuation class; there is no translation-dilation
invariance.

## 2. What the Lewko theorem and method give for `A = μ_n` in a prime field

Refuted as a route to the deep energy, for these reasons.

1. Hypotheses. The theorem needs `q = p^n` with `p` fixed and the extension degree a large prime;
   the constants are exponential in `p^3` (through the PFR step in `p`-torsion). In `F_p` with
   `p` the growing parameter it says nothing. Its own prime-field remark covers `k = 2` only.
2. Transfer price. Since `J_{s,k} ≤ E_s`, a bound on the larger system reaches the linear energy
   only through [L] `E_s ≤ q^{k-1} J_{s,k}`. [L] `lewko_exponent_never_beats_trivial`: with `k ≥ 2`, `ρ > 1/(k+1)`
   and any saving `η ≤ 1/4` (the paper's `η` is below `1/4` by its parameter definition), the
   resulting exponent `k/2 - 1 - η` exceeds `-ρ`, the exponent of `E_s ≤ |G|^{2s-1}`. A
   hypothetical prime-field theorem of the same shape would still be vacuous for the linear
   energy. Its strength is `q^{-k/2-η}` against the equidistribution value `q^{-k}`; at `k = 1`
   that is the range just beyond the `√q` barrier, where the known prime-field results are of
   Bourgain–Glibichuk–Konyagin type.
3. Thin regime. At `θ = 0.12 … 0.19` the theorem would need `k ≥ 5 … 8`. For a subgroup the
   degree-`k` system only becomes richer in structured solutions: unions of cosets of `μ_d`
   have vanishing power sums for `d ∤ j`, the analogue of the paper's subfield obstruction, and
   at `k ≥ n-1` the count is exactly diagonal ([L] above).
4. Method. In a prime field with `k = 1` the flattening step is the sum-product flattening
   already behind the in-tree BGK statements; it yields `p^{-δ}` and not a Wick-scale bound. A
   prime-field analogue of the higher-degree argument would need a PFR-type theorem in `ℤ/p` with
   polynomial constants in the doubling and an incidence bound for the moment curve against
   generalized arithmetic progressions in place of `F_p`-subspaces. Neither is available.

Efficient congruencing: no engine. The method needs translation-dilation invariance and a
`p`-adic scale hierarchy. `μ_n` has neither; the 2-adic tower `μ_n ⊂ μ_{2n}` is multiplicative.

## 3. Exact deep energies against Wick

[C] `s16_l08_deep_energy.py` computes `E_r(p)` exactly as `Σ_{v ∈ Λ_p} W_{2r}(v)` (meet in the
middle over the `ℓ¹` ball of the ideal lattice). Self-test against direct enumeration passes for
12 cells, and the closed forms `E0_2 = 3n^2 - 3n`, `E0_3 = 15n^3 - 45n^2 + 40n` are reproduced.

* `n = 16`: 1241 primes with `log₂ p` from 20 to 34 (`θ` from 0.20 to 0.118), including
  structured primes; depths 1 … 21 (the whole open window of G81). No depth violates
  `DCEnergyBound`. `sup m_r = 1.000000`, attained at `r = 1` only.
* `n = 8`: 9997 primes with `log₂ p` from 12 to 26; depths 1 … 10. No violation.

These are toy instances. They show that small `n` cannot stress the bound in the prize window:
the characteristic-zero energy is far below Wick once `r^2 ≳ n`
(`E0_r / Wick_r ≈ 1 - r(r-1)/(2n)` for small `r`), while the prize shape has `r^2 ≪ n`.

## 4. The fluctuation law for the DC-subtracted energy

Model [H]. Treat membership of each nonzero lattice vector in `Λ_p` as probability `1/p`,
independent up to the rotation orbit `{±ζ^i v}`. Equivalently, the `N = (p-1)/n` coset values of
`η` are independent samples of `F = Σ_{i ≤ n/2} 2cos θ_i`. Then

    mean D_r = (p-1) E0_r,      var D_r = p n (E0_{2r} - E0_r^2),

and the Wick threshold `p·Wick_r` is above the mean only by `p(Wick_r - E0_r) ≈ p·Wick_r·r(r-1)/(2n)`.
The standardized margin is `t_r = (p·Wick_r - (p-1)E0_r) / sqrt(p n (E0_{2r} - E0_r^2))`.
A refinement removes the `ℓ¹`-norm-2 vectors, which are never in the lattice.

Census [C], exact energies for every listed prime (`_out_s16_l08_dc_fluctuation.txt`):

| `n` | primes | range of `p` | depth | margin `1 - E0_r/Wick_r` | mean of `z` (refined) | primes violating `DCEnergyBound` | i.i.d. model (simulated) | Gaussian value |
|---|---|---|---|---|---|---|---|---|
| 64 | 857 | 6·10^4 … 4·10^5 | 8 | 0.359 | +0.43 | 89 (10.4%) | 13.0% | 40% |
| 128 | 1145 | 5·10^4 … 10^6 | 6 | 0.111 | -0.00 | 212 (18.5%) | 24.8% | 43% |
| 128 | 1145 | same | 7 | 0.152 | +0.01 | 176 (15.4%) | 20.3% | 45% |
| 256 | 1994 | 3·10^5 … 4·10^6 | 5 | 0.038 | -0.04 | 567 (28.4%) | 33.4% | 44% |
| 256 | 1994 | same | 6 | 0.057 | -0.05 | 506 (25.4%) | 29.8% | 46% |
| 512 | 600 | 10^6 … 1.2·10^7 | 5 | 0.019 | -0.06 | 183 (30.5%) | 37.3% | 47% |
| 1024 | 400 | 4·10^6 … 4·10^7 | 4 | 0.006 | -0.06 | 139 (34.8%) | 41.7% | 47% |

Readings.

* The model mean is right to within 0.06 standard deviations in every cell with `n ≥ 128`.
* In these cells (`θ ≈ 0.32 … 0.46`) constant-one `DCEnergyBound` fails for 10% to 35% of all
  primes. Failure is generic there, not confined to structured primes, and the rate rises with
  `n` as the characteristic-zero margin shrinks.
* The i.i.d. model overestimates the observed failure rate by a factor 1.15 to 1.35. The
  Gaussian approximation overestimates by up to 4; it is invalid when the variance is carried by
  rare cosets.
* The sample variance of `z` is 0.8 … 1.3 of the model value for `n ≥ 256` and is dominated by a
  few structured primes for `n = 64, 128` (it is not a robust statistic for these tails).

This bears on the in-tree route `_CreateWraparoundVariance.lean` (Chebyshev over a prime family
from a sub-Poisson variance). In the lattice normalization the Poisson (diagonal) variance is
`p n (E0_{2r} - E0_r^2)`, the censuses are consistent with it, and Chebyshev needs `t_r > 1`.

Production shape [H], `n = 2^30`, the two named primes, `N ≈ 2^128` cosets (model only; no exact
energy at this size exists):

* `r ≤ 3`: fewer than one lattice orbit expected; the bound holds through the margin.
* `r ≤ 42`: margin-dominated, `t_r ≥ 3` (`t_40 = 14`, `t_43 = 2.1`).
* `r` from 44 to about 100: the variance sits in rare cosets and the outcome is decided by the
  few dozen largest values of `η^2/n` (around 160 … 175, the scale of the prize bound itself).
  Simulated failure probability of `DCEnergyBound μ_n r` in the i.i.d. model, first prime: 0.2%
  at `r = 42`, 8.6% at 44, 28% at 46, 39% at 50, 32% at 60, 23% at 70, 15% at 80, 7.9% at 89,
  2.6% at 100, 0.7% at 110, 0.1% at 120. Second prime: the same within 0.02 from `r = 48` on.
* Probability that some depth in `[38, 160]` fails: 0.42 at each prime.
* Least constant `K*` with `DCEnergyBoundWithConstant μ_n r K` at all those depths: 99% quantile
  1.018, 99.9% quantile 1.045, `P(K* > 1.05) = 5.5·10^{-4}`, no trial above 1.10 in 20000.

So, under the same Gaussian extreme-value heuristic that motivates the prize bound, the sharp
constant-one statement at every depth is false with probability about 0.4 per prime, while the
constant-`K` statement with `K = 1.1` held in every one of 20000 simulated trials per prime and
costs a factor `√K` in the sup bound. The census suggests the true failure rates are somewhat below the model's.
The extrapolation from `N ≈ 10^3 … 10^4.6`, `r ≤ 8` to `N ≈ 2^128`, `r ≈ 50` is not tested and
cannot be tested exactly. This is a statement about which target is the right one, not about
its proof.

## 5. Tower doubling (decoupling along `μ_n ⊂ μ_{2n}`)

`D_r(2n) = Σ_b (η_b + η_{ζb})^{2r} = κ · 2^r · D_r(n)`. An `ℓ²`-decoupling or congruencing
induction needs `κ ≤ 1 + (summable error)`.

[C] 600 primes `p ≡ 1 (mod 256)` in `[3·10^5, 4·10^6]`, levels 64 → 128 → 256, depths 2 … 6:

| step | `r` | `κ_0` (char 0) | `κ` min | `κ` median | `κ` max | pure share | rank correlation of deviations |
|---|---|---|---|---|---|---|---|
| 64 → 128 | 3 | 1.024 | 0.84 | 1.016 | 1.85 | 0.246 | 0.16 |
| 64 → 128 | 5 | 1.083 | 0.51 | 1.037 | 7.38 | 0.060 | 0.16 |
| 64 → 128 | 6 | 1.127 | 0.36 | 1.037 | 16.2 | 0.030 | 0.16 |
| 128 → 256 | 3 | 1.012 | 0.75 | 0.998 | 1.64 | 0.251 | 0.21 |
| 128 → 256 | 5 | 1.040 | 0.37 | 0.998 | 5.16 | 0.063 | 0.23 |
| 128 → 256 | 6 | 1.061 | 0.21 | 0.992 | 12.1 | 0.032 | 0.22 |

* `κ_0 > 1` in characteristic zero: sibling cosets are positively correlated at the level of
  `2r`-th moments, so the induction has to carry the shrinking margin `≈ r(r-1)/(2n)`.
* At a fixed prime the spread of `κ` grows with depth (a factor 45 between extremes at `r = 6`)
  while the margin shrinks with `n`. The deviations at consecutive levels have rank correlation
  about 0.2.
* The pure terms `η_b^{2r} + η_{ζb}^{2r}` are a `2^{1-r}/κ` share of the level-`2n` energy. The
  rest are mixed moments of sibling cosets, which the level-`n` statement does not control.

This agrees with the earlier in-tree no-gos and adds the exact constants.

## 6. Creative alternatives

* Two-source extractor reading of the cross-arc functional. With `X` uniform on `μ_n` and `Y`
  uniform on a frequency set `B`, the Lindsey bound gives `|Σ_{b ∈ B} η_b| ≤ sqrt(p n |B|)`,
  which needs `n|B| > p`. Replacing `X` by the `r`-fold sum and `B` by one dilation orbit
  gives `n |η_b|^{2r} ≤ D_r`, the moment method again. Extractors below rate 1/2 rest on the
  sum-product theorem and have error `p^{-δ}`. No new information; refuted as a separate route.
* Mean-value methods on the tower: section 5.
* Vinogradov systems over subsets (the monomial-centre list problem of
  `docs/research/proximity-gap/low-degree-center-list-rigidity.md`). Two agreement sets around a
  centre of low interpolation degree share `K` consecutive power sums; the difference of their
  indicators is a ternary vector in the Construction-A lattice of a cyclic MDS code. The
  in-tree norm descent proves rigidity for `K/n ≥ 1/8` when `p > (2n)^4`; the norm inequality
  itself works down to `K/n > log₂(2n)/(2 log₂ p) ≈ 0.098`; counting gives accidental solutions
  only below `K/n ≈ log₂ 3 / log₂ p ≈ 0.010`. The band between is unproved. A moment bound of
  Lewko type does not reach it (it concerns bounded `s`, the lists have `s ≈ n/2`). Not attacked
  here beyond this dictionary.

## 7. Second pass: review of the unpublished commit and the new Lean

Commit `e81557cb11` (left unpublished by the first worker) was reviewed and published
unchanged. Both files recompile with `scripts/pg-iterate.sh`. `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for every theorem. Neither file contains
`sorry`, `native_decide` or `admit`.

* [L] `_S16L08ConstantOneCounterexample.lean`: `not_dcEnergyBound_mu32_two :
  ¬ DCEnergyBound mu32 2`. It uses the in-tree `DCEnergyCorrection.DCEnergyBound`, and
  `mu32 = univ.filter (· ^ 32 = 1)` is the actual subgroup of `ZMod 449`. The energy
  `rEnergy mu32 2 = 5664` is a `decide +kernel` triple count, transported through
  `rEnergy_two_eq_additiveEnergy`. Arithmetic: `449·5664 − 32^4 = 1494560 > 1379328 =
  449·3·32^2`. This is a small field (`θ ≈ 0.57`). It refutes only the claim that the bound
  holds for every prime and every depth. [C] `s16_l08_small_violation.py` was rerun and
  reproduces its recorded output exactly: no violation for `n ≤ 16`, `p < 4000`; 11 of the 32
  primes `p ≡ 1 (mod 32)` below 4000 violate it, the first being 449. The census is
  consistent with the in-tree depth-two theorem `dcEnergyBound_two_rootsOfUnity`, whose
  hypothesis `12^{φ(n)} < p^2` fails at `n = 32`, `p = 449`.
* [L] `_S16L08ConstantKPeriodBound.lean`, conditional consumers (each takes the constant-K
  wall as a hypothesis; no instance at production size is proved):
  `eta_mul_left`, `card_mul_eta_pow_le_of_dcEnergyBoundWithConstant` (orbit factor `|G|`),
  `eta_sq_le_of_orbit_budget`, `production_worstCase_of_dcEnergyBoundWithConstant`,
  `production_worstCase_depth{7,20,89}`, `production_eta_sq_le_depth89`,
  `production_depthFive_ceiling_of_depth20`. Commit `9616e0bc10` adds
  `production_log_ratio_ge` and `production_nearRamanujan_of_depth89` (section 9).
* [L] new, commit `4f87748778`: `_S16L08CubicTwistDepthTwo.lean`, with
  `cubic_pair_classification` and `linear_pair_violates_cubic` (section 11). Axioms
  `[propext, Classical.choice, Quot.sound]`.

## 8. Which modules depend on the constant-one bound

Scope: every `.lean` file under `ArkLib/` that mentions `DCEnergyBound` or `DCEnergyWall`.
There are 80 such files, not counting this lane's own; 16 are in `ArkLib/Data/` and 64 in
`ArkLib/Research/`. Another 9 files mention only the all-depth wall `WallHolds` (listed below). Classification of the constant-one hypothesis or headline:

* (i) unaffected: it is a hypothesis about one given field, or a theorem proved about one
  field.
* (ii) quantifies over fields or primes, so it is false as stated.
* (iii) could be restated with `DCEnergyBoundWithConstant … K` at no cost: the proof is
  linear in the Wick budget, so the conclusion only gains the factor `K^r` (`K` in `‖η‖²`).

None of these modules was edited.

| Group | Modules | How they use the constant-one bound | Class |
|---|---|---|---|
| Definition | `Data/…/DCEnergyCorrection` | `def DCEnergyBound`; `eta_pow_le_of_dcEnergyBound` | (i), (iii): the K-form exists in `_R240`, `_R376`, `_R390` |
| Proved instances in a regime | `Data/…/DCEnergyBaseCase` (`r = 1`), `DCEnergyRungTwo` (`12^{φ(n)} < p^2`), `DCEnergyRungThree` (`RepThree`), `EnergyBoundImplication` (from `GaussianEnergyBound`), `_G81DeepRungDCRecovery` (`(2r−1)‼ ≥ n^r`, and `|G| = 2` at depth 3), `_FS15SpectralLadderAlmostAllPrimes` (good primes of a family) | theorems concluding `DCEnergyBound` for one field under a hypothesis | (i); consistent with the `F_449` counterexample (rung two needs `12^16 < 449^2`, which is false) |
| Exact reformulations (iff / ⇐ / ⇒ for one field) | `_AssaultV2_CrossFormBridge`, `_AvSOS_CorrectObjectDCRescue`, `_DE_DCSubtractedDeep`, `_G57AllDepthWraparoundDCConsumer`, `_G59CharZeroFloorInsufficiency`, `_G61PureDCGateStrictlyStronger`, `_G78WeightedRelationEmbeddingRigidity`, `_G88CrossOrbitFirstIncidence`, `_G96DepthMomentWeld`, `_G101ExactSignedDepthWeld`, `_G101OrbitClassVarianceNormalForm`, `_G126DisjointCensusGate`, `_R54Depth3PerFrequencyChain`, `_R55Depth3VarianceReformulation`, `_R240GeneralRFoldVariance` (C = 1 part), `_R317DeepShadowCollisionHeadroom`, `_R365CenteredShadowMassWeld`, `_R366CenteredRelationAnomaly`, `_WallBetaPlusOneLocalization`, `_G75RawDeviationVsRelationAnomaly`, `_G89FirstIncidenceWallEquivalence`, `_G135CensusToSupBound` (proof-internal) | `DCEnergyBound G r ↔ (some exact count ≤ budget)` or a sufficient condition for it | (i); (iii) by replacing the budget `(2r−1)‼n^r` with `K^r(2r−1)‼n^r` (`_R240` already does this for its own iff's) |
| Single-depth consumers (period, energy and sup bounds) | `Data/…/DCOptimized`, `DCWorstCaseWiring`, `FourthMomentCLT`, `PrizeEnergyHeadline`, `PrizeSupNormHeadline`, `SupNormBracket`, `CarbonBGKCoreOrbitAndPeriodLaws`, `CarbonBGKM4ConfluentStepanovAndMoments`, `_BGKRenergyRepresentationBridge`, `_N3MomentNotDeadDCEscape`, `PrizeRegimeDCEnergyBridge`, `_R218…`, `_R219…`, `_R220…`, `_R221NonzeroCarrierPrizeEndpoint`, `_R369FourthPowerSaddleRecovery` (`FourthPowerSaddleDCEnergy`), `_R389WickBudgetSupBound` (`dcEnergyBudget_one_iff`) | hypothesis `DCEnergyBound G r` at one depth `r ≥ log q` (or `⌈log q⌉`), conclusion `‖η_b‖² ≤ 2e·n·r` or its corollaries | (i); (iii): `_R240.eta_sq_le_dcOptimizedWithConstant`, `_R376.worstCase_of_dcEnergyBoundWithConstant_*`, `_R389` (`C`-inflated) and this lane's `_S16L08ConstantKPeriodBound` already carry `K` |
| Constant-K forms | `_R240GeneralRFoldVariance`, `_R304OrbitChebyshevDCEnergyConsumer`, `_R376PerFrequencyShadowLogMEndpoint`, `_R390PerFrequencyShadowEnergyConverse` | `DCEnergyBoundWithConstant`, walls with `K` | already (iii) |
| All-depth or depth-window walls for one field | `_MomentOptimizedSupNorm.WallHolds`, `_WallCapstone.WallHolds` (the DOSSIER's named wall), `_TwoSidedCapstone`, `_MomentWallWiringCheck`; production chains `_G129FullDescentBudget` (`hDC` on depths 102…109), `_G133CensusTower` (`dcEnergyBound_of_census_family`: conclusion at every depth up to 110; `hanchor` at depths up to 10), `_FBDepthFourSectorDischarge` (depth 110). `WallHolds`-only files: `_R13HyperplaneSecondMoment`, `_R14SupNormWeakerThanWall`, `_R24FullRungAssembly`, `_R38SexticVarietyInput`, `_R43GaussUnification`, `_R44EtaTower`, `_R87WallGlueBudgetBridge`, `_R88WallGlueOptimizedBudgetBridge`, `_R89MomentWallNaturalBudgetBridge` | `∀ r, DCEnergyBound G r` (or every depth in a window) for the one given field | (i) as logic: they assume the wall for the field in hand. But the all-depth wall is refuted for `(μ_32, F_449)` [L], and at the production shape it fails with model probability about 0.4 per prime [H] (section 4). Every consumer downstream reads one depth, so (iii) costs nothing: assume one depth, or all depths with `K` |
| Quantified over every finite field | `_R389WickBudgetSupBound.UniformSubgroupWickBudget C` (`∀ F d, DCEnergyBudget (μ_d) (wickDepth q) C`), consumer `sup_le_of_uniformSubgroupWickBudget` | (ii) | already refuted in-tree for every `C` (`_R389UniformWickBudgetRefuted.not_uniformSubgroupWickBudget`, by proper subfields) |
| Docstring mention only | `Data/…/GaussPeriodMomentBound`, `GaussPeriodMomentBoundSlack`, `QREnergyCubicLower`, `SecondMomentLowerBound`, `SixTermResultantImproved`; `_A1SOSLadderN16`, `_Attack03DepthGatedWraparound`, `_B6ConnectAll`, `CongruenceSizeBlindNoGo`, `_FErightedgeLDPRateFloor`, `_FS8PerFrequencyAlmostAllPrimes`, `_G100…`, `_G121…`, `_G125…`, `_G128…`, `_G181…`, `_G58AllDepthLedgerReversal`, `_G77…`, `_G97…`, `_NovelTransferOperator2`, `_ProveAssemblyConcreteDC`, `_R15…`, `_R348…`, `LegacyWorkbench` | none | (i) |

Findings (from greps of declaration headers and bodies, after stripping comments):

1. Apart from `UniformSubgroupWickBudget`, no Lean statement in the tree quantifies the
   constant-one bound over primes or fields. Class (ii) is that one def and its consumer,
   and both are already refuted in-tree. The prime-quantified claims are in prose:
   docstrings such as "`A_K ≤ Wick_K` holds at every prime" in `_DE_DCSubtractedDeep` (a
   statement about the characteristic-zero part) and the DOSSIER framing of `WallHolds` as
   the prize wall.
2. The live risk is the all-depth form `WallHolds G = ∀ r, DCEnergyBound G r` (and the
   depth-window hypotheses of `_G129`, `_G133`, `_FBDepthFour`). As stated, these
   hypotheses are about the field in hand, so they are not false. But they are the
   statements that fail for `F_449` [L], for 10% to 35% of primes at `n = 64 … 1024` [C],
   and with model probability about 0.4 at `n = 2^30` [H]. Every consumer reads a single
   depth, so restating them at one depth or with `K` loses nothing.

## 9. How much constant the production consumers tolerate

Convention: `DCEnergyBoundWithConstant G r K` multiplies the Wick budget by `K^r`, so `K`
enters `‖η_b‖²` linearly. At depth `r`, let `C(r) = (q·(2r−1)‼/n)^{1/r}` be the least
budget constant with `q·(2r−1)‼ ≤ n·C(r)^r`. Then [L] `eta_sq_le_of_orbit_budget` gives
`‖η_b‖² ≤ C(r)·K·n` (orbit-sharpened by the factor `|G|`). At `n = 2^30` and
`q ∈ [2^158, 3·2^158]` (both prize primes):

| depth `r` | `C(r)`, `q = 2^158` | `C(r)`, `q = 3·2^158` | `K` tolerated by the `2^51` consumer (`C(r)·K ≤ 2^21`) | near-Ramanujan constant per unit `K`, `C(r)/ln(q/n)` |
|---|---|---|---|---|
| 7 | 1.73·10^6 | 2.02·10^6 | 1.0 (Lean: `production_worstCase_depth7`, `K = 1`) | ~2·10^4 |
| 20 | 1264 | 1336 | 1570 (Lean: `K = 1400`) | 14.9 |
| 40 | 273 | 280 | 7480 | 3.12 |
| 60 | 195 | 198 | 10570 | 2.21 |
| 89 | 178.1 | 180.4 | 11630 (Lean: `K = 11000`) | 2.008 |
| 110 | 182 | 184 | 11420 | 2.045 |
| 160 | 205 | 207 | 10140 | 2.30 |

(Entries marked Lean are instances proved in `_S16L08ConstantKPeriodBound.lean`. The rest of
the table is floating-point arithmetic.)

* The depth-five collision ceiling (`BGKNineBitGap.rEnergy_le_production_ceiling_sharp`)
  consumes `WorstCaseIncompleteSumBound ψ G 2^51`. That is 21 bits above `n`, so a single
  depth anywhere in `[20, 160]` tolerates `K` in the thousands. [L]
  `production_worstCase_depth20` (`K = 1400`), `production_worstCase_depth89`
  (`K = 11000`), `production_depthFive_ceiling_of_depth20`.
* The prize-quality period bound is `GeneralizedPaleyNearRamanujan C ψ G`, i.e.
  `‖η_b‖² ≤ C·n·log(q/n)`. [L] `production_nearRamanujan_of_depth89`: for `|G| = 2^30` and
  `2^158 ≤ q ≤ 3·2^158`, `DCEnergyBoundWithConstant G 89 K → GeneralizedPaleyNearRamanujan
  (2.05·K) ψ G` (axioms `propext`, `Classical.choice`, `Quot.sound`; commit `9616e0bc10`).
  The loss relative to constant one is exactly the factor `K` in `C`. With `K = 1` the
  constant 2.05 is within 2.5% of the Gaussian extreme-value constant 2
  (`max η²/n ≈ 2 ln N`, `N = (q−1)/n`). With the model's 99.9% quantile `K* = 1.045`
  (section 4, [H]) it becomes 2.14; with `K = 1.1` it becomes 2.26.
* So the production consumers tolerate any constant `K` that the model makes plausible. The
  sup-bound endpoint pays exactly `K`. The `2^51` ceiling pays nothing for `K` up to about
  `10^4`. This is a statement about consumers. No `DCEnergyBoundWithConstant` instance at
  `n = 2^30` is proved for any `K`, and the conditional theorems above do not reduce the open
  core.

## 10. Data toward the production regime

### 10.1 Method and how far it reaches

* [C] Integer-exact energies (class-transfer convolution in `s16_l08_dc_fluctuation.py`).
  The first pass covers `n ≤ 1024`. This pass adds `n = 2048, 4096` at depths 1…5 with
  `p ≤ 3.3·10^7` (`θ ≥ 0.44` and `θ ≥ 0.48`). Output:
  `_out_s16_l08_dc_fluctuation.txt` (appended). The `int64` guard `n^R < 2^62` caps the depth
  at 5 for these `n`.
* [C, floating point] Gauss periods computed directly (`s16_l08_periods.py`; float64
  cosines; `p < 2^31` keeps `c·x < 2^62`). Validation against the exact integers at five
  fields up to `n = 4096` gives relative error at most `2.3·10^-14` in `m_r`. In every cell
  the smallest distance `min |m_r − 1|` is at least `10^-6`, so no verdict depends on
  rounding. Depths 2…30. A pseudo-random set of primes `p ≡ 1 (mod n)` per bit size; primes
  just above powers of two are excluded. Each prime gets one draw of the independent-coset
  model (`N` independent samples of `Σ_{i ≤ n/2} 2cos θ_i`), run through the same code.
* **How far below `θ = 0.32` the data reaches.** Only at `n = 64` (down to `θ = 0.196`) and
  `n = 256` (down to `θ = 0.26`), both in floating point. At `n = 2048` and `4096` the floor
  is `θ = 0.359` and `θ = 0.393` (`p < 2^31`). Integer-exact data stops at `θ = 0.32`
  (`n ≤ 1024`, first pass) and `θ ≥ 0.44` (`n = 2048, 4096`). No exact or floating-point
  datum combines production thinness (`θ = 0.12 … 0.19`) with a subgroup larger than 64.
  The production cell has `n = 2^30` and `N ≈ 2^128` cosets. The largest cell here has
  `N ≈ 1.7·10^7`.

### 10.2 Violation rate of constant-one `DCEnergyBound` (some depth in 2…30) against `θ`

| `n` | `log₂ p` | `θ` | primes | observed | model | largest `K*` | violated depths, observed (count of primes per depth) |
|---|---|---|---|---|---|---|---|
| 64 | 15 | 0.410 | 47 | 0.277 | 0.511 | 1.55 | 2…16 |
| 64 | 18 | 0.342 | 331 | 0.139 | 0.474 | 1.93 | 2…30 |
| 64 | 21 | 0.292 | 400 | 0.085 | 0.302 | 1.33 | 2…20 |
| 64 | 24 | 0.254 | 300 | 0.037 | 0.040 | 1.17 | 4…20 |
| 64 | 27 | 0.226 | 200 | 0.020 | 0.025 | 1.09 | 6…20 |
| 64 | 29 | 0.210 | 120 | 0.008 | 0.008 | 1.002 | 14 |
| 64 | 31 | 0.196 | 80 | 0 | 0 | 0.992 | none |
| 256 | 19 | 0.431 | 154 | 0.416 | 0.630 | 1.27 | 2…16 |
| 256 | 22 | 0.371 | 400 | 0.345 | 0.550 | 1.53 | 2…24 |
| 256 | 25 | 0.325 | 300 | 0.217 | 0.503 | 1.34 | 2…24 |
| 256 | 28 | 0.290 | 150 | 0.187 | 0.313 | 1.25 | 4…24 |
| 256 | 31 | 0.260 | 60 | 0.133 | 0.133 | 1.09 | 6…24 |
| 2048 | 22 | 0.509 | 140 | 0.514 | 0.521 | 1.34 | 2…16 |
| 2048 | 25 | 0.447 | 300 | 0.587 | 0.633 | 1.69 | 2…30 |
| 2048 | 28 | 0.400 | 150 | 0.547 | 0.600 | 1.19 | 2…20 |
| 2048 | 31 | 0.359 | 50 | 0.420 | 0.720 | 1.24 | 2…24 |
| 4096 | 24 | 0.509 | 245 | 0.531 | 0.571 | 1.47 | 2…20 |
| 4096 | 27 | 0.451 | 200 | 0.590 | 0.600 | 1.44 | 2…24 |
| 4096 | 31 | 0.393 | 50 | 0.640 | 0.780 | 1.15 | 2…20 |

Readings.

* At fixed small `n` the rate falls as `θ` falls: `n = 64` from 28% to 0 between
  `θ = 0.41` and `0.196`; `n = 256` from 42% to 13% between `0.43` and `0.26`. This is the
  characteristic-zero margin `1 − E0_r/Wick_r ≈ r(r−1)/(2n)`, which at small `n` is large at
  exactly the depths where the fluctuation lives. It does not test production, where the
  margin is about `10^-5`.
* At `n = 2048, 4096` the rate stays at 42% to 64% over `θ = 0.36 … 0.51`, with violations
  from depth 2 up to depth 24.
* The independent-coset model is never below the observation. The ratio observed/model is
  0.43 to 1.0 at `n ≥ 256`. At `n = 64`, `θ ≥ 0.29` the model overestimates by a factor
  1.8 to 3.6, and from `θ = 0.25` down the two agree.
* `K*` (the least `K` with `DCEnergyBoundWithConstant` at all depths 2…30) has its 90%
  quantile at most 1.09 in every cell, and its maximum between 0.99 and 1.93. The maximum
  shrinks as `N` grows at fixed `n`. In cells with few cosets, a single large coset carries
  a whole deep moment.

The model's 0.42 at `n = 2^30`, depths 38…160 (section 4) remains an untested
extrapolation. These cells agree with the model where they overlap, but none has the
production shape. In particular, none has a rare-coset regime that starts beyond depth 40.

Integer-exact census [C] (commit `bd9b300f3b`): 400 primes each, `p ∈ [4·10^6, 3.3·10^7]`.
Fraction of primes violating constant-one `DCEnergyBound` at each depth:

| `n` | `θ` | `r = 2` | `r = 3` | `r = 4` | `r = 5` | model (Monte Carlo), `r = 2 … 5` | largest `m_r = D_r/(p·Wick_r)` |
|---|---|---|---|---|---|---|---|
| 2048 | 0.44–0.50 | 0.465 | 0.450 | 0.443 | 0.438 | 0.51, 0.49, 0.45, 0.40 | 4.58 (`r = 5`, `p = 4171777`) |
| 4096 | 0.48–0.55 | 0.438 | 0.418 | 0.383 | 0.338 | 0.44, 0.43, 0.40, 0.38 | 3.94 (`r = 5`, `p = 4005889`) |

Here the characteristic-zero margin is below 0.5%, and constant one fails at each depth for
34% to 47% of primes. The rates agree with the model to within 0.05. These cells are close to
`θ = 1/2`.

### 10.3 Largest Gauss periods against the Gumbel law

`y = η²/n`, compared with the maximum of `N` independent `χ²_1` values
(`P(max ≤ t) = (1 − erfc√(t/2))^N`) and with the finite-`n` model:

| `n` | `θ` | median `max y`, observed | Gaussian Gumbel median | finite-`n` model median | observed share above the Gumbel 99% point |
|---|---|---|---|---|---|
| 64 | 0.196 | 27.10 | 30.94 | 27.16 | 0 |
| 64 | 0.254 | 19.81 | 21.50 | 19.83 | 0 |
| 256 | 0.260 | 27.61 | 28.38 | 28.05 | 0 |
| 256 | 0.325 | 19.76 | 20.22 | 19.64 | 0.003 |
| 2048 | 0.359 | 23.69 | 24.24 | 23.91 | 0.020 |
| 2048 | 0.400 | 19.87 | 20.09 | 20.10 | 0 |
| 4096 | 0.451 | 17.20 | 17.60 | 17.42 | 0.005 |
| 4096 | 0.393 | 22.83 | 22.81 | 23.57 | 0 |

* The finite-`n` model matches the observed maxima in every cell: the rank statistic
  `P(obs > model)` lies between 0.46 and 0.55 with standard error 0.02 to 0.06.
* The Gaussian Gumbel law overstates the maxima at small `n`, because `y ≤ n` and the tail is
  sub-Gaussian. The overstatement is 12% at `n = 64` and 2% to 3% at `n ≥ 2048`. At
  `n = 2^30` and `y ≈ 180` the finite-`n` correction is negligible.
* No cell shows maxima above the Gumbel law: the share above its 99% point is at most 2% in every cell (expected 1%).
  The largest single value seen is `max y = 34.8` (`n = 256`, `θ = 0.29`; `N ≈ 5·10^5`, where
  `2 ln N = 26.3`).

## 11. The first step of the odd-degree chain: linear solutions that violate the cubic one

Objects: `S(a,b) = Σ_{x∈μ_n} e_p(ax + bx³)` (real, since `−1 ∈ μ_n`); `E_r = (1/p)Σ_a S(a,0)^{2r}`;
`J_r = (1/p²)Σ_{a,b} S(a,b)^{2r}`, the `{1,3}` system count `vinoCount μ_n {1,3} r`;
twisted energies `E_r^{(b)} = (1/p)Σ_a S(a,b)^{2r} = Σ_{linear solutions} e_p(b·Δ₃)`, where
`Δ₃ = Σx_i³ − Σy_i³`. Since `x ↦ x³` permutes `μ_n` (n a power of two), `S(0,b) = S(b,0)`.
Exact identities (analysis, elementary):

    E_r − J_r = #{linear solutions with Δ₃ ≠ 0},     p·J_r = E_r + Σ_{b≠0} E_r^{(b)},
    W_r := E_r − E0_r = p·(J_r − E0_r) − Σ_{b≠0} (E_r^{(b)} − E0_r).

**Exact data** [C] (`s16_l08_cubic_twist.py`, two-dimensional FFT. The moment sums are
recovered as integers with rounding distance below `2·10^-5`. Rerun this pass with a
corrected float tolerance in the identity check, which had stopped the `n = 8` cell, and a
new column. Commit `0a3367bf2d`). 41 fields: `n = 8` (`p ≈ 4500 … 5700`, `θ ≈ 0.24`), `16`
(`p = 337 … 5441`), `32` (`p = 929 … 2273`), `64` (`p = 1601 … 3457`); depths up to 8, 6, 4
and 3 respectively. Here `W2 = J − E0`.

| `n` | depth | cells | `Σ W` | `Σ W2` | share of the wraparound that satisfies the cubic, `ΣW2/ΣW` |
|---|---|---|---|---|---|
| 16 | 3, 4 | 16 | 1.1·10^5, 4.1·10^7 | 0, 0 | 0 |
| 16 | 5, 6 | 16 | 1.3·10^10, 3.6·10^12 | 6.0·10^5, 4.8·10^8 | 4.8·10^-5, 1.3·10^-4 |
| 32 | 2, 3 | 12 | 7680, 8.0·10^6 | 0, 0 | 0 |
| 32 | 4 | 12 | 8.4·10^9 | 2.5·10^6 | 3.0·10^-4 |
| 64 | 2, 3 | 7 | 4.0·10^4, 1.8·10^8 | 0, 6.9·10^4 | 0, 3.8·10^-4 |

(`n = 8`: the wraparound is zero below depth 7 and `W2 = 0` throughout.) So at least 99.96%
of the wraparound solutions violate the cubic equation. `J_r` equals the characteristic-zero
count up to `W2 ≤ 4.5·n^{2r}/p²`, while `W ≈ 0.9·n^{2r}/p` at `n ≥ 32`.

[L] At depth two this is a theorem. `cubic_pair_classification` (in
`_S16L08CubicTwistDepthTwo.lean`) says: in any field with `3 ≠ 0`, `a+b = c+d` and
`a³+b³ = c³+d³` force `(c,d) = (a,b)`, `(c,d) = (b,a)`, or `a+b = 0 = c+d`. For symmetric
`G ∌ 0` in characteristic not 2 or 3, these trivial solutions number `3|G|²−3|G| = E0_2`
(counted on paper, not formalized). So `J_2 = E0_2` in every such field, and
`E_2 − J_2 = W_2`. The whole depth-two excess is in the first chain step.

**What bound on the mixed sum gives which saving** (analysis):

1. A sup bound `M = max_{b≠0, a} |S(a,b)|` gives, by Parseval in `a`
   (`Σ_a S(a,b)² = pn`), `J_r ≤ E_r/p + n·M^{2r−2}`. That is an upper bound on the smaller
   count `J_r`. Since `J_r ≤ E_r` always, it says nothing about `E_r`.
2. An upper bound on `E_r` from the chain must come through
   `E_r = p·J_r − Σ_{b≠0} E_r^{(b)}`. With `E_r^{(b)} ≥ 0` this gives `E_r ≤ p·J_r`. That is
   the transfer `E ≤ q^{|D'|}·J` ([L] `vinoCount_le_card_pow_mul`), and it loses a factor
   `p`. With a pointwise lower bound `E_r^{(b)} ≥ E0_r − δ` for all `b ≠ 0`, it gives
   `W_r ≤ p·W2_r + (p−1)·δ`. [C] The true `δ` makes the right side 20 to 5000 times `W_r`:
   the column "pointwise loss" ranges over 20 … 1200 at `n = 16, 32, 64` with `θ ≥ 0.37`,
   over 900 … 3700 at `n = 16`, `θ ≈ 0.33`, and is about `p` at `n = 8`. The loss grows with `p`.
   The twisted energies fluctuate around `E0_r` with standard deviation 1% to 18% of `W_r`,
   so only their average over `b` carries information, and that average is the identity.
3. Hence no bound on `S(a,b)` alone gives any saving on `E_r`. What is needed is the
   statement that the cubic twists `e_p(b·Δ₃)` cancel, on average over `b ≠ 0`, to within
   `o(W_r/p)`. That is the identity, not a reduction of it. The first chain step moves no
   mass: `J_r ≈ E0_r`, and the obstruction `E_r − J_r ≈ W_r` is the original problem.

**Known estimates at `θ < 1/4`** (analysis; literature recalled, not re-checked this
session). `S(a,b)` is a sparse-polynomial sum over a subgroup. Writing `x = y^t`,
`t = (p−1)/n`, turns it into a complete sum of `a·y^t + b·y^{3t}` over `F_p^×`. Bourgain's
Mordell-type estimate (sum-product, 2005) applies when `gcd(t, p−1)`, `gcd(3t, p−1)` and
`gcd(2t, p−1)` are below `p^{1−ε}`. Here they are about `p^{1−θ}`, so it gives
`|S(a,b)| ≤ n·p^{−δ}` for every fixed `θ > 0`, with `δ = δ(θ)` tiny and far from
square-root. By item 1 this bounds only `J_r`, and with a `p^{−δ}` saving it reaches the
Wick scale only when `2δ ≳ θ`, which `δ(θ)` does not give. Stepanov-type bounds
(Heath-Brown–Konyagin) concern the linear sum and need `n > p^{1/4+ε}` for their best
range. So no known estimate gives a usable bound on the first chain difference at
`θ < 1/4`, and by items 2–3 none on the mixed sum alone could.

## Refuted routes (with the obstruction)

1. Lewko's theorem as a black box for `μ_n ⊂ F_p`: hypotheses fail (prime field), and the
   transfer `E_s ≤ q^{k-1} J_{s,k}` makes any bound of that shape vacuous ([L]).
2. Higher-degree systems on `μ_n` as a source of curvature: the system is exactly diagonal from
   degree `n-1` on ([L]) and gains coset-union solutions before that.
3. Lewko's flattening method in a prime field: equals sum-product flattening, saving `p^{-δ}`.
4. Efficient congruencing along the 2-adic tower: no translation-dilation invariance, no
   `p`-adic hierarchy; exact doubling constants show no contraction ([C]).
5. Chebyshev over primes with Poisson variance for the constant-one target: `t_r < 1` from
   `r = 45` on at the production shape ([H]), and 10% to 35% of primes fail in exact censuses at
   `n = 64 … 1024` ([C]).
6. Constant-one `DCEnergyBound` at every depth as the production target: heuristically a 0.4
   event per prime ([H]).
7. Complete-sum algebraic geometry (2609.13891) and the circle method for quadratic systems
   (2611.40098): no mechanism at `θ < 1/2`.
8. Two-source extractor reformulation: identical to the moment method.
9. Constant-one `DCEnergyBound` for every prime and depth: false. [L]
   `not_dcEnergyBound_mu32_two` (`μ_32 ⊂ F_449`, depth 2, small field). [C] rates of 13% to
   64% at `n = 256 … 4096`, `θ = 0.26 … 0.51` (section 10).
10. The first odd-degree chain step as a source of saving: no bound on
    `Σ_{x∈μ_n} e_p(ax+bx³)` reaches `E_r`. A sup bound controls only `J_r ≤ E_r`. Pointwise
    lower bounds on twisted energies lose a factor 20 to `p` ([C]). Bourgain's Mordell-type
    estimate saves only `p^{-δ}` ([A]). At depth 2 the `{1,3}` count is exactly
    characteristic-zero ([L]), so the whole excess sits in this step.

## Ranked open leads

1. Retarget the wall to `DCEnergyBoundWithConstant` at a single depth (or with `K ≈ 1.1` at
   all depths). The Lean consumers are ready: `production_nearRamanujan_of_depth89` gives
   near-Ramanujan constant `2.05·K`, and the `2^51` ceiling tolerates `K` up to about `10^4`.
   The open input is unchanged: a constant-`K` energy bound at `n = 2^30`, at one depth near
   89, for the two primes. The data in section 10 support `K ≤ 1.1` only in cells far from
   production. The next test would need `p ≥ 2^40` with `n ≥ 2^12` (128-bit products and
   about `p/2` cosine evaluations per prime), which is beyond this box.
2. The unproved band `0.010 < K/n < 0.098` for ternary vectors with `K` consecutive vanishing
   power sums (section 6). Unchanged and untested here.
3. The odd-degree chain beyond the first step: demoted. The first difference carries
   essentially all of the excess (section 11), so later steps have nothing left to save.
