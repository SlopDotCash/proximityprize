STATUS: EXHAUSTED

# Lane 08 (vinogradov-decoupling): report

Scope: the deep DC-subtracted additive energy of `μ_n ⊂ F_p^×`, `n = 2^m`, at depth
`r ~ log p` (the open window of `ArkLib/Research/ProximityGap/Frontier/_G81DeepRungDCRecovery.lean`),
read through arXiv 2611.34837, 2611.39850, 2611.40098 and 2609.13891.

Nothing in this report closes a prize target. The Paley/BGK core is exactly as open as before.
Evidence labels: [L] kernel-checked Lean in this branch, [C] exact computation with a script and
a recorded output, [H] heuristic model. Statements about the four papers are my reading of
unverified external claims.

Notation: `E_r(p) = rEnergy μ_n r`, `E0_r` its characteristic-zero value (closed `2r`-step walks
in `ℤ^{n/2}`), `Wick_r = (2r-1)‼ n^r`, `D_r(p) = p E_r(p) - n^{2r} = Σ_{b≠0} η_b^{2r}`.
`DCEnergyBound μ_n r` is `D_r(p) ≤ p·Wick_r`.

## Files

| File | Content |
|---|---|
| `ArkLib/Research/ProximityGap/Frontier/_S16L08VinogradovSubgroupSystems.lean` | [L] 13 theorems, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/probes/s16_l08_deep_energy.py`, `_out_s16_l08_deep_energy.txt` | [C] exact deep energies by ideal-lattice enumeration, `n = 8, 16` |
| `scripts/probes/s16_l08_dc_fluctuation.py`, `_out_s16_l08_dc_fluctuation.txt` | [C] exact censuses `n = 64 … 1024`, tower doubling constants; [H] production table and model Monte Carlo |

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

## Ranked open leads

1. Retarget the deep-rung wall to `DCEnergyBoundWithConstant` with a fixed `K > 1` (or to the
   single consumer depth) in every downstream statement that currently asks for constant one at
   all depths. Test: exact energies at `n = 2048, 4096` with `p` up to `2^{31}`, depths where the
   variance is carried by rare cosets, compared with the simulated i.i.d. rate; and a direct
   census of the top Gauss periods `max_b η_b^2/n` against the Gumbel law.
2. The odd-degree ideal chain `𝔭_1 ⊃ 𝔭_1𝔭_3 ⊃ … ⊃ (p)`. The wraparound excess is the sum of the
   successive differences `J_s^{D_k} - J_s^{D_{k+1}}`. A bound for the first difference (solutions
   of the linear equation that violate the cubic one) is a two-parameter exponential-sum
   statement about `Σ_{x ∈ μ_n} e_p(ax + bx^3)` and is the natural place where a higher-degree
   input could enter without paying `q^{k-1}`. No estimate is known to me; untested.
3. The unproved band `0.010 < K/n < 0.098` for ternary vectors with `K` consecutive vanishing
   power sums. A weight-sensitive norm bound (`K log p > (n/2) log w` for symmetric difference
   of weight `w`) would settle low-weight differences; whether this is already in the tree was
   not checked.
