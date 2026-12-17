STATUS: IN PROGRESS

# Lane 13 report: Nagata-type multiplicity bounds, Gröbner specialization, curves

Branch `claude/pp1216-l13-curves-groebner-multiplicity`. Nothing here moves a production
threshold or narrows a bracket of targets (A), (B) or (C). The lane produced one new
unconditional theorem at the region level of the (already dead) rate-1/2 strip route, two
bookkeeping no-go lemmas, and four exact probes with prime sweeps. Everything else is a refuted
route with its obstruction.

Evidence labels: [L] axiom-clean Lean in this branch, [C] exact computation with recorded
output, [A] written argument only (no artifact; not an advance under the honesty contract).

## 1. What is proved (Lean, unconditional unless marked)

`ArkLib/Research/ProximityGap/Frontier/_S16L13PullbackSyzygyGap.lean` (commit `c9e1dfc321`).
All `#print axioms` lines read `[propext, Classical.choice, Quot.sound]`.

| Theorem | Statement | Status |
|---|---|---|
| `hasSyz_expand_iff` | For any field `K`, `m > 0`, `f g h : K[X]`: the pulled-back triple `(f(X^m), g(X^m), h(X^m))` has a nonzero syzygy of product degree `≤ D` iff `(f, g, h)` has one of product degree `≤ D / m`. | unconditional |
| `minSyz_expand` | The least syzygy product degree scales exactly: `δ₁(pullback) = m · δ₁`. | unconditional |
| `pullback_gap_scaling` | For three polynomials of degree `d` with least syzygy degree `δ`: the pullbacks have degree `m d`, least syzygy degree `m δ`, and `3(md) - 2(mδ) = m(3d - 2δ)` (the generator gap is multiplied by `m`). | unconditional |
| `expand_dvd_X_pow_sub_one`, `isCoprime_expand` | Pullback keeps "pairwise coprime divisors of `X^N - 1`" and lands in divisors of `X^{mN} - 1`. | unconditional |
| `hasSyz_of_dimension_count` | Three polynomials of degree `d` have a syzygy of product degree `D` once `D + 1 < 3(D - d + 1)`. | unconditional |
| `middle_band_occupied_of_independent_cubics` | If three cubics have no constant syzygy, their pullbacks under `X ↦ X^4` have degrees `(12,12,12)` and least syzygy degree exactly `16`; `12 < 16 ≤ 36/2 - 2`, i.e. `SYZ59.middleBand 12 12 12 16` (gap 4, `ι = 2`). | conditional on the stated hypothesis `¬ HasSyz f g h 3` (linear independence of the three cubics), which is not discharged in Lean for a concrete triple |

`ArkLib/Research/ProximityGap/Frontier/_S16L13CurveBookkeepingNoGo.lean` (commit `dbc0fbafca`).

| Theorem | Statement | Axioms |
|---|---|---|
| `weil_error_exceeds_budget` | `0 < q < 2^258 → (q / 2^128)^2 < 4 q`: the Hasse–Weil error term `2g√q` of any curve of genus `g ≥ 1` exceeds the whole budget `⌊q/2^128⌋`. | `propext, Classical.choice, Quot.sound` |
| `split_pencil_delta_budget` | `3d ≤ N → 3·d(d-1) ≤ 2·(N-1)(d-1)`: on the bidegree-`(N,d)` image of `x ↦ (f(x), x^N)` the three `d`-fold points of a split pencil never exceed the delta-invariant budget; adjunction is weaker than counting sites on the line `x^N = 1`. | `propext, Quot.sound` |

Both are integer inequalities recording why a route fails; neither is progress on a threshold.

## 2. Exact probes (scripts and recorded outputs under `scripts/probes/`)

| Probe | Output | What it measures |
|---|---|---|
| `s16_l13_syz_census.c`, `s16_l13_syz_census_run.sh`, `s16_l13_syz_census_extra.sh`, `s16_l13_syz_census_trim.sh` | `_out_s16_l13_syz_census.txt`, `_out_s16_l13_syz_census_extra.txt` | Exhaustive histogram of `δ₁` over all unordered triples of pairwise disjoint `d`-subsets of `μ_n ⊂ 𝔽_p`, for `(n,d)` = (12,3), (12,4), (16,3), (16,4), (16,5), (18,6), (20,6), (21,7), plus the runs listed in §2.1, sweeping `p` up to `≈ 2^31` |
| `s16_l13_syz_dump_classify.py` | (see §2.1) | Rotation-symmetry class of every non-generic triple at the largest prime |
| `s16_l13_pullback_check.py` | `_out_s16_l13_pullback_check.txt` | The pullback law on random triples (8 parameter sets × 5 primes × 40 triples, 0 violations); the occupants `(12,12,12;16)` on `μ_64`, `(24,24,24;32)` on `μ_128`, `(48,48,48;64)` on `μ_256` at four primes each up to `≈ 2^31`; the Hilbert-function reading of the Kudo–Yokoyama criterion |
| `s16_l13_gs_seshadri.py` | `_out_s16_l13_gs_seshadri.txt` | Least weighted degree `D_m(w)` of a multiplicity-`m` interpolant through `(x, w(x))`, `x ∈ μ_16`, `k ∈ {2,4,5}`, `m ≤ 3`, for random and monomial words, 7 primes |
| `s16_l13_codeword_extremality.py` | `_out_s16_l13_codeword_extremality.txt` | The closed form for the interpolant dimension at a codeword and the inequality `dim(w) ≤ dim(codeword)` on monomial spaces (1620 checks, 6 primes, 0 failures) |

### 2.1 Census: counts that are stable from some prime on

Rank over `𝔽_p` is at most rank over `ℚ(ζ_n)`, so a zero count at one prime proves a zero count
in characteristic 0 [C, rigorous]. Nonzero counts that agree at the three largest primes are
reported as the characteristic-0 values, but that identification is evidence, not proof.

| `(n, d)` | triples | generic `δ₁` | stable histogram `δ₁ : count` (largest primes tested) | below-generic counts at smaller primes |
|---|---:|---:|---|---|
| (12, 3) | 61,600 | 4 | `3:16` | floor 600 at 13, 40 at 37 and 73; 16 at 61 and from 97 on |
| (12, 4) | 5,775 | 6 | `4:8`, `5:0` | `δ₁ = 5`: 372 at 13, …, 36 at 193, 24 at 241, 12 at 337; 0 at 157, 229, 277, 313 and from 10009 on |
| (16, 3) | 3,203,200 | 4 | `3:64` | floor 16,192 at 17, 160 at 97, 128 at 193 (five primes tested) |
| (16, 4) | 10,510,500 | 6 | `4:72`, `5:4256` | floor 4080 at 17, 104 at 97 and 113, **136 at 337**; `δ₁ = 5`: 4720 at 10177 |
| (16, 5) | 2,018,016 | 7 | all generic | `5:16` at 17; `6:` 7680 at 17, 352 at 97, 96 at 113, 384 at 193; none from 241 on |
| (18, 6) | 2,858,856 | 9 | `6:4`, `7:0`, `8:11232` | `δ₁ = 7`: 522 at 19, 120 at 37, 36 at 73, 24 at 109, 0 from 127 on; `δ₁ = 8`: 11,268 at 99991 and 1000081 |
| (20, 6) | 543,182,640 | 9 | `6:0`, `7:0`, `8:118540` | floor 70 at 41, 20 at 61; `δ₁ = 7`: 9540 at 41, 3360 at 61, 480 at 101, 260 at 181, 0 at 241 and 281, **60 at 401**, 0 from 421 on; `δ₁ = 8`: 119,060 at 1000081 |
| (21, 7) | 66,512,160 | 10 | `7:1`, `8:0`, `9:189` | `δ₁ = 8`: 105 at 43, 0 from 127 on; `δ₁ = 9`: 378 at 1009 |

Runs still in progress when this version was written: (24, 8) at one prime and (20, 5) at three primes.

Readings:

* **The "first open middle slot" `(6,6,6;7)` is empty in characteristic 0 on `μ_18` and `μ_20`**
  [C, rigorous by the rank inequality]. On `μ_20` the count is 9540 at `p = 41` (the SYZ71/72
  field), 3360 at 61, 480 at 101, 260 at 181, 0 at 241 and 281, **60 at 401**, and 0 at 421 and
  at every larger prime tested. The `𝔽_41` occupant recorded in the no-go map (D6) is a
  small-field coincidence. The reappearance at `p = 401 > n²` after two empty primes is a
  concrete instance of the small-field discipline: the expected number of accidental triples
  is about `#triples / p^{codim}` (here `5.4·10^8 / p^3`), which is below one only for
  `p ≳ 800`.
* **Accidental split pencils** (floor-attained triples, `δ₁ = d`) exist well above `n²`:
  on `μ_16`, `d = 4`, the count is 72 from `p = 193` on, except 136 at `p = 337`. So the ideal
  generated by the maximal minors of a non-split configuration can have prime factors above
  small primes; no "valid away from 2" argument can prove the transfer of the characteristic-0
  split-pencil classification for all configurations.
* `d = 5` on `μ_16`: no non-generic triple at any `p ≥ 241` tested, in agreement with the
  in-tree characteristic-0 classification (odd part of `d` in `{1, 3}`).
* In every exhaustive case (`n ≤ 21`) the middle band is empty in characteristic 0. The
  pullback law shows this stops at `d = 12`.

Rotation-symmetry classes of the non-generic triples at the largest prime
(`s16_l13_syz_dump_classify.py`; `m_inv` is the largest `m` with all three sets unions of cosets
of `μ_m`, so that the triple is a pullback under `x ↦ x^m`):

| `(n, d)` | `δ₁` | pullbacks (`m_inv > 1`) | primitive (`m_inv = 1`) |
|---|---:|---:|---:|
| (16, 4) | 4 (floor) | 40 | 32 |
| (16, 4) | 5 | 0 | 4256 |
| (18, 6) | 6 (floor) | 4 | 0 |
| (18, 6) | 8 | 279 | 10,953 |

The 279 pullbacks at `(18, 6; 8)` are exactly the `280 - 1` non-floor cubic triples on `μ_9`
pulled back under `x ↦ x^2` (gap `1 → 2`), as `minSyz_expand` predicts. Primitive exceptional
triples exist in codimension one (`δ₁` one below generic), which the parity-corrected target
allows; the census found no primitive triple in the middle band in characteristic 0.

## 3. Per-paper table

| Paper | Mechanism | In-repo object | What was tried | Outcome |
|---|---|---|---|---|
| 2612.18883 (elementary Nagata, all characteristics). Proofs of Props. 2.2 and 2.4 read and checked; Sections 3–4 (formal cubic, transverse perturbation) read, not re-derived. Its Lean development was not inspected. | Upper bound on interpolants at generic points by specialization to a collinear configuration, where the conditions are `P(x)^{m-a} ∣ Q_a(x)`, plus an exponent triangle | Guruswami–Sudan interpolation at `(x, w(x))`; `GSJohnsonWall.lean`; the beyond-Johnson band of `_S2PuncturedJohnsonDischarge.lean` | (i) Transfer the degeneration to a received-word configuration. (ii) Reformulate uniform-multiplicity interpolation as a multi-point Seshadri problem on `ℙ(1,1,k-1)` and classify words admitting beyond-Johnson interpolants. | (i) Refuted as a source of bounds: the only family preserving monomial spaces is `w ↦ s·w`, whose limit is the codeword configuration, the worst case. The transferred bound is `Σ mult ≤ n·deg_y Q`, which is trivial [A; inequality and closed form checked, C]. (ii) A uniform-multiplicity interpolant at an agreement `t ≤ √(n(k-1))` forces an irreducible curve through the configuration with `Σ mult / wdeg > n/t ≥ √(n/(k-1))` (mediant inequality) [A]. On `μ_16`, no random word is superabundant for `p ≥ 97` and `m ≤ 3`, and a monomial word is submaximal exactly when it lies on a binomial curve of weighted degree below `√(n(k-1))` [C]. This restates the wall I1 of the no-go map; it gives no bound past Johnson. |
| 2611.39419 (Kudo–Yokoyama, specialization of Gröbner bases). Theorem 3.1 and Corollary 3.7 read as stated; proofs read at the level of the introduction's outline. | If the special fibre has the generic Hilbert function through degree `D` and a weakly reverse lexicographic initial ideal, the reduced Gröbner basis specializes through degree `D` | F1 face: μ-basis degrees `(δ₁, δ₂)` of `(W_AB, W_AC, W_BC)` (SYZ61–SYZ65, SYZ53, SYZ59, SYZ69) | Apply the criterion to the specialization of three generic binary forms to divisors of `X^n - 1` | For three forms in two variables the Hilbert function is determined by `(a,b,c,δ₁)`, so "same Hilbert function as generic" is the statement `δ₁ = ⌊S/2⌋` itself: the criterion gives no leverage [A; equivalence checked on examples, C]. The specialization is unsafe in a field-uniform way: `minSyz_expand` [L] gives gap `m·g` for every pullback, hence middle-band occupants `(12·2^j, …; 16·2^j)` on `μ_{64·2^j}` in every characteristic (hypothesis verified numerically, C). The criterion's actual direction (special fibre good ⇒ generic fibre good, including reduction mod `p`) is the rank inequality used in §2.1. |
| 2609.19546 (new maximal curves). Abstract and introduction read. | Curves attaining Hasse–Weil over `𝔽_{q^{2n}}` | Curve reformulations of bad sets; point counts on `μ_n` | Bookkeeping at prize shape | No transfer: maximal curves live over square fields; and for every `q < 2^258` the error term `2g√q`, `g ≥ 1`, already exceeds the budget [L, `weil_error_exceeds_budget`]. Counting `x ∈ μ_n` through the cover `x = t^{(p-1)/n}` has genus of order `(p-1)/n ≥ 2^128`. |
| 2610.13279 (Artin–Schreier curves of prescribed `p`-rank). Abstract and Theorem 1.1 read. | Existence of `y^p - y = f(x)` with given genus `(p-1)N/2` and `p`-rank | none | Bookkeeping | No transfer: genus scales with the characteristic, which is at least `2013265921` on a prize field; no additive-character object of that kind occurs in the rank criteria. |
| 2405.12020 (Brion, equivariantly normal varieties). Abstract and contents read. | Actions of finite (diagonalizable) group schemes; equivariant Riemann–Roch on curves | The `μ_m`-action on `μ_n` by rotation | Used the character decomposition of `K[X]` over `K[X^m]` | For `m` prime to the characteristic this is the classical isotypic splitting; it is exactly the residue-class section argument proving `hasSyz_expand_iff`. Nothing beyond that transfers. |
| 2612.19804 (impure quantum LRC codes from affine variety codes). Abstract read. | Footprint (standard-monomial) bound on the number of points of a zero-dimensional ideal | Root counting in the interpolation step | Compared with the Guruswami–Sudan root bound for `⟨P(x), Q, y - c(x)⟩` | Identical to the existing weighted-degree root bound on a Reed–Solomon point set; no gain. Not probed further. |

## 4. Refuted routes and their obstructions

1. **Degeneration (Nagata-style) upper bounds for received-word configurations.** Obstruction:
   semicontinuity runs the wrong way; the codeword configuration maximizes the interpolant space
   on every monomial-spanned space. Closed form at a codeword on the weighted triangle:
   `Σ_{b ≤ D/e} max(0, D - e b - n·max(m - b, 0) + 1)`, `e = k - 1` [C].
2. **Intersection numbers on the blow-up of the Hirzebruch surface.** The Gram matrix of a list
   is `e·J - M` with `M` the overlap matrix; the Hodge index theorem says no more than `M ⪰ 0`,
   which is the Johnson argument (filter item 1 of the no-go map) [A].
3. **Kudo–Yokoyama criterion for F1.** Vacuous in two variables (it is the balance statement),
   and the specialization is unsafe by the pullback law [L].
4. **Parity-corrected near-balance at the region level.** False in every characteristic for
   every `d = 12·2^j` on `μ_{64·2^j}` (and for all `m ≥ 4`, `d' ≥ 3` odd), by
   `pullback_gap_scaling` [L] and the numerical hypothesis check [C]. This extends D1 and D6 of
   the no-go map from the floor-attained coset family and one `𝔽_41` sample to a field-uniform
   family with every gap `2^j ≥ 4`. It says nothing about realizability by an MCA stack.
5. **Weil-type counts at prize shape.** `weil_error_exceeds_budget` [L].
6. **Adjunction for split pencils.** `split_pencil_delta_budget` [L]: the genus bookkeeping of
   `x ↦ (f(x), x^N)` returns only `3d ≤ 2N - 2`, weaker than `3d ≤ N`.
7. **Trivariate interpolation through `(x, u₀(x), u₁(x))` for MCA.** Counting needs weighted
   degree `≈ m(n e²)^{1/3}`; forcing an interpolant to contain the plane of a bad scalar by a
   Nagata-type bound on its `t` sites needs degree `< m√(t e)`; together `t > n^{2/3} e^{1/3}`,
   i.e. radius `1 - ρ^{1/3}`, which is inside Johnson [A].
8. **"Away from 2" integral transfer of the split-pencil classification.** Counterexample:
   accidental floor triples on `μ_16`, `d = 4`, at `p = 337` (and at 17, 97, 113) [C].

## 5. Open leads, ranked

1. (Low value for the prize; cheap.) Discharge the hypothesis of
   `middle_band_occupied_of_independent_cubics` in Lean for one explicit triple over one field
   containing `μ_64` (for example `𝔽_193`), making the occupant unconditional there. The census
   gives 3,203,136 of 3,203,200 cubic triples on `μ_16` independent in characteristic 0.
2. (Speculative.) Census evidence suggests: in characteristic 0 every middle-band triple on `μ_n`
   is a pullback (`m_inv > 1`). True for all `n ≤ 21` exhaustively (the band is empty there).
   A proof would classify the region-level exceptions of F1, but F1 is not on any live route.
3. (Speculative, not started.) Site-adapted multiplicities read as weighted Seshadri constants:
   the certificate direction `m̂` must have `⟨m̂, 1_S⟩ > √(k-1)` for each list support `S`. The
   0/1 case is the punctured Johnson bound of `_S2PuncturedJohnsonDischarge.lean`; the no-go map
   (S4, I5) leaves non-uniform orders open and lane 13 found no new handle on them.

## 6. Reproduction

```sh
gcc -O2 -fopenmp -o s16_l13_syz_census scripts/probes/s16_l13_syz_census.c
scripts/probes/s16_l13_syz_census_run.sh ./s16_l13_syz_census
python3 scripts/probes/s16_l13_pullback_check.py
python3 scripts/probes/s16_l13_gs_seshadri.py
python3 scripts/probes/s16_l13_codeword_extremality.py
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L13PullbackSyzygyGap.lean
scripts/pg-iterate.sh ArkLib/Research/ProximityGap/Frontier/_S16L13CurveBookkeepingNoGo.lean
```
