STATUS: PARTIAL — step 1d formalised (one cubic top charge, no factorization hypothesis); production at 339,297,731 / 582,159,338 / 744,433,326 / 852,074,255 (+1.13M / +1.62M / +1.60M / +1.38M over the large-profile floors), all axiom-clean

# Lane 30 — steps 1b and 1e of the shortened-jet MCA chain (monomial-region-embedding)

Evidence labels: **[L]** axiom-clean Lean theorem on this branch (`#print axioms` = `propext,
Classical.choice, Quot.sound`, no `sorry`, no `native_decide`); **[P]** probe (script + recorded
output); **[A]** analysis only. No cell closes; every result is a floor.

## Result

`S16L30RegionProduction.production` [L] (`_S16L30RegionProduction.lean`): for every prime
`P_BLS ≤ p < 2^256` and every smooth domain `D`, the MCA answer `e` at tolerance `2^-128` satisfies
`safe j + 1 ≤ e ≤ CubicParentMca.ceiling j`, with

| Rate | lane 27 best (`S16L27PinnedShiftedProduction.safe`) | lane 30 `safe` | gain | profile |
|---|---:|---:|---:|---|
| 1/2 | 335,774,564 | 335,959,853 | +185,289 | shaped = cubic-parent |
| 1/4 | 577,781,914 | 578,055,009 | +273,095 | cubic-parent |
| 1/8 | 740,334,393 | 740,684,153 | +349,760 | shaped |
| 1/16 | 848,899,590 | 849,317,017 | +417,427 | shaped |

`gain` states these differences [L]. The gain did **not** shrink when
moved onto lane 27's shifted/shaped chain: the first probe on lane 27's original chain predicted
+185,375 / +273,316 / +349,475 / +420,181 (per-stage index), the Lean floors give the gains above
over lane 27's improved floors. `all_width` gives the same counts at
every interleaving width. This is a floor; it does not formalise the note's headline
340,291,878 / 583,491,433 / 745,437,551 / 852,680,510 (that needs 1d and 1e, below).

On these profiles the **interpolation count is now the binding constraint**: the floors are
within 12,565 / 20,343 / 25,511 / 29,287 errors of the least threshold at which the Lean rank
tables interpolate at all (`interpolation alone` in the probe output). Further gains on the
existing Lean profiles therefore need a better interpolation count, not a better price.

## Task 1 — what 1b must deliver, and what is proved

Lane 27's `fixed_center` uses only three geometric inputs about the joint exponent set `σ'`:
the challenge powers for linear slices, `affineDegree` of the pulled-back initial hypersurface
together with its minimal-primes sum, and a degree-`l` lift of every shortened cut. So 1b needs
**no projective Bézout**, only those three inputs for the index-capped region. Proved [L]:

`_S16L30RegionExponents.lean` (commit 2783d7ff3b):
- `region a B c = {m_Z ≤ a, b₀+b₁+b₂ ≤ B, b₁+2b₂ ≤ c}`, finite, closed under `+`, `N • region ⊆
  region (aN) (BN) (cN)`.
- `split_exponent` / `exists_monomial_lift` / `exists_lift`: for `2g ≤ B`, every polynomial
  supported in `region (l a) (l B) (l·2g)` is `monomialMap` of a polynomial of total degree `≤ l`
  (integer decomposition, greedy split). The index cap must be **even**: for an odd cap the
  decomposition fails (cap 1, `l = 2`: `Y₂` has index `2 ≤ 2·1`, but no sum of two exponents of
  index `≤ 1` contains `Y₂`).
- `ncard_region`: `|region a B (2G)| = (a+1)(G+1)²(B+1−G)` for `2G ≤ B`.
- `affineHilbertFunction_comap_region_add_le`, `natDegree_affineHilbertPolynomial_comap_region`
  (= 3), `affineDegree_comap_region_le`: a nonzero `p` supported in `region h t (2w)` pulls back
  along `region α β (2g)` (`0 < α`, `0 < g`, `2g ≤ β`, `2g < β ∨ t ≤ 2w`) to an ideal of affine
  degree `≤ regionDegree α β g h t w = 6(h g²(β−g) + α g(2wβ + tg − 3wg))`, the cubic coefficient
  of the exact lattice-count difference; `sum_affineDegree_minimalPrimes_comap_region_le`.

`_S16L30RegionCut.lean` (cab238f7d5):
- `numeratorOver`, `commonOver`, `sepOver`: lane 27's `WeightedPinnedTaylor` weight bounds over a
  coefficient algebra (the joint numerators live over `E[Z]`).
- `jointCut_mem_region`: the cleared cut with `l` Taylor coefficients of a second-order stage of
  index `≤ W` lies in `region (l·max 1 (2h)) (l·unitCost v) (l·2·max 1 (W−1))` (index `≤
  l(2(W−2)+1)` from `WeightedPinnedTaylor` with weights `(0,1)`, Z/jet degree from lane 27).
- `jointInitialJetEquation_mem_region`: the initial equation lies in `region h v (2⌈W/2⌉)`.

`_S16L30RegionCount.lean`: `fixed_center_region`, lane 27's `fixed_center` for second-order
stages in the region embedding, bound `stageDegree v h W · (kn/A)³`.

## Production chain (lead 2)

`_S16L30RegionStage.lean`: `regular_exceptional_region` (generic order `r` with `r = 2`).
`_S16L30RegionChain.lean` (46c918b647):
- `IndexStays Q W z` (surviving monomials have index `≤ W − 2z` after `z` top derivatives),
  `IndexStays.step`, `index_presentation`, `index_map_le`.
- `certificate_with_index`: `CubicParentSlots.certificate_with_height` plus `IndexStays cert.Q W
  0` (the source columns satisfy `fullDerivativeJetWeight ≤ W`).
- `stageCharge`: a second-order stage pays `topDegree v h W · price³`, the least of the
  bidegree degree and `stageDegree` over all admissible upper bounds (`sInf`; no monotonicity of
  the region degree is needed); lower orders keep lane 27's price.
- `certificate_exceptional_region`, `line_of_stage_budget_region`, `chain_bound_region` (lane
  27's shifted chain plus the index invariant), integer charge `pcostRegion`.
`_S16L30RegionCubic.lean` (bec6ce48da), `_S16L30RegionShaped.lean` (749d842c43): constants,
`counts`/`price_le`/`escape`/`payment` by `decide +kernel`, `recover`, `safety`.
`_S16L30RegionProduction.lean`: `safe`, `gain`, `safety`, `all_width`, `production`.

Constants (probe `scripts/probes/s16_l30_region_shifted_scan.py`, output
`_out_s16_l30_region_shifted_scan.txt` [P], decided in Lean [L]):

| Rate | profile | A | H | Rc |
|---|---|---:|---:|---:|
| 1/2 | shaped | 737,781,971 | 107,813 | 781,342,965 |
| 1/4 | cubic-parent | 495,686,815 | 95,771 | 581,476,787 |
| 1/8 | shaped | 333,057,671 | 94,239 | 432,703,405 |
| 1/16 | shaped | 224,424,807 | 89,239 | 321,076,779 |

The probe's `exact` mode (per-stage index `max_{b≥z}(f_b+2b) − 2z` instead of `W − 2z`) would add
only 0 / 0 / 915 / 3,811 errors; not formalised (needs a shaped index invariant).

## Steps 1d and 1e — not formalised; what they need [A]

Both replace the hypersurface by a **two-equation cut** in the embedding: 1d charges singular
witnesses on `V(F_r, ∂_{U_r}F_r)` (§4), 1e charges the residual on `V(E_1, L)` with `L` a
combination coprime to `E_1` (§6), each at `price¹` per stage instead of `price³`. `fixed_center`
and `card_le_escape` already work for any ideal whose Hilbert polynomial has degree `≤ r` and
whose minimal primes have bounded degree sum; what is missing is the degree input:

- **Missing lemma** (the precise blocker): for coprime `f, g` supported in regions `R_f`, `R_g`,
  `affineHilbertFunction (comap (span {f, g})) N ≤ |S_N| − |S_{N−f}| − |S_{N−g}| + |S_{N−f−g}|`
  (Koszul exactness on the filtered pieces: `pf = −qg ⇒ g | p` by coprimality), hence Hilbert
  polynomial degree `≤ 2` and affine degree `≤` the second-difference coefficient, with the
  minimal-primes sum. The library has only the one-generator version
  (`affineHilbertFunction_comap_span_singleton_add_finrank_le`).
- 1d additionally needs the squarefree split `F = Π F_r` over `K` with `gcd(F_r, ∂F_r) = 1`
  (characteristic above the jet degree) and the dimension bound surviving scalar extension.
- 1e additionally needs the gcd decomposition of several interpolants at one threshold, the
  avoidance of finitely many proper subspaces over infinite `K`, and the note's extra profiles
  (larger `m, W, v`; e.g. `(297,133,405,8887)` at 1/2), whose rank tables are not in Lean. The
  §6 interpolation refinements (block cover, quadratic kernel, exact local ranks) are what move
  the binding interpolation count; they are independent of 1b and of the two-cut lemma.

## Ranked open leads (first pass)

1. The two-generator filtered Koszul bound above, in the region embedding (unlocks 1d and the
   residual part of 1e at `price¹`).
2. The §6 smaller block cover / quadratic kernel in the Lean rank tables: on the current
   profiles the interpolation count binds, so this is the only route to further gains without
   1d.
3. The shaped index invariant (`exact` mode): +915 at 1/8, +3,811 at 1/16, cheap.

## Update (second pass)

**Lead 3, shaped index invariant [L].** `_S16L30RegionShapedIndex.lean` (376f0ada6f):
`ShapeStays Q f e z` (surviving monomials keep `b₁ ≤ f (b₂ + z)`, `b₂ + z ≤ e`), `.step`,
`.index_le` (index `≤ shapeIndex f e z = max_{z≤b≤e}(f b + 2b) − 2z`), `certificate_with_shape`,
`chain_bound_shaped`, `pcostShaped`. `_S16L30RegionShapedExact.lean` (constants decided by the
kernel; A = 737781971 / 495694133 / 333056756 / 224420996, H = 107813 / 95809 / 97742 / 102577)
and `_S16L30RegionExactProduction.lean` (5d6b3ca505): `production` at

| Rate | safe | gain over `S16L30RegionProduction.safe` |
|---|---:|---:|
| 1/2 | 335,959,853 | 0 |
| 1/4 | 578,055,009 | 0 |
| 1/8 | 740,685,068 | +915 |
| 1/16 | 849,320,828 | +3,811 |

**Lead 1, two-equation cuts [L] — no Koszul complex needed.** `_S16L30RegionTwoCut.lean`
(c4a1c1e75e). In the region embedding the two-cut degree follows from the library's principal-cut
Bézout bound for a prime (`principalCut_sum_affineDegree_minimalPrimes_le`) applied to each
minimal prime of the pulled-back hypersurface, cut by a lift `g'` of the second equation:
`natDegree_minimalPrimes_comap_region` (= 3), `natDegree_twoCut` (= 2), and
`sum_affineDegree_twoCut_region_le`: Σ_P Σ_{Q ∈ minPrimes(P ⊔ g')} deg Q ≤ b · regionDegree,
for `totalDegree g' ≤ b` and `g' ∉ P` for every minimal prime `P` (the coprimality hypothesis;
not derived here). For `g = ∂F` with `F` in the unit region, `∂F` lies in the 1-fold region, so
`b = 1` and the singular cut has degree at most the hypersurface degree, as the note claims.

**1d count on a supplied variety [L].** `_S16L30RegionOnCut.lean` (2be613bfc0): `fixed_center_on`
— the pinned count for a second-order stage whose joint points lie on any finite family of primes
of dimension `≤ d` and total degree `≤ Dg` in an embedding containing the stage's cuts:
`S.card ≤ Dg · (kn/A)^d`. With the two-cut family (`d = 2`) this is the charge of the later top
stages of step 1d.

**1d probe [P].** `scripts/probes/s16_l30_onecubic_scan.py` (`_out_s16_l30_onecubic_scan.txt`):
first top stage at `R³`, later top stages on `V(F, ∂F)` at `deg(F)·R²`, on the existing Lean
profiles:

| Rate | one-cubic safe | vs current | interpolation alone |
|---|---:|---:|---:|
| 1/2 | 335,968,908 | +9,055 | 335,972,418 |
| 1/4 | 578,070,914 (cubic-parent) | +15,905 | 578,075,352 |
| 1/8 | 740,705,039 (shaped) | +19,971 | 740,709,664 |
| 1/16 | 849,341,952 (shaped) | +21,124 | 849,346,304 |

So on the Lean profiles 1d is worth at most ~21k: the interpolation count binds. Its real value is
on larger profiles: the note's verifier (`probe_sponsor_mca_shortened_jets.py`, rerun here) gives
339,232,109 / 582,020,940 / 744,143,853 / 851,488,061 for one equation (1b+1c+1d with the note's
block-rank counts, profiles `m≈121–151`, `W≈65–107`, `v≈206–399`) and the headline with 1e. Those
profiles need rank certificates (covers/parents in the `CubicParentMca` format) that do not exist in
Lean; that is interpolation-side work, not step 1d.

**Still open for 1d [A].** The factorization coverage: split the certificate into products `F_r`
of distinct irreducible factors of actual order `r` over the joint ring, prove `gcd(F_r, ∂F_r) = 1`
(characteristic above the jet degree; each factor depends on `U_r` with degree below `p`), show
every bad witness solves some `F_r` and is either regular for it (`R³` stage) or lies on
`V(F_r, ∂F_r)` with a later regular stage of the chain of `∂F_r` (`fixed_center_on` with the
two-cut family), and translate `g' ∉ P` from coprimality. Then a production on the 1d charge.

## Ranked open leads (second pass)

1. Lean rank certificates for larger interpolation profiles (the binding constraint; without them
   1d adds ≤ 21k and 1e nothing measurable).
2. 1d factorization coverage (above), then a production at the one-cubic floors (+9k–21k now).
3. 1e: gcd of several interpolants and a coprime combination; its degree input is
   `sum_affineDegree_twoCut_region_le` with `g'` the lifted combination.

## Update (third pass) — large interpolation profiles

Integrator decision: larger Lean profiles first; **1d factorization coverage parked** (the next
1d step remains the coverage described above, then `fixed_center_on` with the two-cut family).

**Format.** The `CubicParentMca`/`CubicSupportBudget` format already expresses the note's §1
single-equation counts: with `shape b = W − 2b` (the full index triangle `b₁ + 2b₂ ≤ W`), constant
cap `v`, `cut t z = (0, defaultCut …)` and no parents, `CubicSupportBudget.block` is exactly
`min(rows, columns)` of the `(t, s = z − W)` block, i.e. the note's `rank_cut` with `split=False`
(the Lean budget also keeps the `+a+2b` source terms, so it is slightly stronger). No new rank
format was needed. `rows_eq` needs `v + 1 ≤ 2⁸`; the new files avoid it by summing grades in
chunks (`chunk_step` + `SecondOrderPrimeFieldCuts.balanced_eq`).

**Kernel cost (measured on the shared box) [P].** Every block costs two `window` recursions of
length `e + 1` plus four closed-form `countBelow`s.
- One `decide +kernel` over a whole 23.6k-block table (`m=110, W=46, e=21, v=150`) took 97 s and
  18.4 GB RSS (baseline import 7.0 GB): the kernel's whnf cache grows with the table, so a single
  declaration exceeds the 12 GB box limit already at the smallest note-scale profile.
- Split into separately checked declarations (`chunk0 … chunkN`, each `balanced grade s len 8 =
  value`), the same table takes 77 s for the whole file at 8.46 GB RSS (+1.5 GB per chunk).
- One 20-grade chunk of the note's §5 1/16 profile (`m=121, W=107, e=53`, grades 380–399) took
  32 s at 11.6 GB RSS. The whole 1/16 table (91.2k blocks) is therefore ~11 min in ~40 chunks of
  10 grades. **Enumeration is feasible at m ≈ 121–151**; the kernel is not the obstruction. The
  note's §6 second profiles (`W + m` up to 430) need depth-9 `balanced` in `z` too; same method.

**Why not the note's profiles [P].** `scripts/probes/s16_l30_large_scan.py`
(`_out_s16_l30_large_scan.txt`) evaluates the note's §5 profiles under the Lean budget and lane 30's
1b/1c chain (`pcostRegion`): **333,730,518 / 573,004,728 / 734,899,527 / 845,455,477**, i.e.
2.2M–5.8M *below* the old Lean floors. That chain charges each of the `e = W/2 = 32–53` top stages
at `price³`; the note's §4 pays `price³` once and the later stages on the singular cut
(`θ²`), which is step 1d. Under the 1d charge (`s16_l30_onecubic_scan.cost`, first top stage at
`R³`, later ones at `deg·R²`), the same profiles give 339,254,972 / 582,042,098 / 744,159,962 /
851,604,956 (+16k–117k over the note's numbers, because the Lean budget keeps the `+a+2b` terms).
So the integrator's +3.3M/+4.0M/+3.5M/+2.2M require 1d; without it the optimum moves to
`m ≈ 74–95`.

**Certified [L].** Re-optimised for the 1b/1c chain (coordinate descent from 20+ starts per rate,
recorded in the out file), one file per rate, generated by one template:

| Rate | file | (m, W, e, v) | A | H | blocks | chunks | pg-iterate | safe | gain over `S16L30RegionExactProduction.safe` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | `_S16L30LargeHalf.lean` | (95, 40, 18, 129) | 735576039 | 5664 | 17.6k | 6 | 61 s | 338,165,785 | +2,205,932 |
| 1/4 | `_S16L30LargeQuarter.lean` | (85, 52, 23, 155) | 493201468 | 5276 | 21.4k | 8 | 74 s | 580,540,356 | +2,485,347 |
| 1/8 | `_S16L30LargeEighth.lean` | (79, 60, 25, 194) | 330906947 | 6556 | 27.1k | 11 | 97 s | 742,834,877 | +2,149,809 |
| 1/16 | `_S16L30LargeSixteenth.lean` | (74, 67, 26, 245) | 223051060 | 8922 | 34.7k | 15 | 126 s | 850,690,764 | +1,369,936 |

Each file proves `rows_eq_sum`, `chunk0…`, `rows_total`, `counts` (`length30 · rowSlots < budget`),
`price_le`, `escape`, `payment` (`H + pcostRegion ≤ ⌊P_BLS/2¹²⁸⌋`), `recover` and `safety`, all
`[propext, Classical.choice, Quot.sound]`, peak RSS 8.4–8.5 GB. Commits d34a6d591f (first half
profile), b613ff41b4 (half retuned, quarter), af1f3b445c (eighth, sixteenth).
`_S16L30LargeProduction.lean` (5a0c880265): `safe`, `gain` (by value against
`S16L30RegionExactProduction.safe`, to avoid importing the older constants modules), `safety`,
`all_width`, `production` (same statement shape as `S16L30RegionExactProduction.production`:
`safe j + 1 ≤ e ≤ CubicParentMca.ceiling j` for every prime `P_BLS ≤ p < 2^256` and smooth `D`).

These are floors of the same 1b/1c chain as before; the gain is all from the interpolation side
(larger `m` and `W`, plain row/column covers). No parents or cut choices are used; adding the
note's §6 split cover and quadratic kernel would lower the ranks further.

## Ranked open leads (third pass)

1. **1d factorization coverage** (parked above). On large profiles it is now worth +1.13M /
   +1.62M / +1.60M / +1.38M over the new floors: a descent under the 1d charge from the note's
   profiles (`s16_l30_large_onecubic_descend.py`, recorded in the out file) reaches 339,297,731 /
   582,159,338 / 744,433,326 / 852,074,255 at (151,66,30,206) / (137,85,37,250) /
   (131,100,41,320) / (121,112,43,399), with the same plain row/column covers. The
   per-rate tables for those profiles are within the measured kernel budget (≤ 11 min, chunked).
2. §6 block cover and quadratic kernel as Lean rank bounds (`split_rank`, `conic_kernel`): they
   need a new block-cost function and its rank theorem; the enumeration side is the same.
3. 1e (multi-interpolant) on top of 1d: needs the §6 second profiles (`W + m` up to 430, depth-9
   `balanced`) and the gcd/coprime-combination argument.

## Update (fourth pass) — step 1d: one cubic charge for all top stages

**What is proved [L].** No factorization or coprimality hypothesis is needed; the squarefree split
of the parked plan is replaced by a classification of minimal primes, so nothing about `gcd(F, ∂F)`
or the characteristic beyond the existing chain hypothesis is assumed.

`_S16L30OneCubicTop.lean` (commit 090ff0c962):
- `jointInitialJetEquation_separant`: the joint equation of a separant is the partial derivative of
  the joint equation (`Γ (j+1) = ∂Γ j / ∂Y_2`), via `pderiv_optionEquivRight(_symm)` and
  `pderiv_initialJetEquation`.
- `top_card_le`: for iterated top separants `G (j+1) = separant (G j) last` and finite sets
  `S i ⊆ topBad … i` (a witness solves `G 0 … G i` but not `separant (G i) last`, and has no exact
  agreement), `Σ_{i<e} |S i| ≤ D R³ + (e − 1) D R²` with `D = stageDegree v h W` and `R` the price.
  Proof: one centre `ξ` avoiding every chosen separant value and the domain points; `Γ_j` lifted to
  `region (max 1 (2h)) (unitCost v) (2 max 1 (W−1))` with total degree ≤ 1; `I₀ = comap (Γ 0)`; `c p` =
  least `j` with `g_j ∉ p` (capped at `e + 1`). A stage-`i` point lies on a minimal prime `p` of `I₀`
  with `1 ≤ c p ≤ i + 1`. If `c p = i + 1` it is counted on `p` (`d = 3`; the families
  `{p : c p = i+1}` are disjoint, so all stages together pay `Σ_p deg p ≤ D` once). Otherwise it lies
  on a minimal prime of `p ⊔ (g_{c p})` with `g_{c p} ∉ p` (`d = 2`, `natDegree_twoCut`;
  degree ≤ `deg p` by `principalCut_sum_affineDegree_minimalPrimes_le`), at most `D` per stage, and
  empty at stage 0. `Γ 0 ≠ 0` follows from the commutation lemma, since `Γ (i+1)` is nonzero at a
  stage-`i` point. Each count is `fixed_center_on` at the single centre.

`_S16L30OneCubicChain.lean` (same commit):
- `topSep Q i` (iterated top separant), `exists_regular_stage_prefix`: the regular stage reached by a
  witness, and if it is a top stage it is `topSep Q i` and the witness solves `topSep Q j` for all
  `j ≤ i` (the chain's jets never increase, `pairwise_stages`, so top stages are a prefix);
  `lt_of_topSep_mem`: `i < jetDegree Q last ≤ e`.
- `certificate_exceptional_onecubic`: exceptional set of size
  `h + topCharge + Σ_{lower stages} stageBound(r, jetTotalDegree, h)`; top stages through
  `top_card_le` (each `topBad i` finite by lane 27's `regular_exceptional`), lower stages as before.
- `chain_bound_low`, `pcostOne Rc H W v e = H + D Rc³ + (e−1) D Rc² + Σ_{t≤v}(D(0,t,H) Rc + D(1,t,H) Rc²)`,
  `line_onecubic` (hypotheses: certificate, `jetDegree Q last ≤ e`, `IndexStays Q W 0`,
  `RegionOK v W`, escape at height `H`, `price ≤ Rc`).

All declarations `[propext, Classical.choice, Quot.sound]`. Soundness check of the plan: no step
needed an extra hypothesis. The parked plan's squarefree split (`F = ΠF_r`, `gcd(F_r, ∂F_r) = 1`)
turned out unnecessary: classifying minimal primes by the first lifted separant outside them gives
coverage of every bad witness and discharges `g′ ∉ P` directly.

**Constants [L].** The descent under `pcostOne` (`scripts/probes/s16_l30_onecubic_lean_scan.py`,
output `_out_s16_l30_onecubic_lean_scan.txt`) stopped at the starting profiles. One file per rate,
same chunked template as the third pass, now ending in `line_onecubic`:

| Rate | file | (m, W, e, v) | A | H | chunks | pg-iterate | peak RSS | safe | gain over `S16L30LargeProduction.safe` |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|
| 1/2 | `_S16L30OneCubicHalf.lean` | (151, 66, 30, 206) | 734444093 | 9033 | 21 | 179 s | 8.45 GB | 339,297,731 | +1,131,946 |
| 1/4 | `_S16L30OneCubicQuarter.lean` | (137, 85, 37, 250) | 491582486 | 10775 | 26 | 255 s | 8.75 GB | 582,159,338 | +1,618,982 |
| 1/8 | `_S16L30OneCubicEighth.lean` | (131, 100, 41, 320) | 329308498 | 14421 | 33 | 371 s | 8.98 GB | 744,433,326 | +1,598,449 |
| 1/16 | `_S16L30OneCubicSixteenth.lean` | (121, 112, 43, 399) | 221667569 | 22039 | 40 | 490 s | 9.11 GB | 852,074,255 | +1,383,491 |

Each file proves `rows_eq_sum`, `chunk0…`, `rows_total`, `counts`, `price_le`, `escape` (at
height `H`), `payment` (`pcostOne ≤ ⌊P_BLS/2¹²⁸⌋`), `region_ok`, `recover`, `safety`. At 1/8 and
1/16 the jet cap exceeds 255, so `counts` uses a local `slots9` (depth-nine `balanced` in `t`)
instead of `CubicParentMca.slots_eq`. Commits 7f89ba40b5 (half), 09d36bb553 (quarter), b9e1bdcf98
(eighth), a6305f075a (sixteenth). Each file is checked alone (pg-iterate), peak RSS ≤ 9.1 GB.
`_S16L30OneCubicProduction.lean` (ad03008fa9): `safe = ![339297731, 582159338, 744433326,
852074255]`, `gain` (by value against `S16L30LargeProduction.safe`: +1,131,946 / +1,618,982 /
+1,598,449 / +1,383,491), `safety`, `all_width`, `production` (`safe j + 1 ≤ e ≤
CubicParentMca.ceiling j` for every prime `P_BLS ≤ p < 2^256` and smooth `D`), all
`[propext, Classical.choice, Quot.sound]`.

These are still floors: the note's headline (340,291,878 / …) also needs 1e and the §6 covers.

## Ranked open leads (fourth pass)

1. §6 block cover and quadratic kernel as Lean rank bounds (`split_rank`, `conic_kernel`): the
   interpolation side is again binding; same chunked enumeration.
2. 1e (several interpolants, gcd and coprime combination) on top of `top_card_le`: the two-cut
   degree input exists (`sum_affineDegree_twoCut_region_le`); needs the §6 second profiles
   (`W + m` up to 430, depth-9 `balanced`).
3. The quadratic term `(e − 1) D R²` is about `e/R ≈ 10⁻⁷` of the cubic term at these profiles, so
   1d is now tight in its own terms; further gains come only from the interpolation side (lead 1)
   or from 1e.
