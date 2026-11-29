# Referee report: second prime P2, MCA, rates 1/2 and 1/4

Reference tree: commit 622f3c924 (read-only checkout `scratchpad/ref`). Paths are relative to it.
My scripts: `scratchpad/audit/p2mca-hq-tools/` (`closure.py`, `check_witnesses.py`, `cm_variant.py`).

| Cell | Table interval | Lo claim | Hi claim |
|---|---|---|---|
| P2 MCA rate 1/2 | 313,250,001 - 380,283,564 | every pair has <= 2^31 bad scalars at 313,250,000 errors | one pair has > 2^31 bad scalars at 380,283,564 |
| P2 MCA rate 1/4 | 534,425,001 - 553,648,129 | every pair has <= 2^31 bad scalars at 534,425,000 errors | one pair has > 2^31 bad scalars at 553,648,129 |

P2 = 2^30(2*2^128+13)+1 (checked: equals the Lean literal), B = floor(P2/2^128) = 2^31 = 2n.

## 0. Verdict in one paragraph

Both upper endpoints are kernel-checked end to end (two explicit received pairs on the named
subgroup; I recomputed every `decide` fact). Both lower endpoints are written proofs: Lean
supplies the interpolation surfaces and a few scalar inequalities, a Python script supplies the
final allocation, and the geometry (Gauss-graph pole heights, the blown-up excess intersection,
plane-curve reflexivity/Bezout, the fixed-jet determinant, the factor allocation) is written only.
I reconstructed every load-bearing written step and found no false step and no counterexample.
I could not certify the deep intersection-theory steps to formal standard; they are listed as GAPS
(missing lemmas), not as errors. Strongest kernel-checked lower values: 306,780,001 (rate 1/2) and
525,150,001 (rate 1/4), obtained by applying the in-tree theorem
`LogarithmicComponentCap.logarithmic_component_cap` to the hypothesis of the in-tree theorem
`SecondPrimeRatesAssembly.second_prime_three_rates`; that one-line application is not itself in
the tree. Without any composition, the strongest single in-tree theorem is
`HalfRatePopulationCover.second_prime_floor` (282,513,457) at rate 1/2, and at rate 1/4 the
general-field theorem `QuarterSuccessorOneHole.mass_bounds` (gives 447,392,429 at P2 after a
trivial instantiation).

Method: I was not allowed to run Lean. "[L] verified" means: statement read literally; the file
and its whole local import closure scanned for `sorry`/`admit`/`axiom`/`native_decide`/
`implemented_by`/`extern` with comments stripped; every `decide` fact the proof relies on
recomputed in exact Python where feasible. That the modules build at 622f3c924 is assumed, not
observed. Every closure scanned below contains exactly one `sorry`:
`ListDecodability/Bounds/Linear.lean:1041` (`random_linear_lambda_lower`, an external GLMRSW22
admit about random linear codes). It is referenced only by list-decoding bound files
(`LargeAlphabet`, `ListDecoding/Bounds*`, `SubspaceDesign`, `RandomAndReedSolomon`), none of which
is used by any theorem below.

## 1. Upper endpoints (Hi)

Definitions checked (`ArkLib/Extensions/Data/CodingTheory/ProximityGap/Errors.lean:296,311`):
`mcaEvent C δ u0 u1 γ` = there is S with |S| >= (1-δ)n, a codeword equal to u0+γu1 on S, and no
pair of codewords agreeing with (u0,u1) on S; `epsMCA` = sup over pairs of Pr over uniform γ in F.
So `2^-128 < epsMCA` iff some pair has more than B bad scalars. `ReedSolomon.code dom k` =
evaluations of `degreeLT F k` (dimension k). `mcaDeltaStar` = sup of good radii in [0,1]
(`MCAThresholdLedger.lean:86`); `mcaDeltaStar_le_of_bad` is the right direction.
The witnesses below use |S| = |core|+1; since every core has more than k sites, dropping core
sites keeps "no joint pair", so they also work under an "exactly n-e sites" reading.

### 1.1 Rate 1/2, Hi = 380,283,564 -- kernel-checked end to end

Chain (all [L]):
1. `Frontier/SecondPrimeCyclicCubics.lean`, `SecondPrimeCyclicCubics.half (width) [NeZero width]`:
   `1/2^128 < epsMCA (RS[dom,2^29] ^⋈ Fin width) (380283564/2^30)` and `mcaDeltaStar ... ≤ 380283564/2^30`.
2. same file, `label_mass`: `2281701386/P ≤ epsMCA(...)` for `536870912 ≤ k ≤ 693458259`;
   `zero_face_collinearity`, `allocation_limit` (the latter only shows this construction family is optimal).
3. `Frontier/PlanarQuartetMass.lean`: `mass`, `selected_mass`.
4. `Frontier/LinearPencilFreshLabels.lean`: `mass_of_distinct_fresh_labels`, `separating_pair`
   (uses `InterleavedListProjection.exists_separating_projection`).
5. `Frontier/_HalfPredecessorCoreFreshDecode.lean`: `not_pairJointAgreesOn_insert_core`,
   `mcaEvent_of_affine_core_fresh`; `Data/CodingTheory/ProximityGap/MCAWitnessSpread.lean`:
   `epsMCA_ge_card_div_of_mcaEvent_set`.
6. `Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean`: `epsMCA_interleaved_eq`.
7. `Data/CodingTheory/ProximityGap/MCAThresholdLedger.lean`: `mcaDeltaStar_le_of_bad`;
   `Frontier/BoundarySecurityBudget.lean`: `count_ratio_le_iff`.
8. `Frontier/_PrizeShapePrimeP30Second.lean`: `P`, `prime_P` (Lucas certificate), `g`, `orderOf_g`;
   `Frontier/SecondPrimeSmoothSeed.lean`: `dom = powDomain g` (`KKH26RegimeSplit.powDomain`, injective).

Mechanism (read in Lean, sound): rows (a*J*U_own + b*X*J*V_own, J*V_own), J the locator of the
common roots; each (head i, site outside core_i) yields a scalar with S = core_i + {x}; |core_i| >= k
pins both rows, the fresh mismatch forbids a joint pair; 2x2 determinants plus a separating (a,b)
(needs C(#labels,2) <= |F|) make the scalars distinct.
Recomputed (`check_witnesses.py`): g^(2^27) = z8 primitive 8th root; agree/miss/determinant
pattern at all 32 classes; roots 134,217,726; cores [693,458,259 x2, 693,458,260 x4]; bad labels
2,281,701,386 > 2^31 (excess 134,217,738); e = n-1-min core = 380,283,564; roots+3*2^27+1 =
536,870,911 < k; C(bad,2) <= P. All true. Closure: 571 modules, only the unrelated sorry.

### 1.2 Rate 1/4, Hi = 553,648,129 -- kernel-checked end to end

Chain (all [L]): `Frontier/SecondPrimePlanarQuartet.lean` `quarter` and `label_mass`
(`2214592518/P ≤ epsMCA`, `268435456 ≤ k ≤ 520093694`); `Frontier/SecondPrimeSixteenFiber.lean`
`mass`, `power`; `Frontier/SixteenFiberMass.lean` `mass`, `selected_mass`, `card_roots`,
`card_core`; then links 3-8 of 1.1.
Recomputed: g^(2^26) = w primitive 16th root; 4 heads satisfy the pattern on 16 classes; roots
67,108,862; cores [520,093,695 x2, 520,093,694 x2]; bad 2,214,592,518 > 2^31 (excess
67,108,870); e = 553,648,129; 67,108,862+3*2^26+1 = 268,435,455 < k. All true. Closure: 573
modules, only the unrelated sorry.

## 2. Lower endpoints (Lo)

### 2.1 Chain (same for both rates, rate-specific parameters in brackets)

Top: [W] `docs/research/proximity-gap/core-multiplicity-mca.md` (safety at e = 313,250,000
[534,425,000]; caps 2,145,073,115 [2,145,262,823] with three surfaces, 2,145,128,427
[2,145,437,223] with two).

| # | Link | Type | What it supplies | Verdict |
|---|---|---|---|---|
| 1 | `Frontier/CoreMultiplicityMCA.lean`: `surfaces`, `rank_room`, private `local_rows` | L | 36 interpolants (rate x lane x h<=5) with jets r-u*o_x on the h chosen cropped cores; vanishing on every section with sum_{x in S} o_x <= h d | statement matches the note; hypotheses `coverage`, `pairs` follow from |cropped core| = C and pairwise core overlap <= d |
| 2 | same file: `greedy_square_mass`, `fill_bonus`, `auxiliary_price` | L | Chebyshev bound for a largest-first fill; two trivial rational inequalities | correct, but only scalar algebra |
| 3 | `scripts/probes/probe_core_multiplicity_mca.py` (imports `probe_shared_factor_degrees.py`) | C | rank surpluses, local-row inequality, auxiliary weights, every price formula, the (j,b) maximization (8,001 [5,995] cases) | reproduced exactly (0.7 s). Checks arithmetic of the written argument only. No Lean allocation exists at these error counts |
| 4 | core-multiplicity-mca.md sections 1-2: richness cutoff K=500000, C=t-ℓ, ℓ=1+floor(e/K); rich heads divide the h=0 primary (plane degree 266,426 [181,766] < K); unchosen rich heads divide both conditioned surfaces (> K-h sections off the chosen heads); union charge min(j(e+1), jn-(j-1)|U|); collinearity for j>=3 from 3C > n+2d | W | rich-head accounting | reconstructed; correct (collinearity: the 2x2 determinant of differences has degree <= 2d and total vanishing order >= 3C-n on the pairwise intersections, double on the triple intersection) |
| 5 | core-multiplicity-mca.md "A multiplicity bound using every received line": defect Δ(G)=b_G(n-d)+W_G-Σ_x i_x(G) >= 0 and additive; Δ(F) <= D*; Σ a_x >= W+E; greedy square-mass bonus 2t+3max(0,min(2(bd-t),floor(tE/e))-ceil(b^2/4)) | W (+L for Chebyshev) | improved pole height | reconstructed every inequality; correct. LOAD-BEARING at both rates (see 2.3) |
| 6 | core-multiplicity-mca.md "Tangent determinants with fixed jets": P=p*C(q+1,2) Hasse rows of p=min(j,3) rich heads, gap D=aMt-C(a+2,3)n-Ed-aPℓ-V(C-d), Steinitz extension of the fixed rows | W | lower Veronese prices | reconstructed (jet interpolation by products of linear forms, per-site loss V/p, degree loss iV d); correct. LOAD-BEARING at rate 1/4 only |
| 7 | core-multiplicity-mca.md "Third interpolation surface" | W + L (`rank_room` lane 2, `auxiliary_price`) | saves 55,312 [174,400] | not load-bearing (two-surface caps are already below 2^31) |
| 8 | `shared-factor-degrees.md`: assignment order, active common nonlinear factors, residual resultant (s1-s2+z)min(D,z)+uz, small heads uK, common nonaffine linear L*m, endpoint maximization f(z) | W (+L `SharedFactorDegrees.lean`, `DoubleInterpolationCommonFactor.exists_common`) | final allocation | reconstructed; correct (f convex on [0,D], slope <= 0 beyond D since A >= D+u+L is asserted by the script) |
| 9 | `quarter-common-factor-degrees.md` (single resultant, head extraction); `GeneralLinearFactorExtraction.lean` `linear_factor_is_head_or_card_le_of_ratio`, `half_nonaffine_linear_cap`, `quarter_nonaffine_linear_cap`, `headFactor_dvd_of_many_points` | W + L | value-independent <= s1; noncommon resultant; nonaffine linear <= L m with L=21 [17] | Lean statements match; L = 1+ceil(4n/(t-d)) = 21 [17] recomputed |
| 10 | `half-blowup-gauss-window.md` §1.1-1.4: nef M=ℒ-Σλ_xE_x on X̂=Bl_{∪C_x}Bl_Σ P(O+O+O(-d)); F̃·M² = ℒ³-Σ_x[(2i_xλ_x+λ_x²)m-i_xλ_x²]; L·A <= F̃·M² | W | per-unit-m pole height (6b+2)W-3b²d-3Σλ²-2Σλ | reconstructed: nef cone of F_1, the four curve cases, E_x³=-1, ℒE_x²=-m, ℒ²E_x=0, partials in ℒ-Σ(i_x-1)E_x including at Z=∞; correct. The note cites half-sparse-gauss-window.md for nefness of ℒ and h^0=P, but that note contains no such computation (see GAPS g1); I checked it via the normal fan of P |
| 11 | `half-blowup-gauss-window.md` §1.5 (Case 1 coprime fallback (s2+v2)m; Case 2 Σ_T i_x(F) >= W+1, W <= bt-1); Lean `HalfBlowupGaussWindow.lean` `factor_order_sum_ge`, `volume_excess_cancel`, `nef_weight_cauchy_schwarz`, `blowupH_ge_rat`, `blowupH_mono`, `coprime_companion_fallback` | W + L(scalar parts) | per-factor case split | reconstructed with the conditioned companion (Σ_T r_x >= w_c because Σ_T o_x <= hd); correct |
| 12 | `gauss-polar-section-heights.md`: normalized Gauss graph S, B+A~L, Σ_i c_i <= B·(H_Y+A), L·H_Y <= 2Wm | W | pole height framework | reconstructed (dZ = -v(dY+a dX) forces Z constant on components of B through poles, value resultant forces X constant, CM length symmetry); no gap found |
| 13 | `half-sparse-gauss-window.md`: subtraction at O=[0:1:0], s·b(2m-b-1) <= 2sbm | W | Bezout per unit m | correct |
| 14 | `tangent-polar-windows.md`: Veronese determinant D=aht-C(a+2,3)n-Ed <= Σ(aℓ_i+sc_i); reflexivity, m > s(s-1) => dual curve not in a degree-s curve; Bezout s m(m-1); Lean `TangentVeronesePacking.lean` `local_charge`, `degree_bound`, `incidence`, `translate_row`, `tangent_incidence` | W + L(determinant algebra) | Veronese prices | reconstructed; correct for char > m(m-1) (Gauss map of degree < p is separable) |
| 15 | `half-core-weighted-jets.md` (triangle with fixed rich-head rows), `quarter-transverse-tangents.md` (transverse cost c_i+ℓ_i >= t+u_j-n-d; Lean `EighthCollinearOutlier.lean`) | W + L | triangle and transverse prices | reconstructed; correct |
| 16 | `logarithmic-section-heights.md` discards G+2bm, regular-agreement loss Σℓ <= (G+m)n, numerator degree <= d+c_i after the chart change | now L: `Frontier/CoordinateChartAndHeightSum.lean` `coordinate_chart_height_and_loss` (closure sorry-free) | R = (2b-1)n per unit m | the Lean statement gives exactly these three facts (plus the coarse height 2AG+2Wm, which the refined pipeline does not use) |
| 17 | `quarter-core-weighted-jets.md` (variable-order jets) | W/L | idea behind link 1 | superseded by link 1 |
| 18 | `InterleavingStabilityMCA.lean` `epsMCA_interleaved_eq`; monotonicity `epsMCA_mono`; lattice lemma `latticeBoundary_le_mcaDeltaStar_of_predecessor_good` | L | all widths, all e' <= e, first-failure form | correct |

Rate 1/4 additionally uses `quarter-blowup-gauss-window.md` §2 (Veronese levels (4,3),(8,6),(16,11),(24,17) for j <= 3) and the
transverse price for j >= 4. Characteristic guards (2Wb, A, m(m-1) all below 2*10^13) hold at P2.
The written proof only uses |S_z| >= t (it takes any t-subset), so it covers the "at least n-e"
event that Lean's `mcaEvent` uses, hence also any "exactly n-e" reading. It never uses smoothness,
so it is a statement about every injective domain of length 2^30 over P2.

Per-link check of g1 (toric input of link 10): the six inner facet normals of P are
e_x, (-1,0,-d), e_z, (0,-1,-1), e_y, (0,0,-1), which are exactly the rays of
Bl_Σ P(O+O+O(-d)) (fiber F_1 = Bl_pt P^2, base twist d); P has the 8 vertices matching its 8
maximal cones. So ℒ = m(H-E∞) + WF + bE∞ = mH+WF-(m-b)E∞ is the polytope bundle of P, nef, with
ℒ³ = 6Vol(P) = 6bWm-3b²(dm+W)+2db³. True, but not proved in the cited note.

### 2.2 Reproduction

`probe_core_multiplicity_mca.py`: 313,250,000: caps 2,145,128,427 (2 surfaces) and 2,145,073,115
(3 surfaces), peak (j,b)=(1,124); 534,425,000: 2,145,437,223 and 2,145,262,823, peak (3,105).
Older chain verifiers also reproduce their notes: `probe_shared_factor_degrees.py` (2,145,566,228 /
2,146,821,341), `probe_half_blowup_gauss_window.py` (2,145,744,452), `probe_quarter_blowup_gauss_window.py`
(2,146,832,205), `probe_tangent_polar_windows.py`, `probe_quarter_transverse_tangents.py`.

### 2.3 Which written steps carry the numbers (my variant `cm_variant.py`)

| Variant | Rate 1/2 cap (budget 2,147,483,648) | Rate 1/4 cap |
|---|---:|---:|
| as written | 2,145,128,427 | 2,145,437,223 |
| no defect/greedy bonus (link 5) | 2,187,277,698 (over) | 2,153,211,070 (over) |
| no fixed jets, q=1 (link 6) | 2,145,128,427 | 2,199,363,537 (over) |
| no Veronese levels (link 14) | 2,813,068,654 (over) | 17,601,038,516 (over) |

So links 5 and 14 are essential at both rates and link 6 at rate 1/4; link 7 is never needed.
The slack is 2,355,221 (0.11%) and 2,046,425 (0.10%): any error of that size in a price would
break the endpoint.

### 2.4 Kernel-checked lower values

* Rate 1/2: `Frontier/HalfRatePopulationCover.lean` `second_prime_floor` (single theorem, no
  hypotheses, P2, every width, ε* = `ProximityGap.epsStar` = 2^-128): first failure >= 282,513,457.
  Closure 815 modules, only the unrelated sorry.
* Rate 1/2 and 1/4: `Frontier/SecondPrimeRatesAssembly.lean` `second_prime_three_rates` gives
  306,780,001 and 525,150,001 at P2 for every width, assuming `hcap : NonlinearComponentCap
  logDerivPrice` (`TwoSurfaceFactorAccounting.lean:67`). `Frontier/LogarithmicComponentCap.lean`
  `logarithmic_component_cap` (merged 46da60b7b) has exactly the binder list of
  `NonlinearComponentCap`, and its `logDerivPrice` body is textually identical to
  `TwoSurfaceFactorAccounting.logDerivPrice`. Joint closure (774 modules) contains only the unrelated
  sorry. The composition `second_prime_three_rates (fun .. => logarithmic_component_cap ..)` is not in
  the tree; I expect it to typecheck by delta-unfolding but could not run Lean.
* Rate 1/4 without composition: `Frontier/QuarterSuccessorOneHole.lean` `mass_bounds`
  (char > 132, any injective domain): epsMCA(RS[D,2^28], 447392428/n) <= (n+2)/|F|, which at P2 gives
  first failure >= 447,392,429 after the trivial steps (interleaving, lattice lemma); also
  `QuarterRateCompleteSafety.predecessor_eps` (447,392,428). No single in-tree theorem states a
  P2 quarter-rate lower bound without a hypothesis.

## 3. GAPS (precise missing lemmas; none is a found falsehood)

For the endpoints 313,250,001 and 534,425,001 to be kernel-checked, at least these are missing:

* g1 (toric input, written but unproved): ℒ = mH+WF-(m-b)E∞ on X̃0 = Bl_Σ P(O+O+O(-d)) is nef,
  H^0(ℒ) is spanned by the monomials of P = {0<=y<=b, 0<=x<=W-dy, 0<=z<=m-y}, and ℒ³ = 6Vol(P).
  `half-blowup-gauss-window.md` §1 attributes this to `half-sparse-gauss-window.md`, which does not
  contain it. It is true: the six facet normals of P are exactly the rays of X̃0.
* g2 (Gauss-graph pole height): for irreducible F with b = deg_Y F >= 2, retained sections with
  Res_Y(F,F_Y)(X,z_i) != 0, char > 2Wb: Σ_i deg(den V_i) <= B·(H_Y+A) <= L·H_Y + L·A and
  L·H_Y <= 2Wm on the normalized Gauss graph. Only scalar consequences are in Lean.
* g3 (blown-up excess intersection): for rational 0 <= λ_x <= min((i_x-1)_+, b) with Σλ_x <= W,
  L·A <= m[6bW-3b²d-3Σλ_x²-2Σλ_x], with i_x the order of F along the received line C_x
  (nefness of M on X̂, F̃·M² formula, M - L and M - A effective on Ŝ).
* g4 (dual degree test): if m > s(s-1), char > m(m-1), and the retained tangent points lie on a
  dual curve of degree <= s, then at most s·b(2m-b-1) retained sections remain (reflexivity, Bezout,
  local intersection >= (m-b)·s'(m-b-1) at O). Lean has only the determinant algebra.
* g5 (fixed-jet rows): independence of the P Hasse rows for pq <= s+1 and the gap formula with the
  per-site loss V/p and degree loss V d. Not in Lean (`TangentVeronesePacking` covers evaluation rows only).
* g6 (assembly): divisibility of the conditioned surfaces by the j-h unchosen rich heads, the
  rich-head-priority assignment, Case 1/Case 2 with the conditioned companion, the defect bound
  Δ(F) <= D*, the bonus, and the (j,b) maximization at these error counts. The maximization exists
  only in Python; there is no Lean statement, even conditional, of `epsMCA(...,313250000/n) <= 2n/|F|`
  or of the quarter analogue.

## 4. ERRORS

Mathematical errors in the chains: none found. I tried to break: regular agreement at a repeated
received root (constructed F = (Y-Z)²-XY+cXZ with section Z=0, Y=X: tangent 2-c != u1 = 1, but
(x,z) = (0,0) lies on the non-vertical discriminant X+4(1-c)Z, which the proof discards, so
consistent); collinearity threshold; union and fresh-site counts; defect additivity for scalar-only
factors; the greedy fill in both cases (capacity on T >= W or not); monotonicity of the new height
in W; the fixed-row degree and order bookkeeping. All held.

Documentation errors (do not affect the endpoints):
* `docs/research/proximity-gap/carbon-alg-written-geometry-map.md` §2 says "Nothing in the tree
  discharges that interface for any price yet. Packet L1d (LogarithmicComponentCap) does not
  exist." False at 622f3c924: `Frontier/LogarithmicComponentCap.lean` exists (commit 46da60b7b,
  later than that note's last change b5085d4e8) and proves the interface for `logDerivPrice`.
  Consequence: the tree's own ledger undersells the kernel-checked floors (306,780,001 and
  525,150,001 are available by one application).
* `full-prize-review.md` line 229 still quotes 313,234,001 / 534,325,001 and says Lean "checks their
  degree allocations"; for the table's current endpoints the allocation is Python-only.
* `half-blowup-gauss-window.md` §1 cites a computation (g1) that the cited note does not contain.
* `probe_core_multiplicity_mca.py` fails under `python3 -I` (imports a sibling script); runs normally.

## 5. Strongest certified values

| Endpoint | Claimed | (i) kernel-checked end to end | (ii) written, no gap found |
|---|---:|---:|---:|
| rate 1/2 Lo | 313,250,001 | 282,513,457 (single theorem); 306,780,001 via one in-tree application not present in tree | 313,250,001 |
| rate 1/2 Hi | 380,283,564 | 380,283,564 | 380,283,564 |
| rate 1/4 Lo | 534,425,001 | 447,392,429 (general-field theorem, trivial instantiation); 525,150,001 via the same one-line application | 534,425,001 |
| rate 1/4 Hi | 553,648,129 | 553,648,129 | 553,648,129 |
