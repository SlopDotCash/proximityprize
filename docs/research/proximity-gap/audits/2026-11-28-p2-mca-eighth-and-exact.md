# Referee report: P2 MCA rate 1/8, and the three "exact" MCA cells

Reference checkout: `origin/main at 622f3c924` (commit 622f3c924). All paths below are relative to it. Lean files are under `ArkLib/Research/ProximityGap/` unless a longer path is given; `Frontier/` means `ArkLib/Research/ProximityGap/Frontier/`.

Status: COMPLETE.

## 0. Method and its limits

- Static reading only. I did not run Lean or lake.
- For every [L] link I read the theorem statement. I computed the transitive in-repo import closure and scanned it with comments and strings stripped. The scan looked for `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern`, `unsafe def`, `opaque` and `set_option debug.*`. The scanner is `scripts/probes/audits_2026_11_28/p2e8x_tools/escan.py`.
- Every closure audited (about 1,044 in-repo modules in all) contains exactly one hit. It is the `sorry` in `random_linear_lambda_lower` at `ArkLib/Data/CodingTheory/ListDecodability/Bounds/Linear.lean:1041`. That theorem is a list-decoding bound for random linear codes, and nothing outside its own file references it. It is irrelevant to these cells.
- `scripts/residual_axioms.txt` pins no axioms.
- The external packages VCVio and CompPoly are not in the checkout, so I could not scan them. Two repository mechanisms cover this gap, but only if CI was actually run on this commit:
  - the `collectAxioms` guard in `ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean`, lines 279-289;
  - the flagship axiom sweep in `scripts/flagship_axioms.txt`.
- Arithmetic was re-derived with exact integers in my own script, `scripts/probes/audits_2026_11_28/p2e8x_tools/indep_eighth.py`. I ran the repository probes without writing bytecode into the reference tree, which is still clean.

Named-field facts, re-verified in Python:
- `Frontier/_PrizeShapePrimeP30.lean`: `P` = 2^30(2^128+192)+1 = 365375409332725729550921208179070755120141565953.
- `Frontier/_PrizeShapePrimeP30Second.lean`: `P` = 2^30(2*2^128+13)+1.
- Both pass a 16-base Miller-Rabin test. Lean also carries Lucas/Pratt certificates (`prime_P`).
- floor(P/2^128) is 2^30 for P1 and 2^31 for P2. Lean: `P_div_two_pow_128`.
- Both Lean generators `g` have order exactly 2^30: g^(2^30) = 1 and g^(2^29) != 1.

Core definitions. These match the prize events.
- `epsMCA` (`ArkLib/Extensions/Data/CodingTheory/ProximityGap/Errors.lean:311`) is the supremum over all word pairs of Pr over uniform gamma in F of `mcaEvent`.
  - `mcaEvent`: there is a set S with |S| >= (1-delta)n on which u0 + gamma*u1 agrees with a codeword, and no codeword pair agrees with (u0,u1) on S.
  - So Pr <= 2^-128 holds exactly when #bad <= floor(|F|/2^128) = B.
- `mcaDeltaStar` (`ArkLib/Data/CodingTheory/ProximityGap/MCAThresholdLedger.lean:86`) is the supremum of the good radii in [0,1].
  - epsMCA is constant on each half-open lattice interval [e/n,(e+1)/n), because the size condition is |S| >= ceil((1-delta)n).
  - Hence `mcaDeltaStar = e/n` with e < n is equivalent to "first failing count = e". Lean has this as `safe_iff_of_interior_supremum`, used in `SecondPrimeRankReview.lean`.
  - This corrects the remark in my interim skeleton that a bare `mcaDeltaStar` value would not pin the count.
- `ReedSolomon.code D k` (`ArkLib/Data/CodingTheory/ReedSolomon.lean:65`) is the evaluations of polynomials of degree < k.
- `ReedSolomon.Smooth` (line 663) says the image is a coset a*H of a unit subgroup and |domain| = 2^k.
- `evalCode g n d` (`ArkLib/Data/CodingTheory/ProximityGap/KKH26WitnessSpread.lean:74`) means degree <= d on the powers of g. So `evalCode g 2^30 (2^27-1)` is dimension 2^27.
- Tolerances: `prizeThreshold` = 1/2^128 (`ArkLib/Data/CodingTheory/ProximityGap/GrandChallenges.lean:103`). The `epsStar` used in the P2 theorems resolves to `ProximityGap.epsStar` = 1/2^128 (`GrandChallenges.lean:137`, defined before `namespace GrandChallenges`), not the unrelated `MCAWindowInteriorPin.epsStar` = 5/11.

## 1. Summary

| Cell | Endpoint | Claimed | Verdict | Kernel-checked end to end (in tree) | Written, no gap found |
|---|---|---:|---|---:|---:|
| P2 MCA 1/8 | lower | 671,088,640 | Lean-complete modulo a missing one-line composition (see GAP-1); written proof sound | **581,610,155** | 671,088,640 |
| P2 MCA 1/8 | upper | 679,477,248 | kernel-checked end to end | 679,477,248 | 679,477,248 |
| P1 MCA 1/8 | lower | 536,870,912 | kernel-checked end to end | 536,870,912 | 536,870,912 |
| P1 MCA 1/8 | upper | 536,870,912 | kernel-checked end to end | 536,870,912 | 536,870,912 |
| P1 MCA 1/16 | lower | 536,870,912 | kernel-checked end to end | 536,870,912 | 536,870,912 |
| P1 MCA 1/16 | upper | 536,870,912 | kernel-checked end to end | 536,870,912 | 536,870,912 |
| P2 MCA 1/16 | lower | 715,827,882 | kernel-checked end to end | 715,827,882 | 715,827,882 |
| P2 MCA 1/16 | upper | 715,827,882 | kernel-checked end to end | 715,827,882 | 715,827,882 |

"Lower" means every pair is safe through Lo - 1 errors. "Upper" means an explicit failure exists at Hi errors.

I found no mathematical error in any of the four cells. The errors I did find are documentation errors (section 5). The main finding concerns the P2 1/8 lower endpoint:
- The tree contains a Lean proof of it that is conditional only on `NonlinearComponentCap logDerivPrice`.
- The tree also contains a kernel-checked proof of that hypothesis.
- No theorem connects the two.
- The documentation still calls this endpoint "written geometry" and even says the discharging module does not exist.

## 2. Chains per endpoint

Tags: [L] Lean, [W] written, [C] computation.

### 2.1 P2 MCA rate 1/8, lower endpoint 671,088,640 (safe through 671,088,639)

The sources are:
- `docs/research/proximity-gap/full-prize-review.md`, the paragraph beginning "At the second prime a written geometric argument gives first-failure lower bounds";
- `docs/research/proximity-gap/PROGRESS.md`, lines 163 and 165;
- `docs/research/proximity-gap/eighth-rich-head-safety.md`, the main written proof.

Parameters: e = 671,088,639, t = 402,653,185, d = 134,217,727, k = 2^27, B = 2^31.

**Written chain** (eighth-rich-head-safety.md). Every arithmetic step was recomputed (section 3).

- W1 [W+L] Two mixed-Hasse interpolants, of shapes (6,16,335) and (9,26,128), with surpluses 77,656 and 805,373,634.
  - Lean: `Frontier/EighthRichHeadSafety.lean` `surfaces`, which constructs both on arbitrary received rows over any field and proves that every section with t agreements lies on them.
  - The surplus formula (monomials of weight < rt minus N*Sum_{j<r}(r-j)(s+1-j) jet conditions) is the correct count for vanishing to order r along each received line.
  - Verdict: sound.
- W2 [W] Assign each bad scalar to one irreducible factor of the primary interpolant. Scalar-only factors carry at most 335 scalars (Gamma-degree).
  - Verdict: sound.
- W3 [W, Lean in the assembly] A factor with more than L = 81,920 labels divides the companion. The Gamma-degree of Res_Y is at most 26*335 + 16*128 = 10,758 < L; specialization of the resultant is valid even when leading coefficients vanish.
  - Lean: `Frontier/TwoSurfaceFactorAccounting.lean` `companion_dvd_of_resultant`.
  - Verdict: sound.
- W4 [W] Identity-site test: a rich value-linear factor is an affine head.
  - Source: `docs/research/proximity-gap/hodge-section-variance.md#production-specialization`, specialized to m = 128.
  - t - floor(128n/L) - 3*floor(128n/(L-128)) = 395,934,423 > d.
  - Lean: `EighthRichHeadSafety.parameters`. The argument itself is in the assembly as `two_surface_accounting_simple` with `eighth_lin_gap`.
  - Verdict: sound.
- W5 [W+L] Head population P(D) = 1 + floor(e/D). Richness forces core size >= C = t - 8191 = 402,644,994, because P(8192) = 81,920.
  - Lean: `Frontier/EighthRichDeficits.lean` `head_share` and `rich_core`.
  - Verdict: sound.
- W6 [W+L] Collinear union bound jn - (j-1)U, with U >= ceil(jC^2/(C+(j-1)d)).
  - Lean: `TerminalCollinearHeadCount.collinear_card` and `SecondPrimeEighthAssembly.collinear_union_cap`.
  - Verdict: sound.
- W7 [W+L] Core sizes:
  - a quartet not contained in one line has total core size at most n + 4d;
  - five heads with no four collinear satisfy 3*(total core) <= 3n + 20d < 15C (margin 134,094,898);
  - five collinear heads plus one transverse head would need 13C <= 3n + 13d, which is false.

  So five rich heads contain four collinear, and six or more are collinear.
  - Lean: `Frontier/FourHeadCoreDeterminant.lean` `sum_charge_le`; `Frontier/FiveHeadTrianglePacking.lean` `four_incidence` (count-independent; collinear triples are allowed); `Frontier/EighthCollinearOutlier.lean` `cluster_cap` (count-independent).
  - The count-specific theorems in those files are not at this count (see GAP-3).
  - Verdict: sound.
- W8 [W+L] Four rich heads not on one line:
  - the deficits sum to at least 4t - n - 4d = 8;
  - if D3 >= 2 the total is at most 2P(1) + 2P(2) = 2,013,265,920;
  - if D4 >= 6 it is at most 3P(1) + P(6) = 2,125,114,027;
  - the only remaining profile is (1,1,1,5), with cores exactly t - D_i.
  - A collinear triple inside the quartet gives at most 2,013,274,108.
  - Lean: `EighthRichDeficits.four_sum`, `four_except`, `exceptional_cores`; `Frontier/EighthQuotientCoreCap.lean` `missed_pair`.
  - Verdict: sound.
- W9 [W+L] The saturated (1,1,1,5) quartet:
  - every site lies in exactly one or two cores, with 4d double sites;
  - opposite pairs have equal counts, and each head owns 2d doubles;
  - one constant nonsingular binary form makes all opposite side directions orthogonal;
  - hence A <= 15k and A + 4M <= 18k + 6, so A + M <= 15k + floor((3k+6)/4) = 2,113,929,217.

  Lean: `FourHeadCoreDeterminant.saturated_direction_form`; `EighthSaturatedOppositeDirections`; the assembly has `eighth_saturated_four_cap`, which proves the weaker but sufficient 2,125,114,027.

  I reconstructed the argument independently:
  - the three opposite-side orthogonality conditions on a symmetric form are linearly dependent, so a nonzero form always exists;
  - after cancelling the core product the form is constant, because s = 0;
  - b^2 - ac != 0 by the triangle-product identity;
  - for a fixed fourth-head label z, every associated slot can only carry the single label w(z), since conjugation is a bijection.

  Verdict: sound.
- W10 [W+L] Four on a line plus a fifth off it: the cases z >= 3, constant primitive direction, positive r with z + D1 + D2 + D3 >= 10, and D1 = D2 = 1 give maxima of 2,102,842,668, 1,744,961,481, 2,125,114,028, 2,070,795,992 and 1,767,208,274.
  - Lean: `EighthRichDeficits.five_constant`, `five_high`, `five_positive`, `line_union`, `private_count`, `line_pair`.
  - Verdict: sound.
- W11 [W] Price of a nonlinear factor: Theorem D', "tangent heads".
  - Source: `docs/research/proximity-gap/section-incidence-hodge-index.md`, §"A second route below the Johnson radius", Lemmas 2, 4, 6, 7, 8 and Theorem D'.
  - Specialized as formula (1) in `docs/research/proximity-gap/tangent-head-windows.md`, with W = 6t - 1 - (l-b)d and m = 128 - j.
  - Hypotheses at P2: t^2 - nd = 18,014,400,388,530,177 > 0, and the characteristic P2 exceeds max(b, B_Z), about 7.7e10.
  - Refereed:
    - the averaged count (S >= Nt - hn - C', and the second-moment inequality) is algebraically correct;
    - the pairwise identity (s2'*s1 - s2*s1') and the same-head bound (at most h sections per affine head, because F(X,Gamma,R+Gamma V) is not identically zero for irreducible F with b >= 2) are correct;
    - Lemma 6 (normal-bundle map O(-c) -> O(d) + O, giving deg s1 <= c and deg s2 <= d + c) is correct;
    - Lemma 7 (each blow-up lowers one section's self-intersection by 1; K <= Z_A * P_Y <= b(W(h-b) + h(W - bd)) via the nef pullbacks) is correct;
    - Lemma 8 (an étale branch restricted to X = x is the received line, because G_x(gamma, l_x(gamma)) != 0, so V(x) = u1(x) and R(x) = u0(x)) is correct;
    - Lemma 4 (tame ramification, so R = phi^*Br - pi^*B' - Z; the local strict inequality; Riemann–Hurwitz on Br' of bidegree (beta_X', beta_Gamma)) is correct.
  - I found no gap. The argument rests on cited theorems: normalization and minimal resolution, Hurwitz on normal surfaces, Abhyankar and Riemann–Hurwitz.
  - Verdict: no gap found. This is the only purely written link.
- W12 [C, plus Lean arithmetic] Allocation over all 3,370 (j, l, partition) triples.
  - Lean: `EighthRichHeadSafety.prices` and `all_allocations` (by `decide`); the price is defined by `TangentHeadWindows.factorPrice` = formula (1).
  - The maximum total is 2,145,721,437, at four rich heads (2,125,114,027) + 335 + one degree-12 part priced at 20,607,075.
  - Margin to B: 1,762,211.
  - 3,370 = Sum_{m=0}^{16} (17-m)p(m), which I checked.
  - Verdict: sound.
- W13 [L] Monotonicity in delta (`epsMCA_mono`) and interleaving stability (`ArkLib/Data/CodingTheory/ProximityGap/InterleavingStabilityMCA.lean`).
  - Verdict: sound.

**Lean end-to-end assembly, conditional.** This route is not cited by any document.
- L-A [L] `Frontier/SecondPrimeEighthAssembly.lean`, `ArkLib.ProximityGap.Frontier.SecondPrimeEighthAssembly.eighth_safety (hcap : NonlinearComponentCap logDerivPrice) (dom : I ↪ F) (hn : card I = 2^30) (hF : 2^31*2^128 <= card F) (hchar : 30*(6*402653185-1) < ringChar F) (width)`.
  - Conclusion: `epsMCA (RS dom 2^27)^⋈width (671088639/2^30) <= 1/2^128` and `671088640/2^30 <= mcaDeltaStar`.
  - Assembled from `eighth_badCount_le` and `eighth_rich_head_union_le`, which covers every j, including `eighth_four_head_cap` with the saturated quartet, `eighth_five_head_cap` and `eighth_six_plus_collinear`.
  - It also uses `two_surface_accounting_simple`, `EighthRichHeadSafety.all_allocations`, and `eighth_logDeriv_le_price` (by `decide`).
  - At P2: hF holds, since P2 > 2^159; hchar holds, since P2 > 72,477,573,270.
  - The closure is clean. It is built through `ArkLib/Research/ProximityGap/All.lean:1109`, but it is not in the flagship axiom manifest.
- L-B [L] `Frontier/LogarithmicComponentCap.lean`, `ArkLib.ProximityGap.Frontier.LogarithmicComponentCap.logarithmic_component_cap`.
  - Its binders, instance arguments and hypotheses are, item for item, the body of `TwoSurfaceFactorAccounting.NonlinearComponentCap` (`Frontier/TwoSurfaceFactorAccounting.lean:67`).
  - Its conclusion uses `LogarithmicComponentCap.logDerivPrice`, which is textually identical to `TwoSurfaceFactorAccounting.logDerivPrice`.
  - Built on `Frontier/CoordinateChartAndHeightSum.lean` `coordinate_chart_height_and_loss` and `Frontier/TangentHeadCount.lean` `tangent_head_population_of_loss`.
  - The closure is clean, and it is in the flagship manifest.
- L-C [missing] No theorem in the tree applies L-B to L-A. See GAP-1.
- My check: logDerivPrice <= the D' price on every (l, j, b) in the allocation; at the worst part, 14,820,290 against 20,607,075. This agrees with `eighth_logDeriv_le_price`.

**Unconditional kernel-checked value actually in the tree.**
- `Frontier/ThreeRatesTwoHeadCorollary.lean` `exact_mass_domain`, with n = 2^30, k = 2^27 and characteristic > 2n, gives epsMCA(e/n) = 2(e+1)/|F| for 469,762,048 <= e <= 581,610,154.
  - At e = 581,610,154: 2(e+1) = 1,163,220,310 <= 2^31.
  - So the first failure is at least **581,610,155**.
- I found no stronger unconditional rate-1/8 safety theorem at budget 2^31. Other rate-1/8 modules are partial (`EighthFiveRichSafety`, `EighthFourPlusOne`, `EighthThreePlusOne`) or conditional (`TangentHeadWindows`, `SecondPrimeRatesAssembly`).

**[C] links.**
- `scripts/probes/probe_eighth_rich_head_safety.py` is reproducible: I ran it.
  - Output: "Checked 3370 allocations. Maximum 2145721437 with 4 rich heads"; at five eighths, 2,145,721,440 outside the exceptional quartet.
  - It checks only the arithmetic of the written argument: surpluses, cutoff, identity and Johnson tests, the five-head inequalities, and the enumeration with D'-based prices and the head-bound formulas.
  - It does not check the validity of the cap or of the head bounds.

### 2.2 P2 MCA rate 1/8, upper endpoint 679,477,248

Sources: `full-prize-review.md` (same paragraph), `PROGRESS.md` line 179, and `docs/research/proximity-gap/eighth-transverse-mobius.md`.

- U1 [L] `Frontier/EighthTransverseAttack.lean` `ArkLib.ProximityGap.Frontier.EighthTransverseAttack.eighth (width)`.
  - It proves 1/2^128 < epsMCA((RS dom 134217728)^⋈width, 679477248/1073741824) and mcaDeltaStar <= that radius.
  - F = ZMod P2, and `dom = powDomain g` is the named order-2^30 subgroup (`Frontier/SecondPrimeSmoothSeed.lean:20-22`).
  - Statement checks: same code (k = 2^27), same event, same numeral, a literal received pair, all widths. There are no hypotheses.
- U2 [L] Supporting lemmas:
  - `actual_events`: there is a set G with 2,148,807,811 <= |G|, and every element is an `mcaEvent`;
  - `union_events`: core plus one fresh site, with cores of 394,264,575 = t - 1;
  - `EighthTransverseCollisions.smooth_union_mass`: 2,239,758,337 incidences give at least 2,148,807,811 distinct labels;
  - `EighthMobiusSites`, `EighthTransverseIncidences`.
  - The arithmetic check is `decide : ¬ 2148807811 <= P/2^128`, which holds since P2/2^128 = 2,147,483,648. The excess is 1,324,163.
- The closure is clean, and it is in the flagship manifest.
- U3 [W] The construction in eighth-transverse-mobius.md is consistent with the Lean.
- U4 [C] `scripts/probes/probe_eighth_transverse_mobius.py` is reproducible: I ran it. It brute-checks n = 128, 256 and 512, and reproduces 2,239,758,337 incidences, 90,950,511 collisions, at most 15 poles, and at least 2,148,807,811 labels.

### 2.3 P1 MCA rate 1/8 and rate 1/16, exact 536,870,912 (B = 2^30)

Sources: the "production evaluator" paragraph of `full-prize-review.md`, `docs/research/proximity-gap/three-rates-two-head-window.md`, and `GrandChallengeReview.lean`.

**Route 1: general theorem, every smooth domain, every width.**
- E1 [L] `Frontier/SmoothTwoHeadProduction.lean` `curve`.
  - Conclusion: mcaDeltaStar = first(a, B)/n, and for all delta, epsMCA <= 2^-128 exactly when delta < first(a, B)/n, where first(a, B) = min(B, max(a, B/2)).
  - Since B > 2a + 1 at both rates, the proof goes through `Frontier/DoubleQuadraticThreshold.lean` `classification`, which uses:
    - `upper` (at most 2(e+1) bad scalars, via `DoubleQuadraticHeadCount.primitive_cap`);
    - `UniversalTwoHeadBudget.mass` (at least min(|F|, 2(e+1)) labels, through `OptimalOverlapPacking.errors` when 2(e+1) > n);
    - `SmoothCubicCharacteristic.characteristic` (characteristic >= 2,013,265,921 when |F| < 2^256).
  - Hypotheses at P1, recomputed:

    | k | a | 3a > n | margin | agreements | n - B/2 + 1 | B/2 < n |
    |---|---:|---|---:|---:|---:|---|
    | 2^27 | 469,762,048 | yes | 3 | 492,131,670 | 536,870,913 | yes |
    | 2^26 | 503,316,480 | yes | 3 | 425,022,806 | 536,870,913 | yes |

  - Classification side conditions:
    - pack, pin, prev and rate all hold;
    - the characteristic bound needed is 2(n - j - (k-1)) = 805,306,370 at k = 2^27 and 939,524,098 at k = 2^26, both below 2,013,265,921 (and the characteristic of P1 is itself about 2^158);
    - 2j = 2^30 <= B gives safety at 536,870,911;
    - 2(j+1) = 2^30 + 2 > B gives failure at 536,870,912.

    For prime fields, `DoubleQuadraticThreshold.prime_classification` avoids the Smooth instance entirely.
- E2 [L] `Frontier/ThreeRatesTwoHeadCorollary.lean` `smooth_production_window` and `production_endpoints` (flagship manifest).

**Route 2: literal named theorems, an independent proof chain.**
- E3 [L] `Frontier/_PrizeShapeLowRateExactPins.lean`:
  - `ArkLib.ProximityGap.Frontier.PrizeShapeLowRateExactPins.firstPrime_rateEighth_deltaStar_eq_half`;
  - `ArkLib.ProximityGap.Frontier.PrizeShapeLowRateExactPins.firstPrime_rateSixteenth_deltaStar_eq_half`.
- These state mcaDeltaStar(evalCode g_P1 2^30 (2^27-1) or (2^26-1), (2^128)^-1) = 1/2 on the named subgroup of ZMod P1, with no hypotheses.
- Their ingredients:
  - the predecessor counts, which give at most 2^30 bad scalars at n/2 - 1 errors over any field and any injective domain, with no characteristic hypothesis:
    - `HalfPredecessorRateEighthFullWiring.halfPredecessor_badScalar_filter_card_le_two_pow_thirty`, for 8k <= 2^30 (in `Frontier/_HalfPredecessorRateEighthFullWiring.lean`);
    - `HalfPredecessorRateSixteenthFullWiring.halfPredecessor_badScalar_filter_card_le_length`, at rate 1/16;
  - the ceiling `_PackingBudgetFirstJump.mcaDeltaStar_le_half_of_floor_eq_length`, which needs p/Q = n, k <= n/4 and 4 <= p - n, all of which hold at P1.
- Because 1/2 is a lattice value below 1, this pins the first failing count at n/2 = 536,870,912 (section 0).
- The closure is clean; the module is built (`All.lean:3100`).

**Evaluator links.**
- E4 [L] `SmoothProductionMcaExecutable.lean` `knownCount_correct` and `answer_correct`. Branch 3 of `knownCount` gives 536,870,912 at both rates. These are covered by the `collectAxioms` guard.
- E5 [run_cmd, not kernel] `ArkLib/Tests/ProximityPrize/GrandChallengeReview.lean`, lines 49-64, evaluates `answer` at both primes and checks `[some 536870912, some 536870912, some 715827882]`.
  - This is compiled evaluation, not a kernel proof.
  - The table's "execute in Lean" refers to it. It is not needed, since E1 to E3 are theorems.

### 2.4 P2 MCA rate 1/16, exact 715,827,882 (B = 2^31; floor(B/3) = 715,827,882)

- X1 [L] Literal named theorems in `SecondPrimeRankReview.lean`:
  - `ProximityPrize.SecondPrimeRankReview.grid_safe_iff`: epsMCA(RS(secondDomain, 2^26), e/2^30) <= 2^-128 exactly when e <= 715,827,881;
  - `interleaved_safe_iff`: the same at every width, as delta < 715827882/2^30;
  - `formulaValue` and `executableValue`.

  These are in the flagship manifest.
- X2 [L] `Frontier/SecondPrimeCubicExact.lean` `ArkLib.ProximityGap.Frontier.SecondPrimeCubicExact.secondPrime_rateSixteenth`: mcaDeltaStar(evalCode g 2^30 (2^26-1), epsStar) = 715827882/1073741824, with no hypotheses. It uses:
  - `received_budget`, `IntrinsicCubicPopulation.secondPrime_threshold_of_received_order`, `SecondPrimeCubicOnly.secondPrime_threshold_of_cubic_exclusion`;
  - the bad side, `TerminalCollinearHeadCount.secondPrime_threshold_of_head_cover` through `ThreeCoreSecondPrimeBracket.secondPrime_ceiling`.
- X3 [L] The general all-domain route:
  - `Frontier/SmoothCubicBudgetWindow.lean` `classification` and `rank_answer`;
  - `Frontier/UniversalCubicBudgetWindow.lean` `classification`, `prime_classification` and `family_cap` (at most 3(e+1) bad scalars for 671,088,640 <= e <= 715,827,881 when the characteristic exceeds 1,744,830,589);
  - `Frontier/TerminalCubicBudgetWindow.lean` `actual_cubic`, `successor_bad` (three heads through `ManyHeadLocatorMass.over_budget_128`) and `classification_of_family_bound`;
  - `Frontier/UnconditionalCubicPopulation.lean` `cap`;
  - `SecondBudgetSmoothReview.lean` `classification`.
- Arithmetic:
  - at e = 715,827,881, 3(e+1) = 2,147,483,646 <= B, so it is safe;
  - at e = 715,827,882, 3(e+1) = 2,147,483,649 > B, so it fails.
- Hypotheses at P2 hold: 2,013,265,923 <= B <= 2,147,483,648, and the characteristic is P2.
- All closures are clean.

## 3. Arithmetic recomputed (exact integers)

- P(1..8) = 671088640, 335544320, 223696214, 167772160, 134217728, 111848107, 95869806, 83886080. P(8192) = 81920.
- 4t - n - 4d = 8.
- 3P(1) + P(5) = 2,147,483,648 = B exactly. This is why the saturated quartet needs its own argument.
- 3P(1) + P(6) = 2,125,114,027 and 2P(1) + 2P(2) = 2,013,265,920.
- Saturated quartet: (63k+6)//4 = 2,113,929,217.
- Five heads: 15C - (3n+20d) = 134,094,898, and 13C > 3n + 13d.
- Collinear j-head caps for j = 4..16 are at most 1,917,506,412 (at j = 5).
- Worst allocation: W = 1,879,048,201, D' cap = 20,607,075, total 2,145,721,437 <= 2,147,483,648.
- P1: agreements(2^30, 2^27) = 492,131,670 and agreements(2^30, 2^26) = 425,022,806; both are below 536,870,913.
- P2 at rate 1/8: the two-head upper endpoint is 581,610,154, as in Lean `production_endpoints` (469762048, 581610154, 1163220311).

## 4. GAPS

- **GAP-1 (P2 1/8, lower endpoint, formal).** The missing lemma is:
  `theorem nonlinearComponentCap_logDerivPrice : TwoSurfaceFactorAccounting.NonlinearComponentCap TwoSurfaceFactorAccounting.logDerivPrice := fun dom u₀ u₁ F h₁ h₂ h₃ h₄ h₅ h₆ S q h₇ h₈ h₉ => LogarithmicComponentCap.logarithmic_component_cap dom u₀ u₁ F h₁ h₂ h₃ h₄ h₅ h₆ S q h₇ h₈ h₉`.
  - It relies on definitional unfolding of the two textually identical `logDerivPrice` constants.
  - It must be followed by `SecondPrimeEighthAssembly.eighth_safety` instantiated at F = ZMod P2, I = Fin 2^30, `dom = powDomain g`, with hF : 2^159 <= P2 and hchar : 72,477,573,270 < P2.
  - I checked by signature comparison that the binders match, but I could not compile it.
  - Until this is added and built, no theorem in the tree states Lo = 671,088,640 unconditionally.
  - `eighth_safety` is also absent from the flagship axiom manifest.
- **GAP-2 (P2 1/8, lower endpoint, written).** The geometric half of Theorem D' is written only, in `section-incidence-hodge-index.md`, Lemmas 2, 4, 6, 7 and 8. The missing formal lemma is that every family of distinct-scalar sections on an irreducible nonlinear factor satisfies cap (1). The Lean `logarithmic_component_cap` would replace it with the different but uniformly smaller `logDerivPrice`.
- **GAP-3 (citation).** eighth-rich-head-safety.md cites the "five-head incidence theorem" (`FiveHeadTrianglePacking.lean`) and the transverse and cluster bounds (`EighthCollinearOutlier.lean`).
  - The count-specific theorems there (`FiveHeadTrianglePacking.eighth` and `eighth_outlier`; `EighthCollinearOutlier.six`, `covered` and `five_force`) are stated at ceil((1-delta)n) = 394,264,576, which is e = 679,477,248, with population thresholds 1,216, 57 or 156.
  - They are not stated at t = 402,653,185 with threshold 81,920.
  - At this count, only the count-independent lemmas `four_incidence` and `cluster_cap` apply directly. Re-derivations at the correct count exist only as private theorems in `SecondPrimeEighthAssembly.lean`.
  - This is a citation gap, not a mathematical one.
- **GAP-4 (exact cells, evidence type).** "The three exact MCA counts execute in Lean" refers to a `run_cmd`, which is compiled evaluation and not kernel-checked. The kernel evidence is the theorems in 2.3 and 2.4.
- **GAP-5 (verification scope).** No Lean build was run, and the external packages VCVio and CompPoly were not scanned. The kernel-checked verdicts above rest on static closure scans plus the repository's own axiom guards (GrandChallengeReview `collectAxioms` and the flagship sweep). Neither of those guards covers `SecondPrimeEighthAssembly`.

## 5. ERRORS

No mathematical error was found in any of the eight endpoints. I found the following documentation errors.

- **ERR-1.** `docs/research/proximity-gap/carbon-alg-written-geometry-map.md`, §2, says: "Nothing in the tree discharges that interface for any price yet. Packet L1d (`LogarithmicComponentCap`) does not exist."
  - This is false at 622f3c924.
  - `Frontier/LogarithmicComponentCap.lean` exists, merged in 46da60b7b (2026-11-27 15:15, after the note's commit b5085d4e8 at 01:20).
  - Its `logarithmic_component_cap` has exactly the `NonlinearComponentCap logDerivPrice` signature.
- **ERR-2.** The same note says the 671.09M bound needs "refined prices" (Gauss-graph pole height and the Veronese dual-degree test) on top of BranchRegular.
  - The Lean assembly contradicts this. `SecondPrimeEighthAssembly.eighth_badCount_le` uses only the ordinary `logDerivPrice`, dominated by the D' price through `eighth_logDeriv_le_price` (by `decide`).
  - My recomputation confirms that logDerivPrice <= D' price on all allocations.
- **ERR-3.** `full-prize-review.md` is inconsistent with itself.
  - Its paragraph gives second-prime lower bounds of 313,234,001 and 534,325,001 at half and quarter rate.
  - Its table gives 313,250,001 and 534,425,001.
  - The eighth-rate value, 671,088,640, is consistent.
- **ERR-4 (stale status).** These statements describe the eighth-rate lower endpoint as resting on written geometry. In view of 2.1, L-A and L-B, they understate the formal status:
  - full-prize-review.md: "The other three safety endpoints on the second prime use written geometry alongside Lean ..." and "The geometric input from normalization and ramification is written";
  - eighth-rich-head-safety.md: "The lower endpoint uses the written tangent-head population estimate";
  - PROGRESS.md line 163.

## 6. Strongest certified values

| Endpoint | (i) Kernel-checked end to end (theorem literally in tree) | (ii) Written proofs, no gap found |
|---|---|---|
| P2 1/8 lower | 581,610,155 (`ThreeRatesTwoHeadCorollary.exact_mass_domain`); 671,088,640 needs only GAP-1's one-line composition | 671,088,640 |
| P2 1/8 upper | 679,477,248 (`EighthTransverseAttack.eighth`) | 679,477,248 |
| P1 1/8 lower and upper | 536,870,912 (`PrizeShapeLowRateExactPins.firstPrime_rateEighth_deltaStar_eq_half`; `SmoothTwoHeadProduction.curve`) | 536,870,912 |
| P1 1/16 lower and upper | 536,870,912 (`PrizeShapeLowRateExactPins.firstPrime_rateSixteenth_deltaStar_eq_half`; `SmoothTwoHeadProduction.curve`) | 536,870,912 |
| P2 1/16 lower and upper | 715,827,882 (`SecondPrimeRankReview.grid_safe_iff` and `interleaved_safe_iff`; `SecondPrimeCubicExact.secondPrime_rateSixteenth`) | 715,827,882 |
