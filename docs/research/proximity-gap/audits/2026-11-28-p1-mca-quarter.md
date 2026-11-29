# Referee report: first prime P1, MCA, rate 1/4, cell [447,392,428 , 480,946,859]

Status: COMPLETE.

Reference checkout (read-only, clean, commit 622f3c924):
origin/main at 622f3c924
My scripts and outputs: scripts/probes/audits_2026_11_28/tools/

I did not run Lean or lake (the task forbids it). Every [L] verdict below is static: I read the statement
literally and scanned the whole import closure. "Kernel-checked" therefore means: a hypothesis-free theorem whose
statement is exactly the claim, with a closure free of every escape hatch. The theorem is also pinned in the CI axiom
gate. I did not observe a CI run for this commit (gap G1).

## 0. Setting, recomputed with exact integers (tools/arith_lo.py)

- n = N = 2^30 = 1,073,741,824 and k = 2^28 = 268,435,456. In Lean, `ReedSolomon.code dom 268435456` is
  `(Polynomial.degreeLT F 268435456).map (evalOnPoints dom)` (ArkLib/Data/CodingTheory/ReedSolomon.lean:65). Its
  dimension is n/4.
- P1 = 2^30(2^128+192)+1 = 365375409332725729550921208179070755120141565953. This is Lean `PrizeShapePrimeP30.P`, with
  primality by the Lucas certificate `prime_P` (decided on binary powering by kernel reduction; no native code).
- B = floor(P1/2^128) = 2^30 = n (`P_div_two_pow_128`), so a failure needs at least n+1 bad scalars.
- g = 303645430271030343624574566109998498685964493478 has order exactly 2^30 (`orderOf_g`; I re-checked this in Python).
  `canonicalDomain = KKH26RegimeSplit.powDomain g`, i ↦ g^i, enumerates the whole order-2^30 subgroup. Scaling
  X ↦ aX and re-indexing preserve the code, so the result covers every smooth coset of order 2^30 in F_P1.
- Event: `mcaEvent C δ u0 u1 γ` holds iff there is an S with |S| ≥ (1−δ)n, a codeword equal to u0+γu1 on S, and
  ¬`pairJointAgreesOn C S u0 u1` (ArkLib/Extensions/Data/CodingTheory/ProximityGap/Errors.lean:296-311).
  - `epsMCA C δ = sup_u Pr_γ[...] = sup_u #bad(u)/|F|` (`epsMCA_eq_iSup_badCount_div`, ArkLib/Data/CodingTheory/ProximityGap/MCALowerBound.lean).
  - `mcaDeltaStar C ε = sSup {δ ≤ 1 : epsMCA C δ ≤ ε}` (ArkLib/Data/CodingTheory/ProximityGap/MCAThresholdLedger.lean:86).
  - epsMCA ≤ 2^-128 ⟺ #bad·2^128 ≤ P1 ⟺ #bad ≤ B. This matches the task's definition.
- The event depends on δ only through ceil((1−δ)n) = n − floor(δn). The good set is therefore [0, e_first/n), and
  mcaDeltaStar = e_first/n exactly. So the Lean statement `447392428/n ≤ mcaDeltaStar ≤ 480946859/n` is literally
  equivalent to 447,392,428 ≤ e_first ≤ 480,946,859, which is the table cell (full-prize-review.md:16).
- Convention: I read "agrees on n−e sites" as |S| ≥ n−e (ABF26 Def. 4.3, as in Lean). The two endpoints do not depend on
  this choice:
  - Safety under "≥" implies safety under "exactly".
  - The Hi witness uses S = core ∪ {fresh site}, which has exactly n−e sites.

## 1. Lower endpoint Lo = 447,392,428 (claim: every pair is safe through 447,392,427 errors)

### Chain
Ledger and prose links:
- PROGRESS.md:254 (row "Quarter-rate MCA at the first designated prime").
- full-prize-review.md:16 and :223.
- integration-assessment-2026-11-21.md:16 and :35.
- quarter-rate-two-rich-cores.md.
- support-rank-thresholds.tex:362.

L1 [L] ArkLib/Research/ProximityGap/Frontier/QuarterRateCompleteSafety.lean, `named_bracket` (no hypotheses):
`447392428/1073741824 ≤ mcaDeltaStar (F := ZMod P) canonicalCode (2^128)⁻¹ ∧ mcaDeltaStar … ≤ 480946859/1073741824`.
- L1a `predecessor_eps`: for every finite F with (i:F)≠0 for 0<i≤1252698792, every injective D with |I| = 2^30, and
  RS dimension 2^28, `epsMCA(447392427/|I|) ≤ 2^30/|F|`.
- L1b `family_cap`: the bad set (fam.G, which is exactly the bad-event set by `BadScalarRichPointFamily.mem_G_iff`,
  _HalfPredecessorBadEventRichPointBridge.lean:162-198) has card ≤ 2^30. Its sub-steps:
  - QuarterRateRichSecants.lean `shared_equations`: two interpolants, (h=268435458, value degree 2, weight < t) and
    (16, value degree 3, weight < 2t).
  - QuarterRateSharedResultant.lean `surface_bounds`.
  - SecondPrimePrimitiveSurface.lean `primitive_surface`, `factor_cover`.
  - QuarterRateFactorDivisibility.lean `divides`.
  - QuarterRateCommonPopulation.lean `head_of_large_population` (uses hchar).
  - QuarterRateFactorSelection.lean `two_heads`.
  - QuarterRateRichSecants.lean `two_rich_cap`: two distinct secants with ≥ 223696215 labels each force ≤ n labels.
  - _TwoLargeCoreCount.lean `line_occupancy_le`.
- L1c _PrizeShapeRateHalfBracket.lean `latticeBoundary_le_mcaDeltaStar_of_predecessor_good` (a generic Hamming-step lemma)
  and `natCast_div_le_inv_of_mul_le` (here 2^30·2^128 ≤ P1).

L2 [L] ArkLib/Research/ProximityGap/Frontier/QuarterRateTwoRichFloor.lean, `named_bracket` (no hypotheses, same
statement). This is an independent second formal proof:
- `saturated_upper` → `exact_through_saturation` (an exact numerator 2(e+1) for 402653184 ≤ e ≤ 447392427,
  char > 1968526676) → `saturated_exact_cap` (#bad ≤ 894784856 at t = 626349397).
- Ingredients: QuarterRateDoubleInterpolation.lean `asymmetric_heavy_pair`; QuarterRateFreshPairExtension.lean
  `impossible_asymmetric`.
- TwoHeadLinearBudget.lean `errors` supplies the matching attack. It is needed only for the equality, not for the bound.

L3 [L] Definitions: _P1RateQuarterCanonicalCodeBridge.lean (`canonicalDomain`, `canonicalCode`, `evalCode_eq_canonicalCode`),
_P1RateQuarterScaleArithmetic.lean (F = ZMod P, N = 2^30, k = 2^28), _PrizeShapePrimeP30.lean, MCAThresholdLedger.lean, Errors.lean.

W1 [W] docs/research/proximity-gap/quarter-rate-two-rich-cores.md, §"Two interpolants", §"Two large affine families" and
§"Equality forces a constant cancellation direction". It imports population bounds from
W2 [W] three-rates-two-head-window.md §"Common factors and the remaining intersections" (vertical ≤ 16, irreducible quadratic
≤ 4128, non-secant linear ≤ 184, secant ≤ e+1), which in turn cites
W3 [W] second-prime-quadratic-discriminant.md §"Quadratic fibers and the Sylvester determinant".

C1 [C] There is no repository verifier for the e = 447392427 step. scripts/probes/probe_three_rates_two_head_window.py checks
only the affine inequalities of W2 for the window e ≤ 447392426. I re-ran it (it passes) and recomputed every W1 numeral
(tools/arith_lo.py).

### Verdicts
- L1, L2 [L]:
  - The statement read literally is exactly the cell's claim: same code (RS dimension 2^28 on the full order-2^30 subgroup
    of F_P1), same event (epsMCA / mcaDeltaStar of the 2-row MCA event), same numerals, quantified over all pairs.
  - No hypotheses. The internal hypotheses are discharged at P1: char bounds 1252698792 and 1968526676 < P1 via `CharP`,
    ceil(1−447392427/n)·n = 626349397, and 2^30·2^128 ≤ P1 (exact check: true).
  - File scan: no sorry, admit, native_decide, axiom, implemented_by or extern in any file named in the L1–L7 chains.
  - Independence: L1 and L2 do not import each other, and L1's closure does not contain QuarterRateDoubleInterpolation.
    Both reuse the same upper half (L4).
  - Closure scan (tools/closure_scan.py and tools/code_grep.py, comments stripped): the union closure of
    QuarterRateCompleteSafety, QuarterRateTwoRichFloor and QuarterRateApolarBracket is 820 tracked files. It contains:
    - no `axiom` declaration, no native_decide, no `decide +native`, no ofReduceBool, no implemented_by, extern, unsafe or
      opaque, and no run_cmd or addDecl;
    - exactly one `sorry`, in ArkLib/Data/CodingTheory/ListDecodability/Bounds/Linear.lean:1041 (`random_linear_lambda_lower`,
      GLMRSW22). Its only user is `random_linear_lambda_lower_exists` in the same file, and nothing in the closure uses either;
    - one custom tactic, `prime_checkpoint` (ArkLib/ToMathlib/NatPrimeCheckpoint.lean). It only builds kernel-checked
      proof terms;
    - no module from scripts/residual_axioms.txt (that file has no pinned axioms).
  - CI gate: all three `named_bracket` theorems are pinned in scripts/flagship_axioms.txt:355, :365 and :406. validate.sh
    runs scripts/axiom_audit.py, which fails on any axiom outside {propext, Classical.choice, Quot.sound}.
  - The modules are in the default target `ResearchProximityPrize` (root ArkLib.Research.ProximityGap imports them).
  - VERDICT: kernel-checked end to end, subject to compilation (G1).
- W1 [W]: I reconstructed the argument and every numeral matches:
  - Δ = 3t−3d−n = 2; h = 268435458; Q1 surplus hΔ−(n−2d) = 2; Q2 coefficients − 50n = 357913988.
  - Conditions per site are 17+17+16 (Q, Q_X, Q_Y on Y = u0(x)+Z·u1(x)). The double-root step is valid in every
    characteristic.
  - Counts: i=0 gives 805314678 and i=1 gives 984271648, both < n+1. Per-secant share is 357913923 > e/2+1, so c_i ≥ t−1
    by (L_i−1)(t−c_i) ≤ e.
  - The outside point has ≤ n−2(t−1)+3d = t agreements, so equality holds and |C1∩C2| = d. The difference directions are
    aD and bD, so there is ≤ 1 fresh label on the opposite core.
  - L_i ≤ 89478487+1 contradicts L_i ≥ 357913923.
  - The resultant degree bound (3−i)h+32 is valid via the Sylvester row bound deg_Z Res ≤ deg_Y(g)·D_f + deg_Y(f)·D_g.
  - The hypotheses under which W2's bounds are imported hold: t = 626349397 ≥ n/3+d = 626349396.33, d = n/4−1 is in range,
    and 2t < p.
  - VERDICT: no gap in the main line. I re-derived the 184-label bound of W2 completely. For the 4128 bound I checked the
    counting skeleton (|V| ≥ 2d+1−70n/2048, the 35-witness averaging, and (2014−102)(2d−70n/2048) > 2014d at d = n/4−1)
    but not the two per-site constants it quotes (see G2). The final inequalities tolerate any such bound below about 10^7.
- W2/W3 [W]: spot-checked as above.
- C1 [C]: reproducible. It checks arithmetic only, not the claim.

### Strongest certified Lo
- (i) Kernel-checked end to end: **447,392,428**, i.e. safe through 447,392,427. Two independent formal proofs exist; L2 even
  gives the exact maximum of 894,784,856 bad scalars at 447,392,427 errors.
- (ii) Written proof with no gap found: 447,392,428 (W1, modulo the spot-check G2).
- Lo is exact iff `splitPencil canonicalDomain`. This is Lean `FirstPrimeQuarterPencilReview.successor_failure`, outside
  this audit's endpoints. The pencil's existence is open.

## 2. Upper endpoint Hi = 480,946,859 (claim: an explicit pair has more than B bad scalars at 480,946,859 errors)

### Chain
Ledger and prose links:
- full-prize-review.md:16 and :223 ("Formal quarter-rate ceiling").
- integration-assessment-2026-11-21.md:16 ("Quarter-rate upper endpoint").
- docs/kb/deltastar-466-rate-quarter-common-factor-amplifier-2026-07-10.md.

L4 [L] QuarterRateApolarBracket.lean, `named_bracket.2` = _P1RateQuarterAdjacentExactPin.lean
`canonical_mcaDeltaStar_le_common_delta`. This is unconditional; the file's other theorems are conditional on
`PredecessorStructuredFloorResidual` and are not used. It calls:

L5 [L] _P1RateQuarterCommonFactorCanonicalBridge.lean `evalCode_commonFactor_mcaDeltaStar_le`: mcaDeltaStar(evalCode g N (k−1),
2^-128) ≤ δsat, where δsat = radiusNumerator/N and `radius_numerator_value : radiusNumerator = 480946859` (both in
_P1RateQuarterCommonFactorArithmetic.lean). Its inputs:
- `canonicalAmplifiedStack`.
- `saturatedScalarLabel`, `saturatedScalarLabel_injective` and `saturatedCertificate_card` (= N+2), all in
  _P1RateQuarterCommonFactorBadCount.lean.
- `canonical_saturatedScalarLabel_mcaEvent`, transported by _MCAReindexEquiv.lean `mcaEvent_reindex_reedSolomon_iff`.

L6 [L] _P1RateQuarterBadLabelFamilyConnector.lean `P1.mcaDeltaStar_le_of_N_add_two_badLabels` → MCAListBracketInterpolation.lean
`mcaDeltaStar_le_of_badStack` → MCAThresholdLedger `mcaDeltaStar_le_of_bad`. The price is 2^-128 < (N+2)/P1; the exact
check (2^30+2)·2^128 > P1 holds.

L7 [L] Events:
- _P1RateQuarterSaturatedSafeEvents.lean `saturated_safe_mcaEvent`: label −x, S = amplified core ∪ {x}, via
  `mcaEvent_of_affine_core_fresh`.
- _P1RateQuarterSaturatedUnsafeEvents.lean `saturated_unsafe_mcaEvent`: three labels c·x per hole.
- Construction: _P1RateQuarterCommonFactorConstruction.lean (common locator of degree 2d on residues 4 and 11; d new holes
  on residue 13) and _P1RateQuarterScaleConstruction.lean (μ16-quotient cubic directions 0, (1−λ)A(X^m), C(X^m)).

W4 [W] The KB note above. It describes the ledger: H = d+1, A = 2d, cores 8m+r+d, labels 16m+2, d = (m−2)/2 = 33,554,431,
T = 592,794,965 = (53m−2)/6, n−T = (43m+2)/6.

C2 [C] scripts/probes/probe_rate_quarter_common_factor_trade.py. It checks the ledger arithmetic and the hole-label modular
arithmetic (label distinctness and labels outside μ_n) for the d=1 step, and prints the saturated constants. It does not
check MCA events. I ran it (`python3 -B`, no files written): it passes and prints threshold 592794965 and radius numerator
480946859.

C3 [C] (mine) tools/hi_witness_real_classcheck.py. At the REAL parameters in F_P1 it re-derives from the Lean definitions:
- g's order and z = g^m with z^8 = −1; the λ identity C = (1−λ)A+λB.
- The actual value-coincidence sets on all 15 non-hole residues equal Lean's `baseCore` table; no triple-core residue
  exists; the safe-source mismatches hold.
- Hole values at residues 15 and 13 are ≠ 2 and pairwise distinct.
- All six hole constants c satisfy c^N ≠ 1, so they are separated from the labels −x ∈ μ_N, and the six coset identifiers
  c^m·z^res are distinct.
- Amplified core sizes are all 8m+r+d; labels = N+2; head degree 1+3m+2d = k−1.

Result: PASSED.

C4 [C] (mine) tools/hi_witness_small_analog.py. This rebuilds the identical recipe at m = 16 (N = 256, k = 64) and m = 64
(N = 1024, k = 256). For every claimed label it computes the literal agreement set S of the claimed head codeword and tests
non-jointness by exact interpolation. Results:
- m = 16 over p = 1000193, 1002241 and 1004033: all 258 = N+2 labels are distinct and bad, with min |S| = T = 141.
- m = 64 over p = 1017857: all 1026 = N+2 labels are distinct and bad, with min |S| = T = 565 (459 errors = (43m+2)/6).
- Control, m = 16 over the tiny field p = 65537: all events hold but only 250 labels are distinct. The field-specific
  separation conditions genuinely matter there; C3 and Lean verify them at P1.

### Verdicts
- L4–L7 [L]:
  - The statement read literally is right: RS dimension 2^28 on the same subgroup (`evalCode_eq_canonicalCode`), the same
    event, an explicit single pair, N+2 = 1,073,741,826 > B = 1,073,741,824 distinct bad scalars, at δ = 480946859/2^30
    exactly.
  - No hypotheses: `commonLocatorData := Classical.choice` of a proven Nonempty, and the theorem holds for every such locator.
  - The closure is the same clean 820-file closure as for Lo.
  - VERDICT: kernel-checked end to end, subject to compilation (G1).
- W4 [W]: consistent with Lean. Its arithmetic is independently confirmed.
- C2–C4 [C]: reproducible from the tree, or from my scripts.

### Strongest certified Hi
- (i) Kernel-checked end to end: **480,946,859**.
- (ii) Written plus independent computation with no gap found: 480,946,859.

## 3. GAPS (precise missing items)
- G1 (process, both endpoints). I could not observe a compilation of the closure at 622f3c924. What is missing is a recorded
  `#print axioms` output at this commit for `QuarterRateCompleteSafety.named_bracket`, `QuarterRateTwoRichFloor.named_bracket`
  and `QuarterRateApolarBracket.named_bracket` showing only {propext, Classical.choice, Quot.sound}, which the CI gate
  scripts/axiom_audit.py would produce. Static evidence is complete: the closure has no escape hatch, and the one sorry
  (`random_linear_lambda_lower`) is unused.
- G2 (written Lo chain only, minor). W1 imports "an irreducible common value-quadratic carries ≤ 4128 labels" from W2/W3
  "without changes". Two per-site constants inside that derivation are asserted, not derived in W2. The missing lemma is:
  "on each sign component of an irreducible value-quadratic common factor of total (Z,Y)-degree ≤ 16 and coordinate
  weight < t, at most 70 labels agree at a non-identity site, and at most 34 labels miss an identity site where the
  leading coefficient is not identically zero."
  - My own count gives at most about 30 and at most 14.
  - Any bound below about 10^7 suffices for W1.
  - The Lean proofs L1 and L2 do not use this lemma.
- No gap in the [L] chains themselves.

## 4. ERRORS
None found for either endpoint.
- I searched the ledger, review and manuscript claims for this cell (PROGRESS.md:254/255/256, full-prize-review.md:16/223,
  integration-assessment-2026-11-21.md:16/35, support-rank-thresholds.tex:362, quarter-rate-two-rich-cores.md). They agree
  with the Lean statements and contain no claim stronger than Lean.
- PROGRESS.md:255 says the successor reduction is "written". It is now also Lean (`QuarterSuccessorSplitCriterion.failure_iff`,
  `FirstPrimeQuarterPencilReview.successor_failure`). This understates the result and is not an error.
- The side claim in W1 that every smooth field with q < 2^256 has characteristic ≥ 2013265921 is correct. I checked it by
  exhaustive search over p ≡ ±1 mod 2^27; the minimum is (2013265921, f = 8).

## 5. Summary table
| Endpoint | Claimed | Status | Kernel-checked value | Written-sound value |
|---|---|---|---|---|
| Lo | 447,392,428 (safe ≤ 447,392,427) | kernel_checked_end_to_end (static; G1) | 447,392,428 | 447,392,428 (G2 minor) |
| Hi | 480,946,859 (N+2 bad scalars) | kernel_checked_end_to_end (static; G1) | 480,946,859 | 480,946,859 |
