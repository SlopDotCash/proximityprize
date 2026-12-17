STATUS: IN PROGRESS — batch 1 (24 commits, `34443ea761..7821ba6394`) audited; batch 2 (`7821ba6394..9c9c83a1f4`, 12 commits) under way.

# Lane 19 — independent audit of `origin/main` after `34443ea761`

Auditor: lane 19 (main-audit), swarm 2026-12-16. Nothing in this file is a result of mine about the
prize; it records what the commits of the parallel session claim, what evidence they contain, and
what I reran. No WRONG verdict so far. Problems found are of the OVERSTATED kind (wording, titles)
and a large UNVERIFIED-WRITTEN class.

## 0. Method

- Clean detached worktree of `origin/main` on the pilot box (`/home/user/pp-audit-main`), own `.lake`.
- **Lean.** `./scripts/lake-locked.sh build` of all 44 `.lean` files added in the range (the commits
  add files only, apart from `All.lean`): `Build completed successfully (20221 jobs)`, no
  `declaration uses 'sorry'` line. All 250 in-file `#print axioms` lines of these files report
  subsets of `{propext, Classical.choice, Quot.sound}`. Independently of the in-file prints I ran
  `Lean.collectAxioms` over **every** constant of the 44 modules (1,127 constants, 953 theorems):
  no other axiom anywhere (no `sorryAx`, no `Lean.ofReduceBool`/`native_decide`, no new `axiom`).
  `decide +kernel` (kernel reduction, not native) is used for the big integer checks. Token scan of
  the files for `sorry|native_decide|axiom|implemented_by|extern|unsafe`: none.
  Headline statements were read against the prose (section 2).
- **Probes.** All 28 scripts added in the range were rerun from the clean worktree in default mode,
  plus the optional modes the notes name (`--rotation-only`, `--prime 786433`, `--search`,
  `--upper`, `--controls-only`, `python -O` flag count, `combined_722350 --full`). All exit 0.
  The commits store no `_out_*` files; "recorded output" is therefore the figures printed in the
  notes, which I compared with the fresh output (headline integers, case counts, SHA-256 of the
  five-cubic transcript all match).
- **Independent recomputation** (no shared code with the audited scripts):
  `scripts/probes/s16_l19_sixteen_triangle_m8.py`, `scripts/probes/s16_l19_five_cubics_mu32.py`,
  outputs in `scripts/probes/_out_s16_l19_*.txt`.
- **Written arguments.** Read adversarially where a self-contained step exists; unverified steps
  are listed. Scope limit, stated once: the production-length written floors rest on chains of
  20+ earlier written notes (interpolation, local rank, Hilbert/Segre prices, persistence). I did
  not re-derive those chains; such claims get UNVERIFIED-WRITTEN, which is not a finding of error.
- Not re-audited: definitions and theorems that predate `34443ea761` (`epsMCA`, `mcaEvent`,
  `Code.Lambda`, `RankReview.*Answer`, `SponsorPaddedDeepMca`, `McaPoleFailure`,
  `StaircaseListBracket`, …). I read `mcaEvent`, `ReedSolomon.Smooth`, `RankReview.mcaAnswer`,
  `listAnswer`, `mca_floor_of_safe`, `list_floor_of_safe` and found them to be the intended
  objects (Smooth is structural: coset of a subgroup, 2-power length; it carries no claim).

Verdict vocabulary: CONFIRMED (evidence reproduced and it supports the claim as worded) ·
CONFIRMED-CONDITIONAL (true as a conditional/partial statement; the unconditional reading is not
established) · UNVERIFIED-WRITTEN (replays pass, but the claim rests on written mathematics that
neither Lean nor a probe establishes and that I could not check end to end) · OVERSTATED (the
wording says more than the evidence class supports) · WRONG.

## 1. Findings that need action, most consequential first

1. **Every "written" production floor moved in this range is still written only** (UNVERIFIED-WRITTEN):
   MCA 1/8 `751,506,825 → 751,541,937` and MCA 1/16 `859,957,825 → 859,981,825` (`6a288a4317`),
   list 1/4 `599,660,971 → 599,661,025` (`6a288a4317`), list 1/2 `351,391,825 → 351,392,825`
   (`ec98835952`), quarter-rate MCA ceiling `792,723,456` extended to more field orders
   (`7d19dd3dea`, `f0c14f0afb`). The Lean files attached to these commits (`PrizeEighth`,
   `PrizeSixteenth`, `PrizeCurves`, `HalfListWeightedFlag`, `QuarterBlockAnchor`,
   `QuarterPairedTargets`) prove arithmetic and counting lemmas only; none states an `epsMCA` or
   `Lambda` bound. The notes and `full-prize-review.md` say so; the commit **titles** ("Raise …
   bounds", "Extend the … failure range") do not. Under the honesty contract these are not advances
   until a Lean theorem or a probe of the claim itself exists. The gap between the Lean and the
   written MCA floors is 11.6M–13.3M errors per rate (section 3).
2. **Commit titles that say "Prove/Set/Determine" for results whose decisive step is written**
   (OVERSTATED, titles only; the notes carry the correct label): `157e728f04` ("Prove a stretched
   exponential saving…": no Lean, a written asymptotic theorem for `n ≥ 2^148`), `378c40f35f`
   ("Set the exact quarter-rate MCA cutoff at length 16…": upper side `M₇ ≤ 16` is a written
   incidence proof plus an external C++/SymPy census), `0fcc1e3647` ("Determine the length-32
   eighth-rate list threshold…": written reduction + census, no Lean), `c14b245696` ("Extend exact
   32-site affine MCA budgets…": written geometry; Lean has only the final summation),
   `60e3c97e1d`, `0676f5bb03` ("Exclude …": written).
3. **`full-prize-review.md`, "Exact small-budget results", budgets 1,413–4,959 at length 32**
   (OVERSTATED wording, `c14b245696`): the sentence states first MCA failure 29 / first list failure
   31 as fact and adds "Lean verifies the counting step from the local geometric bounds". The note
   itself says the geometric estimates, the construction and the operational application are
   written. The review sentence should carry the word "written", as the neighbouring length-32
   rate-1/8 paragraph does.
4. **`PrizeSmallNext.resolution_four`, `resolution_five_seven`, `PrizeSmallLines.resolution_eighty`,
   `resolution_one_sixty` are `noncomputable def`s**, not theorems: the value of the threshold
   (23, 24, 28, 29 last-safe) is the first component of the constructed `GrandListResolution`, not
   part of a `Prop`. The mathematical content is nevertheless carried by genuine theorems
   (`four_upper`, `five_lower`, `eight_lower`, `five_upper`, `four_hit_upper`, `three_hit_upper`,
   `three_hit_lower`, `two_hit_exact`), so the review's "Lean proves first failure at 24/25/29/30"
   is CONFIRMED; a one-line `theorem … : (resolution_four …).1 = 23 := rfl` would make the
   headline a statement rather than a term.
5. No probe or small-field count in the range is used to infer a production statement from small
   `p`. Where finite fields appear (`pp26-small`, `sixteen-cubic-triangle`) the transfer is by an
   explicit norm bound, and the reference-prime runs are used as supersets, which is the correct
   direction. The `p`-sweep discipline is respected.

## 2. One row per commit (batch 1)

Evidence classes: **L** Lean theorem · **P** probe with reproduced output · **W** written argument.
"axioms clean" = only `propext`, `Classical.choice`, `Quot.sound`, checked on every constant.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| 1 | `6a288a4317` Raise written BLS list and MCA safety bounds at rates 1/4, 1/8, 1/16 | `n=2^30`, every prime `p ≥ P_BLS`, every injective grid, every width, tol `2^-128`. MCA 1/8 first failure ≥ `751,541,937` (was `751,506,825`, +35,112; `A=322,199,888`). MCA 1/16 ≥ `859,981,825` (was `859,957,825`, +24,000; `A=213,760,000`). List 1/4 ≥ `599,661,025` (was `599,660,971`, +54). Lower ends only. | W + arithmetic P. L: `PrizeEighth` (3-round partial summation inequality, numerator signs), `PrizeSixteenth` (support restrictions, degree cut-offs, budgets; "does not identify the volume with the geometric degree"), `PrizeCurves` (+2 lines). | Three probes pass (98 s, 97 s, 187 s): `PASS agreements 322199888 safe errors 751541936`, 15,296 signed comparisons, 117,490 shapes; `PASS 213760000 859981825`; `first failure floor 599661025 gain 54`. Lean builds, axioms clean. I re-derived §1 of `pp26-eighth.md` (inequality (1)); it is correct. | **UNVERIFIED-WRITTEN.** Unverified: (a) the Segre/Hilbert price `4k³J₅(L;g,u)` and its linearity/positivity in `g`; (b) that prices may be conditioned on the final survivor; (c) the direct single-factor prices `C(h,d,w,a)`; (d) the four-grade graph count and "volume = geometric degree" at 1/16; (e) all interpolation/rank/persistence inputs of the cited predecessor notes; (f) completeness of the case routing. Probes check arithmetic of the certificate, not the geometry. |
| 2 | `ec98835952` Raise the written half-rate list floor to 351392825 with a 68-case replay | `n=2^30`, `k=2^29`, `p ≥ P_BLS`, injective grid, every width: list size ≤ `⌊p/2^128⌋` through `351,392,824` errors (`A=722,349,000`); floor `351,391,825 → 351,392,825`. | W + arithmetic P. L: `HalfListWeightedFlag` (largest numerical comparison, support guards, endpoint conversion). | `combined_722349` replay: `VERIFIED WRITTEN FIRST-FAILURE FLOOR 351392825 maximum charge 58371222312133416806634654957253427200` (= eq. (2) of the note); `flag_count_722349` (`-O`) and `combined_722350 --full` (68 cases, floor 351391825) pass; `probe_finite_jet_heights` passes. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** Unverified: the residual construction giving one primitive irreducible fourth-order equation with `R` regular trajectories; the triangular local-rank theorem; the cofactor-section charge `(8/3)(k+80)³φ`; discounted-degree inequality `Δ(H)+11 ≥ 28D`; the 68-triple census being exhaustive. The note's own label ("written") is accurate. |
| 3 | `7d19dd3dea` Extend the quarter-rate MCA failure range with independent four-leaf targets | Rate 1/4, `n=2^30`, smooth cosets, every width: first MCA failure ≤ `792,723,456` for `P_BLS ≤ p < 67623…577536 ≈ 1.16801·2^255` (ceiling otherwise `792,723,457`). Upper end, −1 error on an added field interval. | W + census P. L: `QuarterBlockAnchor.many` (pigeonhole/collision count from a supplied family), `QuarterBlockAnchorPrime` (Lucas certificate for `19131·2^241+1`, element of order `2^30`). | Probe passes (27 s) with the note's `ΣU, ΣO, ΣQ`, `M`; `--controls-only` passes. Lean builds, axioms clean. I checked by hand the MCA-witness part: degrees (`64m−1 < k`), the `67m` agreement count (`n − 67m = 792,723,456`), the no-joint-explanation argument, the collision budget `64·C(K,2) < 19(p−256)`. | **UNVERIFIED-WRITTEN.** Unverified: the reciprocal-tree identity fixing `L_T(a)²`; the two "necessary conditions" behind `O(e)`, `Q(e)` (they must be upper bounds on pairwise intersections for the inclusion–exclusion lower bound); correctness of the census enumerator (only its internal controls exist). |
| 4 | `f0c14f0afb` Extend the quarter-rate field range with unequal sibling targets and shared roots | Same ceiling `792,723,456`, now for `2^254 ≤ q < 68770…363456 ≈ 1.18782·2^255`. | W + census P. L: `QuarterPairedTargets` (numerical class bound, collision budget 14). | Probe passes (42 s), figures match. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN**, same open items as row 3 plus the "unavoidable collisions on the original grid" subtraction (19 → 14). Review wording ("extend the quarter-rate ceiling … to field orders below …") sits in the section headed **written**: acceptable. |
| 5 | `157e728f04` Prove a stretched exponential saving at two extra hits on dyadic grids | Dyadic cosets, four rates, `p` prime, `n ∣ p−1`: `L(k+2) ≤ P·2^{-Ω(J^{1/6})}`, `P=C(n,k+1)/n`, `J=min(n,log₂p)`; hence exact list first failure `n−k−1` for `P·2^{-2^{-23}n^{1/6}} ≤ B < P`, `n ≥ 2^148`. Not a `2^30` benchmark. | W only (+ regression P of small linear algebra). Later `7821ba6394` adds Lean for two lemmas (short kernel, two-omission inequality). | Probe passes (`PASS for the checked instances. The general theorem is a written proof.`). | **OVERSTATED (title) / UNVERIFIED-WRITTEN (content).** Title says "Prove"; the commit has no Lean and the block/lattice argument for its eq. (5) "remains written" by the note's own later edit. Explicit constant `2^{-23}` and threshold `2^148` unverified. |
| 6 | `378c40f35f` Set the exact quarter-rate MCA cutoff at length 16 for budgets 18 through 26 | `μ₁₆`-cosets, `k=4`, finite `F` with `16 ∣ q−1`, `B=⌊q/2^128⌋ ∈ [18,26]`, every width: first MCA failure = 8 (was known for `B ∈ {16,17}`). Needs `M₇ ≤ 16` (prior census, here extended to characteristics 307, 311, 313) and new `M₈ ≥ 27`. | Lower `M₈ ≥ 27`: L for algebra and local witnesses (`triangle_determinant`, `core_event`, `three_fresh_labels`, `fill_hole`) + exact cyclotomic P for the 24 distinct directions. Upper `M₇ ≤ 16`: W + external census. | Probe default and `--upper` pass (`seven-error upper bound replay passed with 307,311,313 retained`). Lean builds, axioms clean. **Independent recount** (`s16_l19_sixteen_triangle_m8.py`): rebuilt the pair from the note's formulas and enumerated *all* supports `|S| ≥ 8` of the literal definition: exactly 27 bad scalars at all 19 generic primes `p ≡ 1 (16)` below 1500 and at 65537, 786433; fewer than 27 only at primes on the note's exceptional list (17: 15, 97: 24, 113: 26, 337: 26). | Lower half **CONFIRMED** (probe-backed, independently reproduced in prime fields; extension fields covered by the norm argument, which I read and accept). Upper half **UNVERIFIED-WRITTEN** (226-vs-225 incidence contradiction of the earlier note; census replay passes but is the same code). Exact cutoff therefore **CONFIRMED-CONDITIONAL** on `M₇ ≤ 16`. Title "Set the exact cutoff" OVERSTATED relative to "computer-assisted written proof … not kernel-checked" in the note. Toy length. |
| 7 | `0fcc1e3647` Determine the length-32 eighth-rate list threshold at budget four | `μ₃₂`-cosets, `k=4`, char 0 or `p > 2^104`: at 20 errors every list ≤ 4; at 21 errors a list of 5 exists; so first failure 21 at budget 4, every width. | W (reduction + norm transfer) + exhaustive P; integral identities for the 5-word certificate. No Lean. | Probe passes in all three modes; table `(18,78,277,194,55)`, `(155,360,1352,960,55)` and SHA-256 `7c92ca26…` reproduced. **Independent recheck** (`s16_l19_five_cubics_mu32.py`): the five cubics have exactly 11 agreements each at 97, 193, 65537, 786433 and at the sponsor prime with the stated root; an independent implementation of the census (rotation only, no Galois reduction, no pair prefilter) finds 155 reps, 360 disjoint full triangles, 1,352 retained fourth heads, best five-head score 56 < 60 at both reference primes. I re-derived the slack bound `d+C ≤ 2`, the two-case choice of the triangle, filter (2) and the norm bound `p² ∣ N(Z) ≤ 2^208`: no gap found. | **CONFIRMED** as a computer-assisted result (probe-backed, independently recomputed; the written reduction is short and I checked it; not kernel-checked). Title "Determine" is acceptable with that qualifier. Toy length. |
| 8 | `c14b245696` Extend exact 32-site affine MCA budgets with intersecting three-site lines | `n=32`, `k=2`, odd characteristic, `q > 12,298,320`, `1413 ≤ B ≤ 4959`: first MCA failure 29, first list failure 31 (new part: `B ∈ [1413,1633]`); bound "≤ 1413 noncollinear planes with ≥ 4 hits among 32 points". | W geometry and construction; L `AffinePlaneDefect` proves only the global summation from supplied local bounds; P integer certificate. | Probe passes; Lean builds, axioms clean. Not independently tested (an upper bound over all point sets). | **UNVERIFIED-WRITTEN**; review sentence OVERSTATED (finding 3). Toy length. |
| 9 | `4304c341bc` Raise all four Lean MCA floors and project entire lists using MCA | `n=2^30`, `P_BLS ≤ p < 2^256`, smooth `D`: `mcaAnswer = some e` with `e ≥ 332,964,311` (1/2; was `…310`), `574,559,976` (1/4; was `574,553,031`), `737,647,589` (1/8; was `737,616,471`), `846,334,973` (1/16; was `846,304,255`). Safety on every injective grid, `p ≥ P_BLS`, every width. Plus `McaListProjection`: linear code of distance ≥ `D`, `ε_mca(L errors) < 1`, `E < D`, `2E ≤ D+L` ⇒ interleaved and scalar maximum list sizes agree at radius `E`. | **L**: `HalfMcaDegreeSlots.{safety,interleaved_safety,production}`, `TruncatedColumnMca.{safety,all_width,production}`, `McaListProjection.{fold_separates,exists_list_projection,lambda_eq,rs_lambda_eq}`. | Built; axioms clean. Statements read: `production` is `∃ e, RankReview.mcaAnswer D prizeThreshold k = some e ∧ floor ≤ e ∧ e ≤ ceiling` with only `P_BLS ≤ p`, `p < 2^256`, `[Smooth D]` as hypotheses; `safety` has only `P_BLS ≤ p`. No structure-field or named-hypothesis input. `McaListProjection` proof read line by line: correct. Probes pass. | **CONFIRMED** (Lean, end to end from the pre-existing library). These floors are superseded by row 10 at rates 1/4–1/16. |
| 10 | `5e3b7185b7` Recover graded row heights, raise three MCA floors and count shared roots | Same setting: `e ≥ 575,795,697` (1/4), `738,374,266` (1/8), `846,719,715` (1/16) (+1,235,721, +726,677, +384,742 over row 9); ceilings unchanged `792,723,457`, `926,941,185`, `1,000,341,505`. Width-equality radii raised to `434,917,611 / 690,551,032 / 838,949,181 / 926,676,337`. | **L**: `ClassCapColumnMca.{recover,safety,all_width,production}` with `GradedColumnRank`, `GradedPolynomialKernel`, `GradedColumnCertificate`, `GradedColumnMca`, `ClassCapMixedChain`, `ClassCapColumnSlots`; `McaProjectionProduction.{mca_lt_one,lambda_eq}`; `ReservedCollisionBudget`. | Built; axioms clean. `production` read: `safe j + 1 ≤ e ≤ SponsorPaddedDeepMca.ceiling j`, `safe = ![332964309, 575795696, 738374265, 846719714]`. `listRadius` values recomputed by hand as `⌊(n−k+1+mcaRadius)/2⌋`: all four correct. Review's "increases … 839, 3,641,530, 2,835,170, 2,023,277" recomputed against `SponsorTieredMca.safe`: correct. Probe passes. | **CONFIRMED** (Lean). Note: for rate 1/2 this module only inherits `332,964,309` safe and ceiling `520,093,697`; the review correctly cites `HalfMcaDegreeSlots` (`…311`, `520,093,680`) for that row. |
| 11 | `7037880413` Strengthen four operational list bounds and compare full lists at large radii | `n=2^30`, smooth `D`, every width, `listAnswer = some e`: for `P_BLS ≤ p < 2^256`, `e ≥ 591,291,769` (1/4, +467), `753,993,260` (1/8, +304), `860,761,411` (1/16, +62); for `2^255 ≤ p < 2^256`, `e ≥ 344,938,963` (1/2, +439), `591,367,086`, `754,062,350`, `860,825,294`; half rate up to `345,352,567` for `31·2^251 ≤ p < 2^256`; at `p = P_BLS` the half-rate floor stays `344,871,287`. | **L**: `LowerRateExchange.{sound,production,bracket}`, `StaircaseHalfAdaptive.{safe,bracket,simple_bracket,upper_band_gain,bls_floor_unchanged}`, `StaircaseChargeThreshold`, `McaProjectionProduction`. | Built; axioms clean. Statements read; `firstFloor`, `fieldFloor`, `simpleCut` literals equal the review's numbers; `OutputSound` instances are built from `decide`/`decide +kernel` facts, and the consumer `OutputSound.all_width` is pre-existing and axiom-clean. Probes pass. | **CONFIRMED** (Lean). |
| 12 | `bb451c8d2b` Prove four exact list cutoffs for dimension two on 32 roots | `n=32`, `k=2`, smooth coset, every width, `B=⌊|F|/2^128⌋`: first list failure 24 for `B=4`, 25 for `B ∈ {5,6,7}`; max list at 8 agreements = 5. | **L**: `PrizeSmallNext.{four_upper,five_upper,five_lower,eight_lower,exact_five}` + two `def` resolutions. | Built; axioms clean; statements read; probe passes. | **CONFIRMED** (Lean), with the `def` remark of finding 4. Toy length. |
| 13 | `e0f7c77597` Prove two affine budget intervals and test every extension of five fixed cubics | `n=32`, `k=2`: first list failure 29 for `B ∈ [80,154]`, 30 for `B ∈ [160,495]` (new: 80, 81, 160–164), all characteristics; written: `B ∈ [157,159]` at 30 errors when char `≡ 31 (64)`. | L for the two intervals (`PrizeSmallLines.{four_hit_upper,three_hit_upper,three_hit_lower,two_hit_exact}` + two `def`s); W for 157–159 (Lean has only `frobenius_leaf_obstruction*` and the `omega` bound `ordinary_charge_bound`). | Built; axioms clean; probe passes. | Intervals 80–154 and 160–495: **CONFIRMED** (Lean). 157–159: **UNVERIFIED-WRITTEN** (extraction of matchings from incidences is written; correctly labelled in the review). Toy length. |
| 14 | `bc6eda493f`, `56773d6916` Lossless affine-space lifting; exact affine and interleaved MCA errors equal the scalar line error | Any linear module code, finite field: `mcaError (AffineSpaceGenerator F (s+1)) (MC^⋈κ) δ = mcaError (AffineLineGenerator F) MC δ`. | **L**: `OperationalLosslessLift`, `OperationalSubspaceEscape`. | Built; axioms clean; statements read; probe passes. | **CONFIRMED** (Lean). No threshold change. |
| 15 | `b847fa0a48`, `4a1537ed1d` Exact generator interleaving below saturation; sharp conic example | If the scalar line error is `< 1`, every finite-seed generator has equal scalar and interleaved `mcaError`; a `q+1`-seed code with `ε=q/(q+1)` scalar and 1 at width two (`q ≥ 37` odd, char ≥ 5). | **L**: `OperationalGeneratorLossless`, `OperationalGeneratorJo26`, `OperationalGeneratorProduction`, `ConicGenerator*` (`eps_base_eq`, `eps_interleaved_eq_one`). `4a1537ed1d` alone is W + P; Lean arrives in `b847fa0a48`. | Built; axioms clean; probe passes. | **CONFIRMED** (Lean, after `b847fa0a48`). No threshold change. |
| 16 | `124b21b43b` Force two tight lines from four collinear predecessor witnesses | Half-rate predecessor `e=2^28−1`, subgroup, `p > 48n²`: a population of `e+2` bad parameters needs ≥ 89,478,486 lines; `e+3` has no collinear triple. Necessary conditions only. | L: `PredecessorLinePacking` (incidence step from hypotheses). W: apolar and subgroup inputs. | Built; axioms clean; probe passes. | **CONFIRMED-CONDITIONAL**: the Lean theorem is conditional on incidence hypotheses supplied by written notes; PROGRESS says "the apolar and subgroup steps are written". No threshold change. |
| 17 | `fbcde96eff` Exact contact orders exist …; the half-rate secondary step holds from a surplus inequality alone | `HalfListSecondaryStep.group_card_le_of_secondary_surplus`: bound on a heavy group **given** a numerical surplus inequality. | **L**; lane log states "What is not proved: `HeavyGroupBound`". | Built; axioms clean. | **CONFIRMED** as a conditional lemma, accurately reported. No threshold change. |
| 18 | `0676f5bb03`, `60e3c97e1d` Exclude two BLS dimension splits; low-degree locator series | At the half-rate BLS predecessor (`A=549,453,955`): an over-budget list has `r+s ≥ 133`, and `r+s=133 ⇒ 61 ≤ r ≤ 72`; `d_V ≥ s+4`, `dim V² ≥ 2s+5`. Necessary conditions on a hypothetical counterexample. | W; L for graded recurrence and selected inequalities (`PrizeSandwich`, `PrizeSquares`); P regressions. | Built; axioms clean; probes pass. | **UNVERIFIED-WRITTEN** (labelled so). No threshold change. |
| 19 | `69f82dd525`, `7821ba6394` Signed coefficient caps, reciprocal minors; primitive short kernels, two omissions, Galois rank, sparse jet contact | Auxiliary lemmas (`PrizeCurves`, `PrizeSecants`, `PrizePigeonhole`, `PrizeGaloisRank`, `PrizeLiftJets`). | **L**. | Built; axioms clean; probes pass. | **CONFIRMED** (Lean lemmas). No threshold change. |
| 20 | `0c47d5151c` Literature digests | Neither 2609.05870 nor 2612.20746 moves an endpoint. | Notes only; external proofs marked `[P-ext]` unchecked. | — | No claim to audit; wording is careful. |

## 3. Bracket table at length `2^30`, tolerance `2^-128`, as of `7821ba6394`

Inclusive bounds on the **first failing integer error count**. "Lean-proved" = axiom-clean theorem
about `RankReview.mcaAnswer` / `listAnswer` on every smooth domain, every prime
`P_BLS ≤ p < 2^256`, every positive width; rebuilt by me for the modules in the audit range, taken
from pre-existing modules otherwise (marked †, not rebuilt as targets but compiled as imports).

### MCA

| Rate | Lean-proved floor | Written-only floor | Lean-proved ceiling | Written-only ceiling |
|---|---:|---:|---:|---:|
| 1/2 | 332,964,311 | 344,548,886 | 520,093,680 † | 520,093,677 (520,093,638 for `p < 2^255`) |
| 1/4 | 575,795,697 | 588,098,623 | 792,723,457 † | 792,723,456 for `p < 2^255` and for `q <` 1.18782·2^255 |
| 1/8 | 738,374,266 | 751,541,937 | 926,941,185 † | — |
| 1/16 | 846,719,715 | 859,981,825 | 1,000,341,505 † | — |

### List decoding

| Rate | Lean-proved floor (`p ≥ P_BLS`) | Lean-proved floor (`p ≥ 2^255`) | Written-only floor | Lean-proved ceiling † | Written-only ceiling |
|---|---:|---:|---:|---:|---:|
| 1/2 | 344,871,287 † | 344,938,963 (345,352,567 for `p ≥ 31·2^251`) | 351,392,825 | 524,287,996 | 524,287,967 |
| 1/4 | 591,291,769 | 591,367,086 | 599,661,025 | 794,820,609 | — |
| 1/8 | 753,993,260 | 754,062,350 | 763,069,667 | 931,135,489 | — |
| 1/16 | 860,761,411 | 860,825,294 | 869,444,372 | 1,002,438,657 | — |

**Probe-backed at `2^30`: nothing.** No endpoint at production length is established by a probe.
The probes attached to the written floors recompute the arithmetic of a certificate whose meaning
depends on the written geometry; the probes attached to the Lean floors are redundant diagnostics.
Probe-backed results in this range exist only at lengths 16 and 32 (rows 6, 7).

No cell is closed. Every Lean bracket is wider than `1.4·10^8` error counts (narrowest: list 1/16,
`141,677,246`; MCA 1/16, `153,621,790`).

Field-dependent Lean ceilings quoted by the review and predating the range (not re-audited here):
half-rate MCA `520,093,656` for `p < 2^255` and `520,093,649` at `P_BLS`; half-rate list
`524,287,975` for `p < 2^255` and `524,287,964` at `P_BLS`.

## 4. Batch 2 (`7821ba6394..9c9c83a1f4`)

In progress; rows are added below when the build and replays finish.
