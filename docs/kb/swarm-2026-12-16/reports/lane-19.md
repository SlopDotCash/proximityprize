STATUS: EXHAUSTED for `34443ea761..785ffd0448` (183 commits, nine batches): no WRONG verdict; OVERSTATED commit titles (written results titled "Raise/Prove/Settle/Exclude") and one review paragraph; every written production floor UNVERIFIED-WRITTEN; all Lean floor moves CONFIRMED; full `All.lean` build at `785ffd0448` succeeds (32555 jobs) with no `sorryAx` in the 216 modules changed since `e104039bb8`; pre-fix `SepticHalfWitness` still unclassified.

# Lane 19 — independent audit of `origin/main` after `34443ea761`

Auditor: lane 19 (main-audit), swarm 2026-12-16; batches 1–6 by the first lane-19 agent, batches 7–9,
the bracket update, the full build and the last `SepticHalfWitness` run by a second one. Nothing in this file is a result of mine about the
prize; it records what the commits of the parallel session claim, what evidence they contain, and
what I reran. No WRONG verdict. Problems found are of the OVERSTATED kind (wording, titles),
a large UNVERIFIED-WRITTEN class, and one repository-health finding (finding 1).

Batches: 1 = `34443ea761..7821ba6394` (section 2), 2 = `..9c9c83a1f4` (section 4),
3 = `..e777804e73` (section 5), 4 = `..58cf6f0567` (section 6), 5 = `..e104039bb8` (section 7),
6 = `..b1ce6ba426` (section 8), 7 = `..da913f40e0` (section 8A), 8 = `..7a3ab9fea4` (section 8B), 9 = `..785ffd0448` (section 8C). Per-batch build and replay
figures are at the head of each section; section 0 describes batch 1 and the common method.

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
  `scripts/probes/s16_l19_sixteen_double_extra_m8.py` (batch 4),
  `scripts/probes/s16_l19_cubic_fibres_mu64.py` (batch 6),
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

1. **Pre-existing Lean modules imported by `ProximityGap/All.lean` did not compile on `main`
   during the audited range** (repository health; found by compiling each pre-fix file in the
   clean worktree, under a memory watchdog). Each was repaired later by a small commit.

   | Module | Repaired by | Pre-fix result in my worktree |
   |---|---|---|
   | `Frontier/BinarySupportRank` | `9c9c83a1f4` | `Invalid alternative name `h`: Expected `ind``; `one_omission`, `bound`, `cover` on `sorryAx` |
   | `Frontier/McaForcedLift` | `54e048a36c` | same error; `prefix_value` on `sorryAx` |
   | `Frontier/LocatorJetHermite` | `b48e8ee9b5` | type mismatch after simplification |
   | `Frontier/SharedCircuitWindows` | `9589c2afd8` | four errors (application type mismatch) |
   | `Frontier/QuadraticRegular` | `6a414838b0` | `split_ifs` fails; six declarations on `sorryAx` |
   | `Frontier/FlatSurfacePopulation` | `e104039bb8` | `failed to synthesize`, deterministic timeouts at `elaborator` and `whnf` (peak 6.6 GB) |
   | `Frontier/CarbonMCAGenCurveIntervals` | `2f04f4f98f` | `(kernel) deterministic timeout` at line 824, then an unknown constant |
   | `Frontier/UniformThreeHeadExclusions` | `551a0b9b24` | `maximum recursion depth has been reached` |
   | `Frontier/P1HalfFourFiberStratum` | `dbdd6af648` | deterministic timeouts at `isDefEq` and `whnf` |
   | `Spartan/TightSecondCompleteness` (outside the prize cone) | `ea9c4a4f83` | `failed to compile definition, consider marking it as 'noncomputable'` |
   | `Frontier/SepticHalfWitness` | `9589c2afd8` | **unclassified**: four attempts, no error printed; killed by the system (exit 137), then stopped by watchdogs at 12.3 GB, at 18.2 GB after 122 s and (second auditor) at 24.5 GB after 259 s, still growing. The 32 GB shared box cannot take it. |

   `Extensions/…/ZeroKnowledge/FixedWorld` (`e17c86b790`, `rw` → `erw`) was not tested.
   Consequences: (a) while a module fails, it and every importer (`SharedCircuitPrimes` for
   `SharedCircuitWindows`, `LocatorJetExponential` for `LocatorJetHermite`, `JetSurfaceSafety` for
   `FlatSurfacePopulation`, and `All.lean` itself) produce no checked proof on `main`, so
   sentences such as "Lean proves the rank recursion, the cover inequality and uniqueness for one
   omitted block" (`PROGRESS.md`, `binary-pole-rank.md`) and the Lean paragraphs of
   `mca-forced-lift.md` and `shared-circuit-price.md` were not backed by a compiling file at those
   commits. For the second-prime half-rate MCA ceiling `369,098,752` ("Lean verifies the
   failure", `PROGRESS.md` 2026-12-12, via `SepticHalfFailure`, which imports
   `SepticHalfWitness`) the status at the pre-fix commits stays **unknown**: the pre-fix file
   neither failed nor finished within what this box can give it. (b) Every module I report as
   CONFIRMED was built by `lake` together with all of its transitive imports, so none of the
   brackets in section 3 depends on a file that failed. After the repairs all the named files
   build and are axiom clean in my worktree, and the importers `SharedCircuitPrimes`,
   `SepticHalfFailure`, `JetSurfaceSafety`, `LocatorJetExponential` build at `e104039bb8`
   (`Build completed successfully (19188 jobs)`). The failures are of the kind an upstream
   toolchain/Mathlib change produces (renamed induction case, changed `simp`/elaboration cost,
   noncomputability), not mathematical errors. The full `All.lean` build at `785ffd0448` succeeds
   (`32555 jobs`, section 10), so at that head every module of the cone compiles.
2. **Every "written" production floor moved in the range is still written only**
   (UNVERIFIED-WRITTEN). Batch 1: MCA 1/8 `751,506,825 → 751,541,937`, MCA 1/16
   `859,957,825 → 859,981,825`, list 1/4 `599,660,971 → 599,661,025` (`6a288a4317`), list 1/2
   `351,391,825 → 351,392,825` (`ec98835952`), quarter-rate MCA ceiling `792,723,456` on more field
   orders (`7d19dd3dea`, `f0c14f0afb`). Batch 2: list 1/4 `→ 599,662,225`, MCA 1/8 `→ 751,741,825`
   (`f492b7781e`), MCA 1/16 `→ 860,030,152` (`af7fecb2b4`). Batch 4: MCA 1/8 `→ 751,766,825`
   (`a1254b8988`), list 1/8 `763,069,667 → 763,069,706` (`4e9c59b6c2`). Batch 5: MCA 1/4
   `588,098,623 → 588,103,005` (`57913f4935`), MCA 1/8 `→ 751,767,825` (`d864b6a894`), first-prime
   eighth-rate list ceiling `918,552,552 → 918,552,551` (`96cff569f4`). Batch 6: MCA 1/4
   `→ 588,103,062` (`998bd32777`). Batch 7: MCA 1/4 `→ 588,118,973` (`83046f0322`), MCA 1/16
   `→ 860,041,825` (`02fbde2fe5`). Batch 8: MCA 1/4 `→ 588,131,623 → 588,133,423` (`8cc09452ac`,
   `b4765d6122`), MCA 1/16 `→ 860,045,825 → 860,111,825` (`11552f44eb`, `5219aa2eb6`), list 1/2
   `→ 351,443,842` (`d8feac042c`). Batch 9: MCA 1/4 `→ 588,136,823` (`a9e8502666`), MCA 1/8
   `→ 751,799,825` (`534cf9611d`), MCA 1/16 `→ 860,141,825 → 860,151,825` (`c816410154`,
   `0f14205e70`), list 1/2 `→ 351,445,312` (`98afa56c2f`), named-prime eighth-rate list ceilings
   `918,552,551 → 918,552,540` (`P1`) and `918,552,569 → 918,552,565` (`P2`) (`4a58e35d27`). Every
   replay of these certificates reproduces its printed figure (sections 8A–8C). The Lean files attached to
   these commits (`PrizeEighth`, `PrizeSixteenth`, `PrizeCurves`, `HalfListWeightedFlag`,
   `QuarterBlockAnchor`, `QuarterPairedTargets`, `PrizeCascade`, `PrizeSharp`, `PrizeClips`,
   `RetainedCascade`, `McaRetainedDenominator`, `PrizeSignedEighth`, `PrizeFourthQuarter`,
   `ProjectedEighth`, `ReciprocalPolePalette`, `McaThreeRoundOptimum`) prove arithmetic and counting
   lemmas only; none states an `epsMCA` or `Lambda` bound. The notes and `full-prize-review.md`
   say so; the commit **titles** ("Raise …", "add 25000 safe errors …") do not. Under the honesty
   contract these are not advances until a Lean theorem or a probe of the claim itself exists.
   The gap between the Lean and the written floors at `785ffd0448` is 9.9M–12.4M errors per rate
   for MCA and 4.2M–6.7M for lists (section 3).
3. **Commit titles that say "Prove/Set/Determine/Settle/Exclude" for results whose decisive step is written**
   (OVERSTATED, titles only; the notes carry the correct label): `157e728f04` ("Prove a stretched
   exponential saving…": no Lean, a written asymptotic theorem for `n ≥ 2^148`), `378c40f35f`
   ("Set the exact quarter-rate MCA cutoff at length 16…": upper side `M₇ ≤ 16` is a written
   incidence proof plus an external C++/SymPy census), `0fcc1e3647` ("Determine the length-32
   eighth-rate list threshold…": written reduction + census, no Lean), `c14b245696` ("Extend exact
   32-site affine MCA budgets…": written geometry; Lean has only the final summation),
   `60e3c97e1d`, `0676f5bb03` ("Exclude …": written); batches 2–4: `0c963bd194` ("reach the exact
   672-budget endpoint"), `9151926f31`, `d657c87162`, `58cf6f0567` ("Exclude …" dimension splits
   and combined dimension 133: written), `cb7a8642dd` ("Settle quarter-rate MCA through budget 28
   on sixteen sites": the note itself calls it "a computer-assisted written threshold proof" and
   says Lean "does not certify the finite tables or assemble the threshold theorem"),
   `6192b8e0b3` ("… and resolve 17 and 19": order 17 is Lean, order 19 is written plus a census).
   Titles that say "Prove" for genuine Lean theorems are accurate: `4304c341bc`, `3475a218a9`,
   `bedc09f695`, `9075fbcb12`, `2a5bf8399d`, `2f4b2ba92a`, `cbb2bb75bd`, `1a8c4dcb46`, `811e2b5d2c`.
   Batch 5 titles `57913f4935` and `d864b6a894` and batch 6 title `998bd32777` say "certify … errors"
   for written floors. Accurate "Prove" titles in batch 6: `a73322be97`, `7c64cb1936`, `0545c072a0`,
   `1fafa29beb`. Batches 7–9, written results under "Raise/Increase/Add/certify/Advance" titles:
   `83046f0322`, `02fbde2fe5`, `8cc09452ac`, `b4765d6122`, `11552f44eb`, `5219aa2eb6` (first half),
   `d8feac042c`, `a9e8502666`, `534cf9611d`, `c816410154`, `0f14205e70`, `98afa56c2f`; written
   results under "Settle/Resolve/Bound/Force/Exclude/classify": `faa99d7b92`, `c786e282e7`,
   `d6cff09df0`, `1679948422`, `32c2caa002`, `7a3ab9fea4`, `5d9711a7dc`, `45a82985e5`,
   `a383b0f397`, `689f4637e0`, `02a730ad4b`. In every case the note, PROGRESS and the review say
   "written". Accurate Lean titles in batches 7–9: `be7a03d821`, `563f6e9e3f`, `c78dd7bcfb`,
   `9f707c1feb`, `7bd85535ef`, `52e4d74cf1`, `9250fb8770`, `c69df68691` ("certify", Lean),
   `7810c24dd7`, `d16a8fc132`, `544db54f1f` ("certify", Lean), `78edc134e7`.
4. **`full-prize-review.md`, "Exact small-budget results", budgets 672–1,127 and 1,413–4,959 at length 32**
   (OVERSTATED wording, `c14b245696`, extended by `0c963bd194`): the sentence states first MCA failure 28 resp. 29 / first list failure
   31 as fact and adds "Lean verifies the counting step from the local geometric bounds". The note
   itself says the geometric estimates, the construction and the operational application are
   written. The review sentence should carry the word "written", as the neighbouring length-32
   rate-1/8 paragraph does. **Status at `785ffd0448`:** largely repaired. Batch 8 (`7bd85535ef`) and
   batch 9 (`78edc134e7`) prove the complete operational statements in Lean for budgets 704–1,127
   on smooth cosets and 1,419–4,959 on injective grids (rows H6, I7, CONFIRMED), and the review now
   names exactly those Lean intervals. The same paragraph still states the wider intervals
   631–1,127 and 1,374–4,959 without the word "written"; the parts 631–703 and 1,374–1,418 rest on
   written geometry (rows H7, I7).
5. **`PrizeSmallNext.resolution_four`, `resolution_five_seven`, `PrizeSmallLines.resolution_eighty`,
   `resolution_one_sixty` are `noncomputable def`s**, not theorems: the value of the threshold
   (23, 24, 28, 29 last-safe) is the first component of the constructed `GrandListResolution`, not
   part of a `Prop`. The mathematical content is nevertheless carried by genuine theorems
   (`four_upper`, `five_lower`, `eight_lower`, `five_upper`, `four_hit_upper`, `three_hit_upper`,
   `three_hit_lower`, `two_hit_exact`), so the review's "Lean proves first failure at 24/25/29/30"
   is CONFIRMED; a one-line `theorem … : (resolution_four …).1 = 23 := rfl` would make the
   headline a statement rather than a term.
6. **Two committed replays failed at their own commit** (`563f6e9e3f`, row H1):
   `probe_cubic_parent_mca.py` and `probe_taylor_parent_mca.py` exit 1 on a source-text
   cross-check because the Lean profile literals are wrapped over two lines. The arithmetic passes
   once the lines are joined, the Lean theorems do not depend on the scripts, and main repaired
   both scripts in `f370893e0a` (row I2). Tooling only.
7. No probe or small-field count in the range is used to infer a production statement from small
   `p`. Where finite fields appear (`pp26-small`, `sixteen-cubic-triangle`, `sixteen-cubic-double-extra`) the transfer is by an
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
| 8 | `c14b245696` Extend exact 32-site affine MCA budgets with intersecting three-site lines | `n=32`, `k=2`, odd characteristic, `q > 12,298,320`, `1413 ≤ B ≤ 4959`: first MCA failure 29, first list failure 31 (new part: `B ∈ [1413,1633]`); bound "≤ 1413 noncollinear planes with ≥ 4 hits among 32 points". | W geometry and construction; L `AffinePlaneDefect` proves only the global summation from supplied local bounds; P integer certificate. | Probe passes; Lean builds, axioms clean. Not independently tested (an upper bound over all point sets). | **UNVERIFIED-WRITTEN**; review sentence OVERSTATED (finding 4). Toy length. |
| 9 | `4304c341bc` Raise all four Lean MCA floors and project entire lists using MCA | `n=2^30`, `P_BLS ≤ p < 2^256`, smooth `D`: `mcaAnswer = some e` with `e ≥ 332,964,311` (1/2; was `…310`), `574,559,976` (1/4; was `574,553,031`), `737,647,589` (1/8; was `737,616,471`), `846,334,973` (1/16; was `846,304,255`). Safety on every injective grid, `p ≥ P_BLS`, every width. Plus `McaListProjection`: linear code of distance ≥ `D`, `ε_mca(L errors) < 1`, `E < D`, `2E ≤ D+L` ⇒ interleaved and scalar maximum list sizes agree at radius `E`. | **L**: `HalfMcaDegreeSlots.{safety,interleaved_safety,production}`, `TruncatedColumnMca.{safety,all_width,production}`, `McaListProjection.{fold_separates,exists_list_projection,lambda_eq,rs_lambda_eq}`. | Built; axioms clean. Statements read: `production` is `∃ e, RankReview.mcaAnswer D prizeThreshold k = some e ∧ floor ≤ e ∧ e ≤ ceiling` with only `P_BLS ≤ p`, `p < 2^256`, `[Smooth D]` as hypotheses; `safety` has only `P_BLS ≤ p`. No structure-field or named-hypothesis input. `McaListProjection` proof read line by line: correct. Probes pass. | **CONFIRMED** (Lean, end to end from the pre-existing library). These floors are superseded by row 10 at rates 1/4–1/16. |
| 10 | `5e3b7185b7` Recover graded row heights, raise three MCA floors and count shared roots | Same setting: `e ≥ 575,795,697` (1/4), `738,374,266` (1/8), `846,719,715` (1/16) (+1,235,721, +726,677, +384,742 over row 9); ceilings unchanged `792,723,457`, `926,941,185`, `1,000,341,505`. Width-equality radii raised to `434,917,611 / 690,551,032 / 838,949,181 / 926,676,337`. | **L**: `ClassCapColumnMca.{recover,safety,all_width,production}` with `GradedColumnRank`, `GradedPolynomialKernel`, `GradedColumnCertificate`, `GradedColumnMca`, `ClassCapMixedChain`, `ClassCapColumnSlots`; `McaProjectionProduction.{mca_lt_one,lambda_eq}`; `ReservedCollisionBudget`. | Built; axioms clean. `production` read: `safe j + 1 ≤ e ≤ SponsorPaddedDeepMca.ceiling j`, `safe = ![332964309, 575795696, 738374265, 846719714]`. `listRadius` values recomputed by hand as `⌊(n−k+1+mcaRadius)/2⌋`: all four correct. Review's "increases … 839, 3,641,530, 2,835,170, 2,023,277" recomputed against `SponsorTieredMca.safe`: correct. Probe passes. | **CONFIRMED** (Lean). Note: for rate 1/2 this module only inherits `332,964,309` safe and ceiling `520,093,697`; the review correctly cites `HalfMcaDegreeSlots` (`…311`, `520,093,680`) for that row. |
| 11 | `7037880413` Strengthen four operational list bounds and compare full lists at large radii | `n=2^30`, smooth `D`, every width, `listAnswer = some e`: for `P_BLS ≤ p < 2^256`, `e ≥ 591,291,769` (1/4, +467), `753,993,260` (1/8, +304), `860,761,411` (1/16, +62); for `2^255 ≤ p < 2^256`, `e ≥ 344,938,963` (1/2, +439), `591,367,086`, `754,062,350`, `860,825,294`; half rate up to `345,352,567` for `31·2^251 ≤ p < 2^256`; at `p = P_BLS` the half-rate floor stays `344,871,287`. | **L**: `LowerRateExchange.{sound,production,bracket}`, `StaircaseHalfAdaptive.{safe,bracket,simple_bracket,upper_band_gain,bls_floor_unchanged}`, `StaircaseChargeThreshold`, `McaProjectionProduction`. | Built; axioms clean. Statements read; `firstFloor`, `fieldFloor`, `simpleCut` literals equal the review's numbers; `OutputSound` instances are built from `decide`/`decide +kernel` facts, and the consumer `OutputSound.all_width` is pre-existing and axiom-clean. Probes pass. | **CONFIRMED** (Lean). |
| 12 | `bb451c8d2b` Prove four exact list cutoffs for dimension two on 32 roots | `n=32`, `k=2`, smooth coset, every width, `B=⌊|F|/2^128⌋`: first list failure 24 for `B=4`, 25 for `B ∈ {5,6,7}`; max list at 8 agreements = 5. | **L**: `PrizeSmallNext.{four_upper,five_upper,five_lower,eight_lower,exact_five}` + two `def` resolutions. | Built; axioms clean; statements read; probe passes. | **CONFIRMED** (Lean), with the `def` remark of finding 5. Toy length. |
| 13 | `e0f7c77597` Prove two affine budget intervals and test every extension of five fixed cubics | `n=32`, `k=2`: first list failure 29 for `B ∈ [80,154]`, 30 for `B ∈ [160,495]` (new: 80, 81, 160–164), all characteristics; written: `B ∈ [157,159]` at 30 errors when char `≡ 31 (64)`. | L for the two intervals (`PrizeSmallLines.{four_hit_upper,three_hit_upper,three_hit_lower,two_hit_exact}` + two `def`s); W for 157–159 (Lean has only `frobenius_leaf_obstruction*` and the `omega` bound `ordinary_charge_bound`). | Built; axioms clean; probe passes. | Intervals 80–154 and 160–495: **CONFIRMED** (Lean). 157–159: **UNVERIFIED-WRITTEN** (extraction of matchings from incidences is written; correctly labelled in the review). Toy length. |
| 14 | `bc6eda493f`, `56773d6916` Lossless affine-space lifting; exact affine and interleaved MCA errors equal the scalar line error | Any linear module code, finite field: `mcaError (AffineSpaceGenerator F (s+1)) (MC^⋈κ) δ = mcaError (AffineLineGenerator F) MC δ`. | **L**: `OperationalLosslessLift`, `OperationalSubspaceEscape`. | Built; axioms clean; statements read; probe passes. | **CONFIRMED** (Lean). No threshold change. |
| 15 | `b847fa0a48`, `4a1537ed1d` Exact generator interleaving below saturation; sharp conic example | If the scalar line error is `< 1`, every finite-seed generator has equal scalar and interleaved `mcaError`; a `q+1`-seed code with `ε=q/(q+1)` scalar and 1 at width two (`q ≥ 37` odd, char ≥ 5). | **L**: `OperationalGeneratorLossless`, `OperationalGeneratorJo26`, `OperationalGeneratorProduction`, `ConicGenerator*` (`eps_base_eq`, `eps_interleaved_eq_one`). `4a1537ed1d` alone is W + P; Lean arrives in `b847fa0a48`. | Built; axioms clean; probe passes. | **CONFIRMED** (Lean, after `b847fa0a48`). No threshold change. |
| 16 | `124b21b43b` Force two tight lines from four collinear predecessor witnesses | Half-rate predecessor `e=2^28−1`, subgroup, `p > 48n²`: a population of `e+2` bad parameters needs ≥ 89,478,486 lines; `e+3` has no collinear triple. Necessary conditions only. | L: `PredecessorLinePacking` (incidence step from hypotheses). W: apolar and subgroup inputs. | Built; axioms clean; probe passes. | **CONFIRMED-CONDITIONAL**: the Lean theorem is conditional on incidence hypotheses supplied by written notes; PROGRESS says "the apolar and subgroup steps are written". No threshold change. |
| 17 | `fbcde96eff` Exact contact orders exist …; the half-rate secondary step holds from a surplus inequality alone | `HalfListSecondaryStep.group_card_le_of_secondary_surplus`: bound on a heavy group **given** a numerical surplus inequality. | **L**; lane log states "What is not proved: `HeavyGroupBound`". | Built; axioms clean. | **CONFIRMED** as a conditional lemma, accurately reported. No threshold change. |
| 18 | `0676f5bb03`, `60e3c97e1d` Exclude two BLS dimension splits; low-degree locator series | At the half-rate BLS predecessor (`A=549,453,955`): an over-budget list has `r+s ≥ 133`, and `r+s=133 ⇒ 61 ≤ r ≤ 72`; `d_V ≥ s+4`, `dim V² ≥ 2s+5`. Necessary conditions on a hypothetical counterexample. | W; L for graded recurrence and selected inequalities (`PrizeSandwich`, `PrizeSquares`); P regressions. | Built; axioms clean; probes pass. | **UNVERIFIED-WRITTEN** (labelled so). No threshold change. |
| 19 | `69f82dd525`, `7821ba6394` Signed coefficient caps, reciprocal minors; primitive short kernels, two omissions, Galois rank, sparse jet contact | Auxiliary lemmas (`PrizeCurves`, `PrizeSecants`, `PrizePigeonhole`, `PrizeGaloisRank`, `PrizeLiftJets`). | **L**. | Built; axioms clean; probes pass. | **CONFIRMED** (Lean lemmas). No threshold change. |
| 20 | `0c47d5151c` Literature digests | Neither 2609.05870 nor 2612.20746 moves an endpoint. | Notes only; external proofs marked `[P-ext]` unchecked. | — | No claim to audit; wording is careful. |

## 3. Bracket table at length `2^30`, tolerance `2^-128`, as of `785ffd0448`

Inclusive bounds on the **first failing integer error count**. "Lean floor" / "Lean ceiling" =
axiom-clean theorem about `RankReview.mcaAnswer` / `listAnswer` on every smooth domain, every prime
`P_BLS ≤ p < 2^256`, every positive width; rebuilt and axiom-audited by me for the modules in the
audit range, taken from pre-existing modules otherwise (marked †, compiled as imports and by the
full `All.lean` build, not re-read). The floor halves hold more generally: every injective grid,
every prime `p ≥ P_BLS`. "Written-only" = the best bound the parallel session claims with a
written argument plus an arithmetic replay; every one of them is UNVERIFIED-WRITTEN.

### MCA

| Rate | Lean floor | Lean theorem | Written-only floor | Lean ceiling | Written-only ceiling |
|---|---:|---|---:|---:|---:|
| 1/2 | 334,677,596 | `ShiftedCubicMca.production` | 344,548,886 | 520,093,680 † | 520,093,677 (520,093,638 for `p < 2^255`) |
| 1/4 | 576,699,986 | `ShiftedCubicMca.production` | 588,136,823 | 792,723,457 † | 792,723,456 for `p < 2^255` and for `q <` 1.18782·2^255 |
| 1/8 | 739,433,444 | `ShiftedCubicMca.production` | 751,799,825 | 926,941,185 † | — |
| 1/16 | 848,180,423 | `ShiftedCubicMca.production` | 860,151,825 | 1,000,341,505 † | — |

Lean floor history since `34443ea761`: 1/2 `332,964,311` (`4304c341bc`) → `334,067,929`
(`3475a218a9`) → `334,353,221` (`bedc09f695`) → `334,447,657` (`cbb2bb75bd`) → `334,673,872`
(`563f6e9e3f`) → `334,677,596` (`7810c24dd7`); 1/4 `574,559,976` → `575,795,697` (`5e3b7185b7`) →
`576,305,478` → `576,430,942` → `576,695,678` → `576,696,135` (`c69df68691`) → `576,699,986`; 1/8
`737,647,589` → `738,374,266` → `739,279,042` → `739,320,307` → `739,421,221` → `739,430,045` →
`739,433,444`; 1/16 `846,334,973` → `846,719,715` → `847,907,947` → `847,967,371` → `848,161,506`
→ `848,177,290` → `848,180,423`.
Written floor history: 1/4 `588,098,623` → `588,103,005` → `588,103,062` → `588,118,973` →
`588,131,623` → `588,133,423` → `588,136,823`; 1/8 `751,506,825` → `751,541,937` → `751,741,825` →
`751,766,825` → `751,767,825` → `751,799,825`; 1/16 `859,957,825` → `859,981,825` → `860,030,152` →
`860,041,825` → `860,045,825` → `860,111,825` → `860,141,825` → `860,151,825`; 1/2 unchanged.

### List decoding

| Rate | Lean floor | Lean theorem | Written-only floor | Lean ceiling † | Written-only ceiling |
|---|---:|---|---:|---:|---:|
| 1/2 | 347,262,784 | `PinnedBlsHalf.bracket` | 351,445,312 | 524,287,996 | 524,287,967 |
| 1/4 | 594,075,857 | `PinnedBlsQuarter.bracket` | 599,662,225 | 794,820,609 | — |
| 1/8 | 756,446,319 | `PinnedBlsEighth.bracket` | 763,069,706 | 931,135,489 | — |
| 1/16 | 862,745,374 | `PinnedBlsSixteenth.bracket` | 869,444,372 | 1,002,438,657 | — |

Lean floor history: 1/2 `344,871,287` † → `345,008,792` (`2a5bf8399d`) → `346,557,504`
(`a73322be97`) → `346,562,532` (`be7a03d821`) → `347,262,784` (`9f707c1feb`); 1/4 `591,291,769`
(`7037880413`) → `593,120,906` → `593,377,011` (`7c64cb1936`) → `593,416,493` (`be7a03d821`) →
`594,075,857`; 1/8 `753,993,260` → `753,993,936` → `755,056,943` → `755,903,577` (`c78dd7bcfb`) →
`756,446,319`; 1/16 `860,761,411` → `860,761,853` → `861,034,112` → `862,312,162` →
`862,745,374`. The half-rate Lean floor is `max(347,262,784, adaptiveFloor p)`; the others are flat
on the band. Written half-rate floor `351,392,825` → `351,443,842` (`d8feac042c`) → `351,445,312`
(`98afa56c2f`), for joint lists.

### Named benchmark primes (only the cells touched in the range)

| Cell | Lean floor | Lean ceiling | Written only |
|---|---:|---:|---:|
| `P2 = 2^30(2·2^128+13)+1`, MCA 1/4 | 531,621,874 (`ReceivedLineCofactorQuarterAnswer.quarter_answer`, every smooth `P2` domain) | 553,648,129 | floor 536,020,001 |
| `P1`, list 1/8 | not touched | not touched | ceiling 918,552,552 → 918,552,551 → 918,552,540 |
| `P2`, list 1/8 | not touched | not touched | ceiling 918,552,569 → 918,552,565 |

### Evidence split

- **Lean-proved:** the floors and ceilings in the columns so labelled, plus: scalar and interleaved
  maximum list sizes agree through `435,659,284`, `690,868,655`, `839,422,201`, `927,300,165`
  errors on every injective grid over any finite field of characteristic at least the dimension
  and order above `⌊P_BLS/2^128⌋` (`FieldSizeProjection.lambda_eq`), at half rate through
  `440,709,899` for fields of order above about `1.76·10^53` (`ThirdOrderLineProjection.lambda_eq`),
  and `epsMCA ≤ 2^-77` at `344,548,885` errors (`bits77`, a 77-bit statement). These radii were not
  re-derived from the newer MCA floors.
- **Probe-backed at `2^30`: nothing.** Every production-length replay recomputes a certificate
  whose meaning depends on written geometry (written floors) or duplicates a Lean theorem.
  Probe-backed results in the range exist only at lengths 16, 32, 64 (rows 6, 7, D6, F6, H10):
  `M₈ ≥ 27`, `M₈ ≥ 29` on sixteen sites, the five-cubic list on 32 sites, the three-full-fibre
  bound on 64 sites, the D05 counterexample.
- **Written only:** the "Written-only" columns; every structural constraint on a hypothetical
  half-rate counterexample beyond the Lean bound `r+s ≥ 131` of `SharedLabelBound.bls_dimension`
  (dimension 134, surplus two and three excluded at 134, ≥ 152 complete fibres, ≥ 159 active
  quotient sites, locator degree ≥ `s+11`, …); the upper sides of the length-16 cutoffs; the 32-site
  intervals outside 704–1,127 (smooth) and 1,419–4,959 (injective).

No cell is closed. Lean bracket widths (ceiling − floor) at `785ffd0448`: MCA `185,416,084`,
`216,023,471`, `187,507,741`, `152,161,082`; list `177,025,212`, `200,744,752`, `174,689,170`,
`139,693,283` (rates 1/2, 1/4, 1/8, 1/16). The written floors, if formalized, would narrow the MCA
brackets by 9.9M–12.4M and the list brackets by 4.2M–6.7M; they would not close any cell.
No ceiling at a general prime moved anywhere in batches 1–9.

Field-dependent Lean ceilings quoted by the review and predating the range (not re-audited here):
half-rate MCA `520,093,656` for `p < 2^255` and `520,093,649` at `P_BLS`; half-rate list
`524,287,975` for `p < 2^255` and `524,287,964` at `P_BLS`.

## 4. Batch 2 (`7821ba6394..9c9c83a1f4`, 12 commits)

Build of the 27 changed or new modules at `9c9c83a1f4`: `Build completed successfully (20047 jobs)`,
no error, no `declaration uses 'sorry'`. `Lean.collectAxioms` over every constant: 27/27 modules
clean (797 constants, 639 theorems). Token scan clean. 17 probe scripts rerun in default mode, all
exit 0; the six `wild_padic` probes rerun with the documented arguments and compared with the
recorded files in `scripts/probes/wild_padic/outputs/`.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| B1 | `3475a218a9` Prove graded half-rate MCA safety through 334067928 and extend full-list equality | `n=2^30`, `k=2^29`: `mcaError ≤ 2^-128` at `334,067,928` errors on every injective grid, `p ≥ P_BLS`, every width; on smooth `D`, `P_BLS ≤ p < 2^256`: `mcaAnswer = some e`, `334,067,929 ≤ e ≤ 520,093,680` (+1,103,618). Width-equality radius at half rate `434,917,611 → 435,469,420`. | **L**: `HalfGradedMca.{safety,all_width,production,gain}`, `DerivativeProductElimination`, `DerivativeProductFlow`, `McaProjectionProduction`. | Built; axioms clean; `production` read against the prose; `435,469,420 = ⌊(536,870,913+334,067,928)/2⌋` recomputed; probe `half_graded_mca` passes (`PASS: exact arithmetic, literal jet slices, strict boundary checks`). | **CONFIRMED** (Lean). Superseded by D1. The commit also edits earlier `ClassCap*`/`Graded*` modules in place; they rebuild and stay axiom clean. |
| B2 | `f492b7781e` Raise quarter-rate list and eighth-rate MCA bounds with graded ranks and sparse derivatives | Written: list 1/4 first failure ≥ `599,662,225` (was `599,661,025`, +1,200; `A=474,079,600`); MCA 1/8 ≥ `751,741,825` (was `751,541,937`, +199,888; `A=322,000,000`). Every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P. L: `PrizeSharp`, `PrizeCascade` (local inequalities). | Probes pass: `RESULT agreements 474079600 safe 599662224 first failure floor 599662225 gain 1200`; `PASS certificate 322000000 safe 751741824 first failure at least 751741825 uniform cuts 16 signed comparisons 10852`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** Unverified: the graded-rank and sparse-derivative geometry that gives the certificate its meaning; inherited chain as in row 1. Review labels both as written. |
| B3 | `af7fecb2b4` Raise sixteenth-rate MCA floor by 48,327 and extend the dimension-pair ceiling to every width | Written: MCA 1/16 first failure ≥ `860,030,152` (was `859,981,825`; `A=213,711,673`). | W + arithmetic P. L: `PrizeClips` (accounting). | Probe passes: `PASS agreements 213711673 safe errors 860030151 first failure at least 860030152`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN** (labelled written in the review). |
| B4 | `0c963bd194` Charge repeated four-site line incidences to reach the exact 672-budget endpoint | `n=32`, `k=2`: budgets 672–1,127 first MCA failure 28, first list failure 31 (new part 672–806). | W geometry; L `AffineFourCoreRank` (summation from supplied local bounds); P integer certificate. | Probe passes; Lean builds, axioms clean. | **UNVERIFIED-WRITTEN**; title and review sentence OVERSTATED (findings 3, 4). Toy length. |
| B5 | `7c35dde662` Teichmüller depth, Jacobian rank, branch type and the Carlitz analogue give no criterion … | Negative result: five wild/p-adic invariants do not separate accidental split pencils; no endpoint moves. | P with recorded outputs; lane log `swarm-2026-12-16-wild-padic.md` ("All five seeds have a recorded negative verdict"). | Reran `depth_probe.py certs`, `root_counter.py`, `branch_probe.py`: byte-identical to the recorded files (28, 8, 8 lines). `depth_probe.py census 16 3 1300`, `sum_depth.py 128 257`, `equal_product_census.py 16 3 2500`: every output line (25, 1, 43) occurs in the recorded files. | **CONFIRMED** as a reproducible negative; claims no bracket. |
| B6 | `dc2a2ea4dc`, `9151926f31`, `d657c87162`, `502e1d562c`, `b1be6e445f`, `5fd91256d7` Common quotient / parameter fields; exclude splits (61,72) and (72,61); eleven-component bound; spare graph; pencil chain capacities | Necessary conditions on a hypothetical over-budget list at the half-rate BLS predecessor (`549,453,955` agreements). No endpoint moves. | W; L lemmas (`CommonAgreement*`, `CommonParameter*`, `PrizeCurvature`, `PrizeFiberRank`, apolar and pencil modules); P regressions. `5fd91256d7` also logs in `DISPROOF_LOG.md` that a proposed *strengthening* `dim W_a(U_2,V_j) ≤ (j−5a)_+` of its own bound `(j−4a)_+` fails at `(a,j)=(2,13)` (dimension 4 > 3); see section 9. | Lean builds, axioms clean; probes pass. | **UNVERIFIED-WRITTEN** (labelled so in PROGRESS). No threshold change. None of the six commits uses the refuted bound (section 9; an earlier version of this row misnamed the refuted bound as `(j−4a)_+`). |
| B7 | `9c9c83a1f4` Use the current strong induction case in the binary support rank proof | One-token repair of a pre-existing module. | L. | Pre-fix file compiled at `7821ba6394`: two errors, `sorryAx` in `one_omission`, `bound`, `cover`. Post-fix: builds, axiom clean. | **CONFIRMED** (fix). See finding 1. |

## 5. Batch 3 (`9c9c83a1f4..e777804e73`, 5 commits)

Build of 13 modules: `Build completed successfully (21691 jobs)`, no error, no sorry warning;
13/13 modules axiom clean (227 constants, 173 theorems). Seven probes rerun, all exit 0.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| C1 | `2f4b2ba92a` Use fixed Hasse jets for P2 quarter safety and bracket the answer on every smooth grid | Any finite field with `|F| ≥ 2^31·2^128` and `ringChar F > 826,480,455,764`, any injective domain of size `2^30`, `k=2^28`, every width: `epsMCA(530,004,682/2^30) ≤ 2^-128` (was `529,979,155`, +25,527). On every smooth domain over `ZMod P2`: `mcaAnswer = some e`, `530,004,683 ≤ e ≤ 553,648,129`. Scalar = interleaved list size for `δ·2^30 < 667,655,526`. | **L**: `FixedHasseQuarterSafety.quarter_safety`, `SecondPrimeQuarterAnswer.{quarter_safe,quarter_answer,quarter_lambda}` and eight supporting modules. | Built; axioms clean; statements read (`quarter_answer` assumes `ReedSolomon.Smooth D`, structural; both field guards are discharged for `P2` by `decide`); `P2 = 730750818665451459101842416358141509841924915201` recomputed; `667,655,525 = ⌊(805,306,369+530,004,682)/2⌋`. Probes pass (`PASS: exact replay only; universal claims are the Lean theorems`). | **CONFIRMED** (Lean). Superseded by D2. The review keeps the written `536,020,001` separate and says it "still require[s] formalization". |
| C2 | `00519dc33e` Sharpen the list populations at eighth and sixteenth rate by retaining boundary terms | Smaller written population bounds at the existing list endpoints minus one error; "Both improvements retain the same safe radius". | W + P. | Probe passes (417 s); prints the unchanged floor `869444372`. | No endpoint claimed; **UNVERIFIED-WRITTEN** for the population figures. |
| C3 | `e777804e73` Descend on complete locator fibres and bound degree using the largest polynomial subspace | At combined dimension 133: intrinsic locator degree ≥ `s+7`. Necessary condition only. | W; L `PrizeCastelnuovo`, `PrizeMaximalSupport` (subspace implication, finite comparisons); P. | Lean builds, axioms clean; three probes pass (`The geometry is written.`). | **UNVERIFIED-WRITTEN** (PROGRESS: "The quotient descent is written"). No threshold change. |
| C4 | `54e048a36c`, `ea9c4a4f83` Restore the strong induction proof for the MCA forced lift; Spartan fibre relation | One-token repairs of pre-existing modules. | L. | Pre-fix files compiled at `7821ba6394`: `McaForcedLift` fails (`prefix_value` on `sorryAx`); `TightSecondCompleteness` fails (`failed to compile definition … noncomputable`). Post-fix both build. | **CONFIRMED** (fixes). See finding 1. |

## 6. Batch 4 (`e777804e73..58cf6f0567`, 13 commits)

Build of 55 modules: `Build completed successfully (21399 jobs)`, no error, no sorry warning;
55/55 modules axiom clean (1,380 constants, 1,103 theorems); token scan clean. 19 probe and replay
scripts rerun in default mode, all exit 0 (the three C++ census sources were not compiled).
Independent recount: `scripts/probes/s16_l19_sixteen_double_extra_m8.py`.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| D1 | `bedc09f695` Raise all four MCA floors using shaped jet supports and extend full-list equality | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`: `mcaAnswer = some e` with `e ≥ 334,353,221` (1/2), `576,305,478` (1/4), `739,279,042` (1/8), `847,907,947` (1/16); gains `285,292 / 509,781 / 904,776 / 1,188,232`; ceilings unchanged. Safety on every injective grid, `p ≥ P_BLS`, every width. Width-equality radii `435,612,066 / 690,805,923 / 839,401,569 / 927,270,453`. | **L**: `PositiveJetMca.{safety,all_width,production,gain}`, `PositiveJetRank`, `PositiveJetSlots`, `PositiveJetCertificate`, `McaProjectionProduction`; `SupportMatchingObstruction` (limits of the method). | Built; axioms clean; `production` read (`safe j + 1 ≤ e ≤ ceiling j`, `safe = ![334353220, 576305477, 739279041, 847907946]`); the four radii recomputed as `⌊(n−k+1+safe)/2⌋`; probes pass (`PASS: four exact profiles, literal counts, boundary cases, adjacent-cutoff tests`). | **CONFIRMED** (Lean). Review table and "increases … 1,389,749 / 4,151,311 / 3,739,946 / 3,211,509" recomputed against `SponsorTieredMca.safe`: correct. |
| D2 | `9075fbcb12` Reduce P2 interpolation surfaces and prove quarter-rate safety through 530085876 | As C1 with `530,085,876` safe errors (guard `ringChar F > 826,357,040,884`); `P2` answer in `[530,085,877, 553,648,129]` (+81,194); list equality through `667,696,122`. | **L**: `QuadraticHasseQuarterSafety.quarter_safety`, `QuadraticHassePopulation`, `QuadraticOwnershipSurface`, `SecondPrimeQuarterAnswer`. | Built; axioms clean; statements read; `667,696,122` recomputed; probe passes (`4676 allocations agree in both implementations; slack=256164`, the PROGRESS figure). | **CONFIRMED** (Lean). |
| D3 | `2a5bf8399d` Prove a 345008792 half-rate list floor with variable support and derivative caps | `n=2^30`, `k=2^29`, every prime `p ≥ P_BLS`, every injective grid, every width: `Λ(interleaved, 345,008,791/2^30) ≤ ⌊p/2^128⌋`; on smooth `D`, `p < 2^256`: `listAnswer = some e`, `max(345,008,792, adaptiveFloor p) ≤ e ≤ ceiling p`; gain 137,505 at `P_BLS`. | **L**: `FlagBlsHalf104.{sound,safe,floor_of_answer,bracket,bls_gain,boundary}` with `Flag*`/`Layered*` rank modules. | Built; axioms clean (big checks by `decide +kernel`); statements read; replays pass (`floor=345008792, originalLeanGain=137505`). | **CONFIRMED** (Lean). The review's "For `p ≥ 2^255` the list lower bounds are 345,008,792 …" is consistent (`adaptiveFloor` at `2^255` is the smaller `344,938,963`). |
| D4 | `a1254b8988` Retain joint jet caps and add 25000 safe errors to eighth-rate MCA | Written: MCA 1/8 first failure ≥ `751,766,825` (was `751,741,825`; `A=321,975,000`), every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P; L `RetainedCascade`, `McaRetainedDenominator` (exponent/height algebra, budget arithmetic). The commit records in `DISPROOF_LOG.md` that an uncorrected Hessian under-counts a lattice third difference (2,301,480 against the exact 2,322,000) and prices with a parity guard instead. | Probe passes (136 s): `PASS agreements 321975000 safe errors 751766824 first failure at least 751766825 uniform cuts 16 signed comparisons 10864`, `shapes 183828` (both PROGRESS figures). Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** The parity guard concerns the new combined cap of this note (weights one and two), not the earlier certificates; the note states the counterexample to dropping it and the probe prices with the corrected cap. Whether the guard is sufficient in general is a written step I did not check. |
| D5 | `4e9c59b6c2` Force a shared ratio field at dimension 133 and raise eighth-rate list safety by 39 | Written: list 1/8 first failure ≥ `763,069,706` (was `763,069,667`; `A=310,672,119`). Plus a structural constraint at combined dimension 133. | W + arithmetic P; L `PrizeSignedEighth`, `PrizeDistinctFields` (comparisons, abstract rank and counting implications). | Probe passes: `agreement, safe, floor, cap 310672119 763069705 763069706 …`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN** (labelled written). |
| D6 | `cb7a8642dd` Settle quarter-rate MCA through budget 28 on sixteen sites with two outside decoders | `μ₁₆`-cosets, `k=4`, `16 ∣ q−1`, `16 ≤ ⌊q/2^128⌋ ≤ 28`, every width: first MCA failure = 8. New lower side: a pair with 29 bad labels at eight errors (`M₈ ≥ 29`) outside characteristics `{3,7,17,31,47,79,113}`, root-dependent at eleven further primes. Side results: maximum 22 for four noncollinear seven-site heads, 16 for a varying collinear direction. | L: `SixteenCubicBudgetWindow.characteristic` (window ⇒ `char ≥ 449` or `∈ {307,311,313}`), `TwoOutsideCubicDecoders`, `ThreeHeadExtraHole`, `CollinearCubicPacking`, `CubicGraphInversion` (hole completion, label distinctness, local MCA events). P: exact cyclotomic verifier; C++ censuses. Upper side `M₇ ≤ 16`: W + external census (row 6). | Lean builds, axioms clean; `characteristic` read. Four probes pass. **Independent recount**: rebuilt the pair from the note's formulas, solved the two outside-decoder equations and the hole, enumerated all supports `|S| ≥ 8` of the literal definition for every primitive root: exactly 29 bad scalars for all eight roots at the 17 primes `p ≡ 1 (16)` below 1300 not in the note's list and at 65537, 786433; number of good roots 2/8 at 97, 4/8 at 193, 337, 593, 6/8 at 241, 257, 0/8 at 17, 113 — the note's table exactly. Never more than 29. | Lower side `M₈ ≥ 29`: **CONFIRMED** (probe-backed, independently reproduced on prime fields; the extension-field cases `307^16`, `311^16`, `313^16`, `719^14` rest on the note's verifier alone). Threshold "= 8 for budgets 16–28": **UNVERIFIED-WRITTEN** on the upper side, as row 6. Title **OVERSTATED** ("Settle"); the note and review are accurately labelled. Toy length. |
| D7 | `6192b8e0b3` Prove scalar generator sharpness from order 23 in Lean and resolve 17 and 19 | Conic code with a `q+1`-seed generator: scalar error `< ` width-two error for every field of order ≥ 23 and characteristic ≥ 5; at `F₁₇` the scalar error is already 1; order 19 behaves like ≥ 23. Not a Reed–Solomon / prize statement. | **L**: `ScalarConicSharpTwentyThree.{canonical_scalar_sharpness,canonical_scalar_strict}`, `ScalarConicBoundarySeventeen.canonical_scalar_error_f17` and 15 supporting modules. Order 19: W + exhaustive one-tag census. | Built; axioms clean; statements read; probe passes (`max_one_tag_bad` 18 of 18 seeds at `p=17`, 18 of 20 at `p=19`). | Orders ≥ 23 and 17: **CONFIRMED** (Lean). Order 19: **UNVERIFIED-WRITTEN**; title says "resolve 17 and 19", PROGRESS says written. No threshold. |
| D8 | `58cf6f0567`, `7d116a3961`, `af5f187713` Exclude combined dimension 133; secant gain; nine excess locator degrees | At 549,453,955 agreements an over-budget half-rate list needs combined dimension ≥ 134; locator degree ≥ `s+9`; cubic multiples of dimension ≥ `s+13`. Necessary conditions. | W; L `PrizeDualSupport`, `PrizeSecantGain`, `CubicLocatorQuotient` (triangular independence, gluing, numerical comparison); P. | Lean builds, axioms clean; probes pass (`The general application is written.`). | **UNVERIFIED-WRITTEN** (PROGRESS: "The geometry is written"). No threshold change; titles say "Exclude"/"Force" without "written" (finding 3). |
| D9 | `b5b0b8445c` Price branch multiplicities in cyclic shift counts on apolar collision curves | Power-image degree ≥ `11,453,246,720` for non-toric collision curves in the half-rate predecessor. | W; L `ApolarOrbitWeights` (finite prices); a `DISPROOF_LOG` entry refuting the one-neighbour-per-point count. | Lean builds, axioms clean; probe passes. | **UNVERIFIED-WRITTEN.** No threshold change. |
| D10 | `b48e8ee9b5` Reduce singleton coefficients in the Hermite locator determinant proof | One-line change in a pre-existing module. | L. | Post-change module builds, axiom clean. | Builds. |

## 7. Batch 5 (`58cf6f0567..e104039bb8`, 11 commits)

Build of 18 modules: `Build completed successfully (20357 jobs)`, no error, no sorry warning;
18/18 modules axiom clean (421 constants, 339 theorems); token scan clean. Seven probe and replay
scripts rerun in default mode, all exit 0. This batch arrived late; headline Lean statements were
read, the written notes were read at their heads only.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| E1 | `cbb2bb75bd` Prove stronger MCA and full list equality bounds by covering each jet displacement | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`: `mcaAnswer = some e` with `e ≥ 334,447,657`, `576,430,942`, `739,320,307`, `847,967,371` (gains `94,436 / 125,464 / 41,265 / 59,424` over D1); ceilings unchanged. Safety on every injective grid, `p ≥ P_BLS`, every width. Width-equality radii `435,659,284 / 690,868,655 / 839,422,201 / 927,300,165`. | **L**: `PositiveJetCoverMca.{safety,all_width,production,gain}`, `PositiveJetCoverRank`, `PositiveJetCoverSlots`, `PositiveJetCoverCertificate`, `McaProjectionProduction`. | Built; axioms clean; `production` read (`safe = ![334447656, 576430941, 739320306, 847967370]`); radii and the review's "increases 1,484,185 / 4,276,775 / 3,781,211 / 3,270,933" recomputed: correct. Probe passes and prints its own limit: `LIMIT: fixed-profile support optimality only; no actual Taylor-rank lower bound or prize closure`. | **CONFIRMED** (Lean). |
| E2 | `1a8c4dcb46` Raise both lower-rate list floors using a constant cap on positive derivative factors | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`, every width: `listAnswer = some e` with `e ≥ 753,993,936` (1/8, +676) and `e ≥ 860,761,853` (1/16, +442); list size ≤ `⌊p/2^128⌋` at `753,993,935` resp. `860,761,852` errors on every injective grid, `p ≥ P_BLS`. | **L**: `FlagBlsEighth.{sound,safe,floor_of_answer,bracket,gain}`, `FlagBlsSixteenth.*`, `ConstantFlagRank`. | Built; axioms clean; statements read; replay passes (`1/16: floor=860761853, gain=442 …`, `4536 boundary tests: PASS`). | **CONFIRMED** (Lean). For `p ≥ 2^255` the earlier `LowerRateExchange` floors `754,062,350`, `860,825,294` remain the larger ones. |
| E3 | `811e2b5d2c` Extend full list and generator equality to both named primes by absolute counting | Any finite field `F` with `ringChar F ≥ k` and `|F| > ⌊P_BLS/2^128⌋`, any injective grid of length `2^30`: scalar and interleaved maximum list sizes agree through the E1 radii; each generator's interleaved error equals its scalar error up to the E1 MCA radius; `epsMCA` at that radius is at most `⌊P_BLS/2^128⌋/|F|`. | **L**: `FieldSizeProjection.{absolute_error,binary_bound,lambda_eq,generator_eq,benchmark_orders,prime_guards}`. | Built; axioms clean; statements read. | **CONFIRMED** (Lean). The MCA part is a `2^-31`/`2^-32` bound on the named primes, stated as such ("The count alone gives 31 and 32 bits"); it is not a `2^-128` safety statement there. |
| E4 | `57913f4935` Charge fourth-power contact at quarter rate and certify 588103004 safe MCA errors | Written: MCA 1/4 first failure ≥ `588,103,005` (was `588,098,623`, +4,382; `A=485,638,820`), every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P (64,360 triples); L `PrizeFourthQuarter` (alignment, witness identities). | Probes pass: `quarter MCA agreements, safe, first failure lower bound 485638820 588103004 588103005`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** Title says "certify"; PROGRESS says "The full argument remains written". |
| E5 | `d864b6a894` Project Early derivative products and certify 751767824 safe eighth-rate MCA errors | Written: MCA 1/8 first failure ≥ `751,767,825` (was `751,766,825`, +1,000; `A=321,974,000`). | W + arithmetic P; L `ProjectedEighth` (chamber and budget arithmetic). | Probe passes (166 s): `PASS agreements 321974000 safe errors 751767824 first failure at least 751767825 uniform cuts 16 signed comparisons 10864`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** Title says "certify"; PROGRESS says "The geometric proof remains written". The commit rewrites `probe_retained_cascade.py`, so D4's figure is no longer what the script on `main` prints. |
| E6 | `96cff569f4` Lower the first-prime eighth-rate list ceiling with disjoint reciprocal and opposite classes | First named prime `p₁` (budget `2^30`), every smooth coset, `k=2^27`, every width: a received word with ≥ `1,074,805,354` messages within `918,552,551` errors; list first failure ≤ `918,552,551` (was `…552`). | W + exact census P; L `ReciprocalPolePalette` (local identities, embeddings, arithmetic). Note: "The census and the production received-word existence statement are **not** kernel-checked". | Census rerun (421 s): `CERTIFIED 1074805354 messages; 918552551 errors; excess 1063530`, `independent coarse histogram matched cc546495…`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN** (accurately labelled). The census counts a combinatorial family; that every counted object is a distinct codeword within the radius is the written part. |
| E7 | `9354e1c246`, `c44a89d5d8` One-block limit for partial-agreement Frobenius certificates; literature screen and weighted cyclic cuts | Limits of two proof methods; no endpoint. | L `FrobeniusBlocks.{collapse,list_bound,production_gap}`, `PrizeOrbit`; P. | Built; axioms clean; probe passes. Statements not compared with the prose in detail. | No threshold claim. Lean lemmas build; prose not audited. |
| E8 | `9589c2afd8`, `6a414838b0`, `e104039bb8` (and `b48e8ee9b5` in batch 4) Repairs of pre-existing modules | Proof repairs, no statement change in the diffs I read (`SepticHalfWitness`, `SharedCircuitWindows`). | L. | Pre-fix `LocatorJetHermite` and `SharedCircuitWindows` compiled in the clean worktree: both fail (type mismatch; application type mismatch), see finding 1. Post-fix all build and are axiom clean. | **CONFIRMED** (fixes). |

## 8. Batch 6 (`e104039bb8..b1ce6ba426`, 15 commits)

Build of 34 modules: `Build completed successfully (21916 jobs)`, no error, no sorry warning;
34/34 modules axiom clean by `Lean.collectAxioms` over every constant (986 constants, 849
theorems; no `sorryAx`); token scan clean. Twelve probe and replay scripts rerun, all exit 0
(`probe_pp26_lift` in `--controls-only` mode; its full certificate, four C++ runs over
3.9·10^9 prefixes, was started under a 45-minute cap; see row F8).

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| F1 | `a73322be97` Count singular highest jets by resultant elimination and raise all four formal list floors | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`, every width: `listAnswer = some e` with `e ≥ 346,557,504` (1/2, +1,548,712), `593,120,906` (1/4, +1,829,137), `755,056,943` (1/8, +1,063,007), `861,034,112` (1/16, +272,259). List size ≤ `⌊p/2^128⌋` one error below each floor on every injective grid, `p ≥ P_BLS`. | **L**: `ResultantBlsHalf.{sound,safe,floor_of_answer,bracket,gain}`, `ResultantBlsQuarter.*`, `ResultantBlsEighth.*`, `ResultantBlsSixteenth.*`, `ResultantStaircaseList`, `ResultantListCounting`, `JetResultantDegree`, `JetSeparantElimination`, `WeightedJetResultant`. | Built; axioms clean; the four `safe` and `bracket` statements read; all four gains recomputed against the previous Lean floors; replay passes (`All fixed certificates and algebraic controls: PASS`). | **CONFIRMED** (Lean). The review's remark that the new floors exceed the earlier `p ≥ 2^255` floors is correct. |
| F2 | `7c64cb1936` Stabilize capped jet counts and prove the 593377011 quarter-rate list floor | As F1 at rate 1/4 with `e ≥ 593,377,011` (+256,105). | **L**: `SaturatedBlsQuarter.{sound,safe,bracket,gain}`, `SaturatedCappedSource`, `SaturatedResultantList`, `AllOrderResultantList`, `MixedJetElimination`. | Built; axioms clean; `safe`, `bracket` read. | **CONFIRMED** (Lean). |
| F3 | `0545c072a0` Prove third-order recovery at 77 bits and extend full half-rate list equality by 5050615 errors | `n=2^30`, `k=2^29`, any field with `ringChar ≥ k`: `epsMCA(344,548,885/2^30) ≤ E/|F|` with `E = 176050406148209811637536270370096070653843242300121251`; hence `≤ 2^-77` for `|F| ≥ P_BLS`; scalar = interleaved list size through `440,709,899` errors and generator preservation through `344,548,885` when `|F| > E`. | **L**: `ThirdOrderLineProjection.{accounting,recover,line_error,bits77,lambda_eq,generator_eq}`, `ThirdGradedProduction.certificate` and seven supporting modules. | Built; axioms clean; statements read; `440,709,899 = ⌊(536,870,913+344,548,885)/2⌋` and the gain `5,050,615` recomputed; probe prints the same `E` and `BLS bits 77`. | **CONFIRMED** (Lean), as a 77-bit bound. It is not a `2^-128` safety statement at `344,548,885`; file, note and PROGRESS all say so. |
| F4 | `998bd32777` Reserve the surviving MCA factor through three cuts and certify 57 more quarter-rate errors | Written: MCA 1/4 first failure ≥ `588,103,062` (was `588,103,005`; `A=485,638,763`). | W + arithmetic P (64,360 profiles); L `McaThreeRoundOptimum` (allocation optimum under three nested allowances). | Four probes pass: `agreements, safe errors, first failure lower bound 485638763 588103061 588103062`. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN.** Title says "certify"; PROGRESS and review say "The geometric argument remains written". |
| F5 | `1fafa29beb` Prove the label inequality for Reed–Solomon lists in Lean and discharge the first input of the dimension obstruction | Any field, any injective grid, any `k`, any marking with ≥ `k` hits per message: a list of distinct messages of degree `< k` has at most `C(r+s, r)` members (`r`, `s` bounds on the affine dimensions of messages and of unmarked-site locators); above the BLS budget `r+s ≥ 131`. | **L**: `SharedLabelBound.{card_le_choose,list_card_le_choose,bls_dimension}`. | Built; axioms clean; statements read; `C(130,65) ≤ ⌊P_BLS/2^128⌋ < C(131,65)` recomputed. | **CONFIRMED** (Lean). The steps to 132, 133 and 134 remain written (lane log `swarm-2026-12-16-half-list-floor.md` says so). |
| F6 | `363f5424c7` Exclude all graph components of a 64-site half-rate MCA overrun by reciprocal cubic transfer | Characteristic 0 or `> 3^56`: a degree-three rational map has at most three full fibres in a coset of `μ₆₄`; three are attained. Consequence at `n=64`, `k=32`, 15 errors, ≥ 17 bad scalars: locator component degrees 5 or 2+3 only; first failure for budgets 16, 17 stays in `{15,16}`. | W (norm transfer) + four finite-field censuses P; L `PrizeSecants` (reciprocal-minor algebra, integer cutoffs; pre-existing). | Probe passes (147 s, `maximum=3`). **Independent count** (`s16_l19_cubic_fibres_mu64.py`): all 70,288,470 pairs of disjoint triples with the first through a fixed site, modulo two primes near `2^31` that split `μ₆₄` (a superset of characteristic zero): 6,552 pairs have a third full fibre, none a fourth, at both primes. | Fibre bound in characteristic 0: **CONFIRMED** (probe-backed, independently reproduced). Transfer to characteristic `> 3^56` and the MCA consequence: **UNVERIFIED-WRITTEN**. No cutoff is claimed. Toy length. |
| F7 | `d9be4c37e9`, `8b16e259e5` Sum-133 sublist ceiling; common parameter at combined dimension 134 | Necessary conditions on an over-budget half-rate list at 549,453,955 agreements. | W; L `Combined133Ceiling`, `PrizeFieldRigidity` (projection and chain inequalities, numeric bounds); P. | Lean builds, axioms clean; probes pass (`PASS: 25 dimension splits, 450 coordinate cases, 75 projected recurrences`). | **UNVERIFIED-WRITTEN** (PROGRESS: "The geometry is written"). No threshold change. |
| F8 | `f992b4d33c` Certify cyclic locator ranks through degree five at both production primes | Coefficient transfer for quartic supports on 32,768 roots and quintic supports on 2,048 roots at the two named primes; three disjoint translates of such a quintic support are not fibres of a production pencil. | Exact computation P (C++), L `PrizeLift`. | `--controls-only` passes (`3488 disjoint-translate controls`); full certificate started under a 45-minute cap, result recorded below the table. Lean builds, axioms clean. | Controls reproduced; the full census is **UNVERIFIED** by me unless the note below the table says it finished. No threshold claim ("applies to the specified translates only"). |
| F9 | `9d9a0c4bc4`, `b1ce6ba426` Local affine choices for interleaved RS witnesses; sharp integer cascade accounting and source transfers | Constraints on constructions and on one relaxation; "leave the threshold intervals unchanged". | L `AffineSiteChoices.operational_rs`, `CascadeSharpness`; W tangent estimate; survey. | Built; axioms clean; `operational_rs` read; probes pass. | Lean lemmas **CONFIRMED**; the written tangent estimate `538,956,516` **UNVERIFIED-WRITTEN**. No threshold change. |
| F10 | `2f04f4f98f`, `551a0b9b24`, `dbdd6af648`, `e17c86b790` Repairs of pre-existing modules | Proof repairs. | L. | Pre-fix `CarbonMCAGenCurveIntervals`, `UniformThreeHeadExclusions`, `P1HalfFourFiberStratum` compiled under the watchdog: all three fail (finding 1). Post-fix all four build and are axiom clean. | **CONFIRMED** (fixes). |

Full `probe_pp26_lift` run: not finished when this version was committed.

## 8A. Batch 7 (`b1ce6ba426..da913f40e0`, 23 commits)

Auditor change: batches 7 onward are by a second lane-19 agent continuing the same method.
Build of the 16 changed or new modules at `da913f40e0`: `Build completed successfully (20111 jobs)`,
no error, no `declaration uses 'sorry'`. `Lean.collectAxioms` over every constant: 16/16 modules
clean (533 constants, 485 theorems; `AffineFlatPairPrice` uses only `propext`, `Quot.sound`).
Token scan clean (two hits are comments). 16 scripts rerun in default mode, all exit 0 except the
two norm-band probes, which require arguments; rerun with the documented sweep row
(`--nu 4 --bits 9 --which 1 --W 2`): brute force reproduces `z* = 2` as in `norm_band_sweep.tsv`;
`probe_norm_band_svp.py` needs `fpylll`, which is not installed (UNVERIFIED, no bracket at stake).
The decisive sixteenth-rate replay was rerun in its documented mode (row G3).

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| G1 | `be7a03d821` Prove recursive list floors 346562532 and 593416493 at the full 128-bit budget | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`, every width: `listAnswer = some e` with `max(346,562,532, adaptiveFloor p) ≤ e ≤ ceiling p` (1/2, +5,028) and `593,416,493 ≤ e ≤ ceiling p` (1/4, +39,482). List size ≤ `⌊p/2^128⌋` one error below, every injective grid, `p ≥ P_BLS`. | **L**: `RecursiveHalf.{sound,safe,floor_of_answer,bracket,gain}`, `RecursiveQuarter.*`, `RecursiveCappedList.OutputSound.{scalar,all_width}`, `RecursiveResultantList`, `AllOrderResultantList` (`285640c78c`). | Built; axioms clean; `safe` and `bracket` read; `OutputSound` read field by field: all eleven fields are numerical facts discharged by `decide`/`decide +kernel` or by proved lemmas (`block`, `cols`, `charge`), no hypothesis about codes. `replay_recursive_results` prints both floors, costs equal to the `budget` literals. | **CONFIRMED** (Lean). Superseded in batch 8 (H2). |
| G2 | `83046f0322` Raise the quarter-rate MCA first-failure floor to 588118973 by local contact discounts | Written: MCA 1/4 first failure ≥ `588,118,973` (+15,911; `A=485,622,852`), every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P. L `PrizeContactDiscriminant` (`7d093c3067`, `3cb5e37220`): integer contact inequalities only. | Probe passes: `PASS 485622852 588118972 588118973`. | **UNVERIFIED-WRITTEN**; title **OVERSTATED** (no "written"); the note says "factor selection and geometric assembly are written". |
| G3 | `02fbde2fe5` Increase the sixteenth-rate MCA safety floor by 11673 with quadratic contact budgets | Written: MCA 1/16 first failure ≥ `860,041,825` (+11,673; `A=213,700,000`). Intermediate step `860,030,825` (separant sections). | W + arithmetic P; L `QuadraticContactRebates` (six algebraic identities; "do not formalize the local contact theorem, graph geometry, or full MCA bound"). | Default probes pass (`860030825` intermediate); documented mode `--profile contact --agreement 213700000` passes (212 s): `PASS agreements 213700000 safe errors 860041824 first failure at least 860041825`. | **UNVERIFIED-WRITTEN**; title **OVERSTATED**. Superseded by H5/H6. |
| G4 | `faa99d7b92`, `c786e282e7` Settle ten / resolve twenty more dimension-two budgets | `n=32`, `k=2`: budgets 662–671 (char ≠ 3), then 642–661 (char ∉ {2,3}): first MCA failure 28, first list failure 31, smooth cosets, every width. | W geometry (≤ 662 resp. ≤ 642 five-rich noncollinear planes); L `AffineFlatPairPrice`, `MixedLinePairPrices` (summation and component arithmetic); P exact certificates and endpoint-prime witnesses. | Built; axioms clean; probes pass (`PASS: 662 five-hit upper bound certificate …`, `PASS: exact upper certificate 642; written geometry is required.`). | **UNVERIFIED-WRITTEN**; titles "Settle"/"Resolve" **OVERSTATED**. Toy length. Partly superseded by H11 (631) and by the Lean intervals of H10. |
| G5 | `303ae2e2c4` Sponsor contract as one closed proposition; three readings agree | `ContractFormulations`: for a `correctBoundary n (some e)` predicate, `sSup` of safe radii `= e/n`, not attained, last safe grid point `(e−1)/n`; `mcaDeltaStar = e/n`; `SponsorDetermination` (definition) and uniqueness of its answers. | **L**. | Built; axioms clean; statements read; `SponsorDetermination` quantifies over every finite field with `2^128 ≤ |F| < 2^256`, smooth `D`, `k ≤ 2^40`, the four rates, every width `m > 0`, tolerance `2^-128`. | **CONFIRMED** (Lean). No threshold. |
| G6 | `f79981a67a` Pointwise contact-order bound, occupancy second moment, mean-order combination (half-rate heavy factor) | Auxiliary rows of the half-rate secondary step. | **L** `HalfListOrderRows`. | Built; axioms clean. | **CONFIRMED** as lemmas; PROGRESS states that `HeavyGroupBound` remains a hypothesis and that the kernel floors do not move. Accurate. |
| G7 | `0705d7783f`, `7d093c3067`, `3cb5e37220`, `285640c78c` Local incidence under changing cuts, pinned Taylor prefixes; contact bounds; resultant iteration | Lemmas feeding G1 and batch 8. | **L** `LocalIncidence`, `PinnedJetCuts`, `PinnedLocalTests`, `PrizeContactDiscriminant`, `RecursiveResultantList`. | Built; axioms clean. | **CONFIRMED** (Lean lemmas). |
| G8 | `785cd88e76` Reverse even-direction collapse in the unique band; conjugate-collinearity core | Structural lemmas on pulled-back words; "No prize cell changes". | **L** `EvenDirectionCollapseUniqueBand`, `EvenLineConjugateCollinear`; P. | Built; axioms clean; two probes pass. | **CONFIRMED** (Lean lemmas). No threshold. |
| G9 | `4106978f1e`, `f0179679be`, `c71ab66b6b`, `34b8fa21dc`, `af5b202141`, `c54d6cac89`, `e9530a7456`, `935ba395f8`, lit/log commits | Negative or model statements: no Paley chain to a prize bound; linear-size-field list bounds vacuous on `μ_n`; carry/digit rigidity at generalized Fermat primes (model, "moves no endpoint"); norm-band first-moment threshold ("not a proof at production length"); characteristic-0 answer table ("a model"). | W + P. | All probes pass (`ALL CHECKS PASSED`, `arc_equidistribution` PASS, `digit_rigidity`, `s14_char0_answer_table`); norm-band brute force row reproduced. | No bracket claimed; labels accurate. Not audited beyond replay. |

Bracket moves in batch 7: Lean list floors 1/2 and 1/4 (G1, CONFIRMED); written MCA floors 1/4 and
1/16 (G2, G3, UNVERIFIED-WRITTEN); toy length-32 intervals (G4, UNVERIFIED-WRITTEN). The review
paragraph for budgets 642–1,127 still ended with "Lean verifies the counting step from the local
geometric bounds" (finding 4); batch 8 rewrites it (H10).

## 8B. Batch 8 (`da913f40e0..7a3ab9fea4`, 53 commits)

Build of the 108 changed or new modules at `7a3ab9fea4` (107 in the prize cone plus
`ArkLib.ProofSystem.Spartan.TightComposedComplete`): `Build completed successfully (21023 jobs)`, no `declaration uses 'sorry'`. The first two runs lost `RecursiveQuarter`, `WideSixteenthRank0`, `SaturatedBlsEighth`, `CubicParentMca` and `TaylorParentMca` to the out-of-memory killer (`Lean exited with code 137`, no Lean diagnostic) while two other lanes' builds, one of them a bare `lake build`, shared the box; rebuilt one at a time, all five succeed. `Lean.collectAxioms` over every constant: 108/108 modules clean (5,009 constants, 4,770 theorems; no `sorryAx`, no `Lean.ofReduceBool`, no new `axiom`). Token scan of the
changed `.lean` files for `sorry|native_decide|axiom|implemented_by|extern|unsafe`: clean (two hits are comments).
Probes and replays: 37 runs in the documented modes (from a snapshot of `7a3ab9fea4`), all exit 0
except as noted in the rows; the exploratory census directories (`transfer_overdetermined/`,
`p1_mca_half/`, `fewhead_circle_walk/`, the C sources) were not rerun.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| H1 | `563f6e9e3f` Prove four sharper operational MCA floors by quadratic and cubic Taylor identities | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`: `mcaAnswer = some e` with `e ≥ 334,673,872`, `576,695,678`, `739,421,221`, `848,161,506` (gains `226,215 / 264,736 / 100,914 / 194,135` over E1); ceilings unchanged. Safety one error below on every injective grid, `p ≥ P_BLS`, every width. | **L**: `CubicParentMca.{safety,all_width,production,gain}` (`safe = ![334673871, 576695677, 739421220, 848161505]`), `TaylorParentMca.*` (intermediate, 1/16 gain 0), `CubicTaylorParent`, `QuadraticTaylorParent`, `Taylor*`/`CubicParent*` certificate and rank modules. | Built; axioms clean; `production` read: hypotheses only `P_BLS ≤ p`, `p < 2^256`, `[Smooth D]`; `safety` only `P_BLS ≤ p`; the safety proof goes through `recover j D u w hchar`, a proved lemma. Gains recomputed against E1: correct. **The committed replays `probe_cubic_parent_mca.py` and `probe_taylor_parent_mca.py` exit 1 at their own commit**: their source-text cross-check looks for each profile literal on one line, and the Lean files wrap it. With line continuations joined (my copy, arithmetic untouched) both pass (`PASS: all polynomial/support certificates …`); `--all-ranks` needs `python-flint`, not installed. Main repaired the replays later in `f370893e0a` (not audited). | **CONFIRMED** (Lean). The replay failure is a tooling defect, not a defect of the theorem. |
| H2 | `c78dd7bcfb`, `a3d094fac6`, `9f707c1feb` Unrestricted-source list floors; pinned Taylor prefixes; raise four Lean list bounds | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`, every width: `listAnswer = some e` with `max(347,262,784, adaptiveFloor p) ≤ e` (1/2), `594,075,857`, `756,446,319`, `862,745,374 ≤ e`; `e ≤ StaircaseListBracket.ceiling p j`. Intermediate (`c78dd7bcfb`): `755,903,577` (1/8), `862,312,162` (1/16). List size ≤ `⌊p/2^128⌋` one error below on every injective grid, `p ≥ P_BLS`. | **L**: `PinnedBls{Half,Quarter,Eighth,Sixteenth}.{sound,safe,floor_of_answer,bracket,gain}`, `PinnedCappedList.OutputSound.{scalar,all_width}`, `PinnedResultantList`, `PinnedJetCount`, `PinnedProfile*` rank tables (42 modules); `SaturatedBls{Eighth,Sixteenth}`, `UnrestrictedResultantList`, `SharpSingularJet`, `WideSixteenthRank0..3`. | Built; axioms clean; `bracket` of all four read; `PinnedCappedList.OutputSound` read: nine fields, all numerical (`decide` or proved rank/source lemmas `PinnedProfile*.block`, `cols`, `surplus`, a `norm_num` charge). `replay_pinned_list_floors.py 2/4/8/16` and `replay_unrestricted_resultant.py` pass and print the four floors and the two intermediate floors; budget literals match. Gains recomputed. | **CONFIRMED** (Lean). |
| H3 | `8cc09452ac`, `b4765d6122` Raise quarter-rate MCA first failure to ≥ 588131623 (degree-nine band); add 1800 safe errors (filtration) | Written: MCA 1/4 first failure ≥ `588,131,623` (+12,650; `A=485,610,202`), then ≥ `588,133,423` (+1,800; `A=485,608,402`), every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P (64,360 profiles); L `QuarterNinthBand`, `QuarterFiltrationExtension` (order and budget implications). | Probes pass: `PASS 485610202 588131622 588131623`; `PASS 485608402 588133422 588133423`, `--only audit` (independent LP over 64,360 prefix profiles) passes. Lean builds, axioms clean. | **UNVERIFIED-WRITTEN**; titles **OVERSTATED** (no "written"; the notes and PROGRESS say written). |
| H4 | `11552f44eb`, `5219aa2eb6` Raise sixteenth-rate MCA safety by 4000; raise the sixteenth-rate MCA floor by 66000 and prove terminal price order | Written: MCA 1/16 first failure ≥ `860,045,825` (`A=213,696,000`), then ≥ `860,111,825` (`A=213,630,000`), every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P (801,151 shapes, 119/129 signed intervals); L `QuadraticContactRebates.{general_contact_budget,sixteenth_label_budget}` ("The hypothesis on the bill is external"), `JointLinearTerminal` (terminal price order). | Probes pass in the documented modes: `--profile contact --agreement 213696000` → `safe errors 860045824`; `--profile graded` → `safe errors 860111824`; `--profile frontier` → `860081824` (the intermediate `sixteenth-contact-windows` step); `probe_joint_linear_terminal` passes. | **UNVERIFIED-WRITTEN**; titles **OVERSTATED** ("Raise … floor"; "prove terminal price order" is accurate for the Lean part). |
| H5 | `d8feac042c` Advance the half-rate list floor by 51017 via marked fibres and grade-specific contact orders | Written: list 1/2 first failure ≥ `351,443,842` (was `351,392,825`; `722,297,983` joint agreements), every injective grid, `p ≥ P_BLS`, every width; "This result is for joint lists". | W + exact P (268 equation triples); L `HalfListMarkedComparison` (limiting arithmetic, case split). | `combined_722298 --jobs 4`: `VERIFIED joint list certificate {'agreements': 722297983, 'first_failure_at_least': 351443842, 'inventory': 268, 'tail': 68, …}` (706 s). Lean builds, axioms clean. | **UNVERIFIED-WRITTEN**; title **OVERSTATED**. |
| H6 | `7bd85535ef` Prove length-32 operational MCA and list intervals in Lean from full point-plane incidences | `n=32`, `k=2`, every finite field, every positive width, `B=⌊q/2^128⌋`: smooth coset and `705 ≤ B ≤ 1127` ⇒ good MCA radii exactly `δ < 28/32`, `mcaDeltaStar = 28/32`, list good iff `δ < 31/32`; any injective grid and `1419 ≤ B ≤ 4959` ⇒ MCA good iff `δ < 29/32`, list iff `δ < 31/32`. | **L**: `AffineCoreOperational.{scalar_iff,positive_width_iff,threshold,list_iff,three_agreement_iff,certified_five,certified_four}`, `AffineGeometricMcaBound.mca_five_count`, `AffineFullPlanes` and 12 supporting modules. | Built; axioms clean; Statements read: `scalar_iff` combines the Lean count `mca_five_count ≤ 705` with the pre-existing four-error failure; no geometric hypothesis is supplied from outside. Probe passes. | **CONFIRMED** (Lean). Toy length. This replaces part of finding 4: the review now states Lean only for 705–1,127 and 1,419–4,959, which is accurate. |
| H7 | `d6cff09df0`, `9250fb8770`, `52e4d74cf1` Bound five-agreement planes by 631; four-direction obstruction and unique differences; fourteen-site bound | Written: ≤ 631 noncollinear five-rich planes among 32 points (char 0 or > 7), hence budgets 631–1,127: first MCA failure 28, list 31 on every smooth 32-site coset. Lean: `FourteenCoreBound.at_most_twelve_cores` (≤ 12 four-site cores on 14 sites, any injective grid, char ∉ {2,3}), `AffineFourDirections`, `FourLineHighSites`, `FourPointDifferences`, `AffineDirectionPrices` (point prices, final inequality "given the geometric inequalities"), `AffineDirectionEndpoint` (a prime of budget 631). | W + L + P. | Lean builds, axioms clean; `at_most_twelve_cores` read; probes pass (`PASS: integer cap 631 under the written geometric exclusions`; `PASS 11-site F5 witness …`). I checked that no field of characteristic 3, 5 or 7 with `32 ∣ q−1` has `631 ≤ ⌊q/2^128⌋ ≤ 1127` (`3^87`, `7^49` fall in the range but have `q−1 ≢ 0 mod 32`), so the "every smooth coset" wording loses nothing to the characteristic restriction. | 631 interval: **UNVERIFIED-WRITTEN**; title "Bound … by 631" **OVERSTATED**. The three Lean lemmas: **CONFIRMED**. Toy length. |
| H8 | `1679948422` Bound cubic MCA at eight errors by 71 and classify fourteen further sixteen-site budgets | `μ₁₆`, `k=4`: `M₈ ≤ 71` on every injective sixteen-site domain over any field (was 117); budgets 266–279 first failure exactly 10 when `p^b > 2^160`, "under the six-hit census hypothesis". | W ("This written proof"); L `SixteenCubic{AnchoredPrices,CoupledGram,DirectionPrices,Overlap,SaturatedOverlap}` (packing and numerical parts); P. | Lean builds, axioms clean; five probes pass (`PASS: written unconditional M8<=71; global geometry is not end-to-end Lean`). | **UNVERIFIED-WRITTEN**; title **OVERSTATED** ("Bound", "classify"). Toy length. |
| H9 | `5d9711a7dc`, `32c2caa002`, `7a3ab9fea4` Dense full fibres; 152 complete fibres; Schwarzian test, surplus two and three excluded at dimension 134 | Necessary conditions on a hypothetical over-budget half-rate list at the BLS predecessor (`549,453,955` agreements): ≥ 144 locator roots, height ≤ 5,064,819; at `r+s=134` locator degree ≥ `s+11`, ≥ 152 complete fibres; surplus three excluded at 134. | W; L `DenseGridFibres`, `QuarticLocatorDescent` (575 numerical cells), `SchwarzianFibres` (algebraic and counting steps); P. | Lean builds, axioms clean; three probes pass. | **UNVERIFIED-WRITTEN** (PROGRESS: "The geometric argument is written"). Titles "Force", "exclude" **OVERSTATED**. No threshold change. |
| H10 | `0715953a73`, `fbeed75a3c`, `f2a119b920` Refute the coset dichotomy D05 (DISPROOF_LOG) | A refutation of a research target: explicit over-budget beyond-Johnson lists on `μ_n` whose agreement sets are not cosets (`n=16`: 35 members; `n=32, 64`: 574, 504). | P (end-to-end construction and agreement check). | `d05_coset_dichotomy.py --cases` passes (84 s); `capacity_spike.py` passes. | **CONFIRMED** as a reproducible counterexample to the stated target (by the committed probe only; no independent implementation). No bracket. |
| H11 | `ba824909e0`, `3ea80c445b`, `2f7c122049`, `5c8c976404` Conjugate pair for non-even explaining polynomials; carry lemma; grouped basis-product dimensions; Spartan relation ascription | Lemmas and models; `5c8c976404` adds a type ascription to an existing canonical proof (no statement change). | L (`EvenLineConjugateCollinear`, `DigitRigidityCarry`, `TightComposedComplete`); W + P (`pp26-matroidrank`). | Built; axioms clean; `probe_pp26_matroidrank` passes. | Lean parts **CONFIRMED**; matroid-rank formula **UNVERIFIED-WRITTEN** (labelled written). No threshold. |
| H12 | Census, literature and log commits of lanes 07, 08, 14 and the norm-band lane (`d1a601084f`, `bc7f488452`, `6e15cc441d`, `681b6d6a58`, `a2b062e4d8`, `07f71a3bf1`, `b7e1576d06`, `8e93a5b609`, `a42c0dc425`, `164617d951`, `e2108486b3`, `903823388b`, `5022ae3500`, `56edf8e6f5`, `7367a1d2af` and their follow-ups) | Finite-field and characteristic-0 censuses of accidental three-fibre pencils on `μ_32`, `μ_16`; circle-walk necessary condition; binary Paley filter; literature reads; a four-rate comparison table. All state "no endpoint moves"; `a2b062e4d8` corrects an earlier admitting-prime list (353 admits, 577 and 1153 do not) and `bc7f488452` flags a completeness bug (affine orbit reduction gives false negatives over `F_p`) in shared search tooling. | P (C and Python), W, `[C]`/`[H]` labels. | `probe_paley_four_fiber_f2`, `probe_prize_comparison`, `s14_gabizon_2048_compare --self-test` pass; `probe_norm_band_surplus.py` needs `--nu --z` (not rerun); the census programs were not rerun. | No bracket; labels accurate as far as read. The two corrections are disclosed by the authors in the commits themselves. Census results **UNVERIFIED** by me. |

Bracket moves in batch 8: Lean MCA floors at all four rates (H1) and Lean list floors at all
four rates (H2), CONFIRMED; written MCA floors at 1/4 and 1/16 (H3, H4) and the written half-rate
list floor (H5), UNVERIFIED-WRITTEN; toy length-32 intervals (H6 CONFIRMED, H7
UNVERIFIED-WRITTEN) and sixteen-site cubic budgets (H8, UNVERIFIED-WRITTEN). No ceiling moved.

## 8C. Batch 9 (`7a3ab9fea4..785ffd0448`, 28 commits)

This batch arrived during the audit; it was checked at the depth of batch 5: the Lean
headline statements of the bracket-moving commits were read, all modules were built (by the full
`All.lean` build of section 10) and axiom-audited, and the bracket-relevant replays were rerun in
their documented modes from a snapshot of `785ffd0448`. Written notes were read at their heads only.
`Lean.collectAxioms` over every constant of the 68 changed modules: 68/68 clean (2,465 constants, 2,180 theorems); token scan clean. 33 replays run, 29 exit 0; `pole_overlap_refinement.py` stopped by my 30-minute cap, `probe_third_taylor_parent.py` and `probe_taylor_strip_filtration.py` need `python-flint` (not installed); none of the three carries a bracket figure in a row below.

| # | Commit | Claim (exact) | Evidence in commit | Reran | Verdict |
|---|---|---|---|---|---|
| I1 | `c69df68691`, `7810c24dd7` Reshape Taylor supports; retain scalar height through differentiation and raise all four Lean MCA bounds | `n=2^30`, smooth `D`, `P_BLS ≤ p < 2^256`: `mcaAnswer = some e` with `e ≥ 334,677,596`, `576,699,986`, `739,433,444`, `848,180,423` (gains over H1 `3,724 / 4,308 / 12,223 / 18,917`); ceilings `CubicParentMca.ceiling`. Safety one below on every injective grid, `p ≥ P_BLS`, every width. | **L**: `ShiftedCubicMca.{safety,production,gain}` (`safe = ![334677595, 576699985, 739433443, 848180422]`), `ShapedCubicMca`, `CubicSupportBudget`, `ShiftedHeightChain`, `ShiftedJetHeight`, `ActualHeightAgreement`; `CubicParentCertificate` gains `certificate_with_height` and keeps `certificate` as a projection. | Statements read; gains recomputed (support reshaping `0 / 458 / 8,825 / 15,785`, then `3,724 / 3,850 / 3,398 / 3,132`). `probe_shaped_cubic_mca`, `probe_shifted_cubic_mca` pass. | **CONFIRMED** (Lean). |
| I2 | `f370893e0a` Replay wrapped Taylor and cubic profile constants | Repairs the replay defect of H1. | Script change. | `probe_cubic_parent_mca.py`, `probe_taylor_parent_mca.py` now pass unmodified at `785ffd0448`. | **CONFIRMED** (fix). |
| I3 | `d16a8fc132`, `544db54f1f` Prove quarter-rate MCA safety through 531217287 errors on the second prime; select cofactor witnesses and certify 531621873 | Any finite field with `|F| ≥ 2^31·2^128`, `ringChar F > 1,409,511,872,500`, any injective grid of size `2^30`, `k=2^28`, every width: `epsMCA(531,621,873/2^30) ≤ 2^-128` (first step `531,217,287`). On every smooth `P2` domain: `mcaAnswer = some e`, `531,621,874 ≤ e ≤ 553,648,129` (was `530,085,877`, +1,535,997). | **L**: `ReceivedLineCofactorQuarterSafety.quarter_safety`, `ReceivedLineCofactorQuarterAnswer.{quarter_safe,quarter_answer}`, `IntegerQuadraticQuarter*`, `ReceivedLine*` (14 modules); JSON certificates replayed by probes. | Statements read; field guards discharged for `P2` by `decide`. Probes pass (`PASS: exact numerical replay; the universal MCA result is proved separately in Lean`). | **CONFIRMED** (Lean). The title's "certify" is accurate here (Lean). The written P2 floor `536,020,001` stays separate. |
| I4 | `a9e8502666`, `534cf9611d`, `c816410154`, `0f14205e70` Written MCA floors | 1/4 ≥ `588,136,823` (+3,400; `A=485,605,002`); 1/8 ≥ `751,799,825` (+32,000); 1/16 ≥ `860,141,825` (+30,000), then `860,151,825` (+10,000); every injective grid, `p ≥ P_BLS`, every width. | W + arithmetic P; L `QuarterEighthContact`, `JointContactBudget`, `LinearCombinedSections` (inequalities only). | `probe_quarter_eighth_contact` and `--only audit` pass: `PASS 485605002 588136822 588136823`. `probe_retained_cascade.py -O --profile joint` passes: `safe errors 751799824 first failure at least 751799825` (11,120 signed or coefficient cases). `probe_sixteenth_scaled_windows`: `safe errors 860141824`; `probe_sixteenth_combined_endgame`: `safe errors 860151824`; `probe_linear_combined_sections` passes. | **UNVERIFIED-WRITTEN**; titles "raise … by 3400", "for 751799824 safe errors", "Add 30000 safe", "for 860151824 safe errors" **OVERSTATED** (no "written"); review and PROGRESS label them written. |
| I5 | `98afa56c2f` Price marked contacts to gain 1470 half-rate list errors | Written: list 1/2 first failure ≥ `351,445,312` (+1,470), every injective grid, `p ≥ P_BLS`, every width. | W + exact P; L `MarkedContactHalf`. | `marked_contact_half --jobs 4` (537 s): `PASS complete marked LIST certificate {'agreements': 722296513, 'first_failure_at_least': 351445312, 'gain': 1470, 'inventory': 268, …}`. | **UNVERIFIED-WRITTEN**; title **OVERSTATED**. |
| I6 | `4a58e35d27` Lower both eighth-rate list ceilings | Named primes, rate 1/8, every smooth coset, every width: list first failure ≤ `918,552,540` (`P1`, was `918,552,551`) and ≤ `918,552,565` (`P2`, was `918,552,569`). | W + exact external census P; L `QuarterFibreReserve`, `PoleOverlapRefinement`, `PoleProductCorrection` ("Lean checks the lift under its finite family hypotheses and the allocation and overlap arithmetic"). | `quarter_fibre_reserve.py` passes (895 s, pole histogram hash printed); `pole_product_correction`, `antipodal_chart_rigidity` pass; `pole_overlap_refinement.py` was stopped by my 30-minute cap (exit 124, still enumerating level 6): not reproduced. | **UNVERIFIED-WRITTEN** (census-backed construction; the support counts are not kernel-checked). |
| I7 | `78edc134e7`, `45a82985e5`, `a383b0f397`, `87ac2e18fc` Budget 704 in Lean; 25 and 14 more smooth 32-site budgets; near-extremal plane types | Lean: smooth 32-site coset, `704 ≤ B ≤ 1127`: MCA good iff `δ < 28/32` (budget 704 excludes characteristic 3 by `three_ne_zero_of_budget_704`). Written: four-hit plane cap 1,374, budgets 1,374–4,959 first MCA failure 29, list 31. | L `AffineNonternaryMcaBound.{five_plane_count,mca_five_count,scalar_iff}` and four small-grid modules; W + P for the rest. | Statements read. Probes pass: `probe_affine_line_pencils` (`Integer cap under the eight-point exclusion: 1374.`), `probe_hesse_budget_sieve` (`PASS … budgets 1128..1412`), `probe_affine_small_grids`, `probe_affine_four_hit_rigidity`, `probe_four_hit_hesse_exclusion`, `probe_tight_planes`. | Budget 704–1,127 interval: **CONFIRMED** (Lean). Budgets 1,374–1,418: **UNVERIFIED-WRITTEN**; titles "Settle" **OVERSTATED**. Toy length. |
| I8 | `689f4637e0`, `02a730ad4b`, `11e85dc431`, `3e7ceb15f2`, `d2c89d227f`, `785ffd0448` Half-rate quotient sites (159 active sites, all 159-site profiles excluded); top-height quadratic removed; shortening and shift growth | Necessary conditions on a hypothetical over-budget half-rate list at the BLS predecessor. | W; L `ShiftGrowthBudget`, `DualShiftGrowth`, `BoundaryFibreQuotient`, `ShiftShortening`, `ShiftedPowerLift*`, `WeightedRegularStep`; P. | `probe_shift_growth_budget`, `probe_dual_shift_growth`, `probe_boundary_fibre_quotient` pass. | **UNVERIFIED-WRITTEN** for the exclusions; Lean lemmas build and are axiom clean. Titles "force", "exclude" **OVERSTATED**. No threshold change. |
| I9 | `374408d77d`, `f9b626c043`, `577068898a`, `7a36ca1455`, `57e804487a`, `05c451b794`, `392b971b5f` Taylor pivots in a strip; third-order Taylor rank; affine-weight Taylor cuts; cubic quartet code; off-grid pole presentations; kernel-checked slice totals; pencil census | Lemmas, a census and a proof refactor (`05c451b794` reuses proved slice totals in `WideSixteenthRank0..3`; statements unchanged). | L (`TaylorStrip*`, `ThirdTaylorParent*`, `WeightedPinned*`, `FiniteFibreIncidence`, `PrizePuncture`, `PrizeStability`); P. | Lean builds, axioms clean; `probe_pp26_puncture --all-second-roots`, `probe_pp26_stability` pass; `probe_third_taylor_parent` and `probe_taylor_strip_filtration` need `python-flint` (not installed, not rerun). | Lean lemmas **CONFIRMED**; no threshold. |

Bracket moves in batch 9: Lean MCA floors at all four rates (I1) and the second-prime quarter-rate
Lean floor (I3), CONFIRMED; written MCA floors at 1/4, 1/8, 1/16 (I4) and the written half-rate list
floor (I5), UNVERIFIED-WRITTEN; named-prime eighth-rate list ceilings (I6), UNVERIFIED-WRITTEN.

## 9. The `DISPROOF_LOG` entry of `5fd91256d7` and the half-rate exclusions

Question: does any exclusion in `dc2a2ea4dc … 5fd91256d7` use the bound that the entry
"Four residual roots need not give five conditions per step" restricts? **No.**

- What the entry refutes. `pp26-anchorcurve.md` asks whether one extra locator degree would
  permit the *stronger* bound `dim W_a(U_2,V_j) ≤ (j−5a)_+` and answers no: its example has
  `dim W_a(U_2,V_j) = (j−4a−1)_+`, so 4 at `(a,j)=(2,13)`, above `(13−10)_+ = 3`. The value 4 is
  consistent with both bounds that are actually asserted: `(j−4a)_+ = 5` (`pp26-bundles.md`
  eq. (2)) and the older `(j−a−3)_+ = 8` (`pp26-sandwich.md` eq. (12)). The refuted `(j−5a)_+`
  is asserted nowhere: the string occurs in `pp26-anchorcurve.md` only, as the question.
- Where the asserted bounds are used. `(j−4a)_+` first appears in `5fd91256d7` itself, the last
  of the six commits, and is used only inside `pp26-bundles.md` for its population bound under
  `r+s ≤ 132`; no other note cites `pp26-bundles.md` (only `pp26-anchorcurve.md` and the log).
  The split exclusions predate it and use other inputs: `(61,72)` in `9151926f31`
  (`pp26-curvature.md`: bounded pencil chains with the sandwich bound `(j−a−3)_+` and the
  shared-label argument), `(72,61)` in `d657c87162` (`pp26-nextsplit.md`, `pp26-pencilaudit.md`:
  component rank budgets and local dependence ranks). `dc2a2ea4dc`, `502e1d562c`, `b1be6e445f`
  do not use pencil-power bounds at all (common quotient, apolar locators, spare graph).
- The later notes that speak of residual roots (`pp26-secantgain.md`, `pp26-fieldrigidity.md`)
  use the generic-root *lower* bound of `secant-rank.md`, not an upper bound of the refuted form.
- Limits of this check: it is a trace of which statements are invoked where, by reading the
  notes and searching all of `docs/research/proximity-gap/` for the three bounds. I did not
  re-derive the exclusions, which stay UNVERIFIED-WRITTEN. My earlier row B6 misnamed the refuted
  bound as `(j−4a)_+`; that was my error and is corrected.
- Re-checked at `785ffd0448` (second auditor). The entry's own words: the bound `(j−4a)_+` of
  `pp26-bundles.md` is the one proved ("in its high-degree case"); the example has dimension four
  at `(a,j)=(2,13)`, "above the proposed bound of three", and `(13−5·2)_+ = 3`, so the restricted
  bound is the proposed `(j−5a)_+`, as stated above. Searching all of
  `docs/research/proximity-gap/` and `ArkLib/Research/ProximityGap/` at `785ffd0448` for `j-5a`,
  `j − 5a` and `5a)_+` finds only the question sentence in `pp26-anchorcurve.md`; `pp26-bundles.md`
  is still cited only by `pp26-anchorcurve.md` and `DISPROOF_LOG.md`. The later half-rate
  exclusions (dimension 134, surplus two and three, 152 complete fibres, 159 active sites; rows H9,
  I8) cite neither note. Lemma by lemma: `(61,72)` uses the sandwich bound `(j−a−3)_+`
  (`pp26-sandwich.md` eq. (12)) through `pp26-curvature.md`; `(72,61)` uses component rank budgets
  and local dependence ranks (`pp26-nextsplit.md`, `pp26-pencilaudit.md`); `(j−4a)_+`
  (`pp26-bundles.md` eq. (2)) is used only inside `pp26-bundles.md` for its own population bound;
  `(j−5a)_+` is used nowhere. **Answer: no; no WRONG verdict arises.**

## 10. Requested follow-ups

- **Pre-fix `SepticHalfWitness` (status of the P2 half-rate ceiling 369,098,752).** Still
  **unclassified**. Four runs of the file at the parent of `9589c2afd8`: killed by the system
  (exit 137); stopped by the first auditor's watchdog at 12.3 GB (box below 3 GB available) and at
  18.2 GB after 122 s; my run (started with 27 GB available, watchdog at 24 GB resident or 4 GB
  available) was stopped at **24.5 GB resident after 259 s**, memory rising at about 75 MB/s on average
  throughout (6.8 GB at 31 s, 15.1 GB at 122 s, 22.6 GB at 243 s) with no diagnostic printed. The
  32 GB shared box cannot take it further. The repair (`9589c2afd8`) factors the received word
  through a generic `word` and proves the difference identity once (`pair_difference`), which
  suggests the pre-fix elaboration unfolded the concrete grid; that is an inference, not a result.
  Known: the post-fix file and its importer `SepticHalfFailure` build and are axiom clean (also in
  the full build below); whether the pre-fix file would eventually have compiled is not known.
- **Pre-fix `FlatSurfacePopulation`.** Classified by the first auditor: fails (`failed to
  synthesize`, deterministic timeouts at `elaborator` and `whnf`; completed run, peak 6.6 GB). Not
  rerun.
- **Full `ArkLib.Research.ProximityGap.All` build at `785ffd0448`.** Run, with `./scripts/lake-locked.sh build ArkLib.Research.ProximityGap.All` in the clean audit worktree, 09:40–10:52 UTC on 17 December (71 min, another lane's targeted build sharing the box): **`Build completed successfully (32555 jobs)`**, exit 0, no failing module, no `declaration uses 'sorry'` line (5,344 imports in `All.lean`; 5,075 `Frontier` sources at that head). `Lean.collectAxioms` over **every constant of all 216 modules added or modified between the original cut-off `e104039bb8` and `785ffd0448`** (214 in the prize cone plus `Extensions/…/ZeroKnowledge/FixedWorld` and `ProofSystem/Spartan/TightComposedComplete`): 216/216 report subsets of `{propext, Classical.choice, Quot.sound}` (8,770 constants, 8,071 theorems); **no `sorryAx`**, no `Lean.ofReduceBool`, no new `axiom`. Token scan of the same files: three hits, all comments. `FixedWorld` and `TightComposedComplete` lie outside `All.lean` and were built separately (`Build completed successfully (7441 jobs)`). Caveat: earlier batch builds on this box lost modules to the out-of-memory killer (section 8B); a 137 exit is an environment failure, not a Lean error, and the full build had none.


## 11. Not audited

Nothing on `origin/main` up to `785ffd0448` is unlisted; batch 9 and the batch 5 rows were read at
reduced depth (headline Lean statements, note heads). Seven later commits were not audited
(`e9f633089f`, `3d3cf31ef3`, `a17c4d63fb`, `1e5dcf50f8`, `114baccddc`, `6b71501a31`, `bea133d49d`
at the time of writing); by their titles they touch the second-prime quarter-rate cell (Lean
`531,840,292`, written +10,000), the sixteen-site cap (68), budget 1,373 at length 32 and a census.
The exploratory census programs (C sources, `transfer_overdetermined/`, `p1_mca_half/`,
`fewhead_circle_walk/`) were not rerun in any batch.
