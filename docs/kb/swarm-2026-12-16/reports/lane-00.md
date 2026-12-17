STATUS: EXHAUSTED

# Lane 00 — repair of the three ported 2026-09-06 Fable modules

Scope: commit `71371b84bb` moved three September 2026 Frontier modules onto the restructured
`main` by path rewrite only, and none of them compiled there. This lane repairs them without
changing any statement, and records a `./scripts/validate.sh` run. No new mathematics is
claimed: every theorem below is the September result, re-checked against the current tree.

Branch `claude/pp1216-l00-fb-port-fix`, based on `a0a583f340`.

## What was wrong and what changed

| Module (`ArkLib/Research/ProximityGap/Frontier/`) | Failure | Cause | Repair | Commit |
|---|---|---|---|---|
| `_FBGaloisTransversalitySharpCeiling.lean` | `Unknown constant Real.finset_prod_rpow` (line 240) | Mathlib renamed the lemma to `Real.finsetProd_rpow` | One identifier in one proof term | `49ac8d7f30` |
| `_FBDepthFourSectorDischarge.lean` | "maximum recursion depth has been reached" in `production_shallow_and_four_le_tenth_wick` | On Lean v4.36, giving the closed-term definitions `productionShallowCaps`, `productionDepthFourCap`, `productionWick` to `norm_num` as simp lemmas (or to `rw`) overflows the recursion limit; raising `maxRecDepth` to 1000000 does not help | `unfold` the three definitions first, then the same `norm_num` call on the numeral expression | `5fd5a23588`, comment wording `c2279c4957` |
| `_FBGrandLDBox.lean` | `unknown namespace ListDecodable` and about thirty follow-on errors | The module imports `ArkLib.Data.CodingTheory.ListDecodability`. In September that file defined `namespace ListDecodable` (`relHammingBall`, `closeCodewordsRel`, the `Set.ncard`-based `Lambda`). The restructure moved that API unchanged to `ArkLib.Extensions.Data.CodingTheory.ListDecodability`; the canonical path now defines the `Set.encard`-based `Code.Lambda`. The `open Finset ListDecodable` line then failed as a whole, which is why `univ.filter` and the `κ` argument also stopped resolving | Import the `Extensions` module instead. Nothing else in sections 1–5 changes | `aab8d9f760` |

The diff of the three files against `a0a583f340` is: one renamed identifier; one `unfold` line
with a three-line comment and the simp set shortened by the three unfolded names; one changed
import, one added import, a docstring paragraph, and a new section 6 with its `#print axioms`
lines.

## Statements

No statement of the September modules was weakened, restated, or removed. The declarations in
all three files have the same names, binders and conclusions as before.

`_FBGrandLDBox.lean` is still stated for `ListDecodable.Lambda`. That is the same definition
the September file used (`⨆ f, ((closeCodewordsRel C f δ).ncard : ℕ∞)`, compared against
`e6cdb31ada:ArkLib/Data/CodingTheory/ListDecodability.lean`), and it is the list size that
`ArkLib/Research/ProximityGap/GrandChallenges.lean` states the list-decoding challenge with.
It was therefore not necessary to restate anything over the canonical API.

Added, not replacing anything: section 6 of `_FBGrandLDBox.lean` gives `Code.Lambda` forms,
obtained from `ProximityPrize.Compatibility.legacyLambda_eq_canonical` (the two list sizes
agree over a finite alphabet, and the interleaved alphabet `κ → F` is finite here):

- `codeLambda_interleave_eq : Code.Lambda (interleave C κ) δ = Lambda (interleave C κ) δ`
  (`[Finite F] [Finite κ]`);
- `codeLambda_interleave_le` — the `m`-independent Johnson bound;
- `codeLambda_rs_interleave_le` — its Reed–Solomon instance;
- `codeLambda_prize_rate_half_budget` — `2^128 · Code.Lambda(RS[F, dom, 2^29]^{≡κ}, 314491699/2^30) ≤ |F|`
  for `|F| ≥ 2^158`.

The other rate theorems transfer by the same `rw [codeLambda_interleave_eq]`. These are
Johnson-radius floors, as in September; nothing beyond the Johnson radius is claimed and
target (B) stays open.

## Verification

- `scripts/pg-iterate.sh` passes on each of the three files (compile, forbidden-token gate,
  axiom check).
- `./scripts/lake-locked.sh build` of the three modules together: exit 0,
  "Build completed successfully (18819 jobs)", no `sorry` warning in the three modules.
- `#print axioms`, taken from that build log: all 36 audited declarations report exactly
  `[propext, Classical.choice, Quot.sound]`, except
  `FBDepthFourSectorDischarge.production_shallow_and_four_le_tenth_wick`, which reports
  `[propext]` only. The 36 are the 9 in the Galois module, the 12 in the depth-four module, and
  the 11 original plus 4 new in the list-decoding module.

Deprecation and unused-tactic warnings in the three files (`if_neg`, `if_true`,
`Set.mem_setOf_eq`, `ENat.coe_le_coe`, `Finset.prod_le_prod'`, one no-op `beta_reduce`) were
left as they are: they do not fail the build and are outside the repair.

## `./scripts/validate.sh`

Run on 2026-12-17 against the integration branch `origin/claude/fable-swarm-2026-12-16` at
`62080b6023`, compared with `60e3c97e1d`, the `main` commit that branch last merged (merge
`57ecabf08f`), and for the Python tests also with `origin/main` at `1679948422`.

Against `60e3c97e1d` the swarm branch only adds files (31 Lean leaves under
`ArkLib/Research/ProximityGap/Frontier/`, probes, docs) and modifies four:
`ArkLib/Research/ProximityGap/All.lean`, `docs/kb/_generated/lean-citations.json`,
`docs/research/proximity-gap/AGENTS.md` and `DISPROOF_LOG.md`. It changes no Lean module that
existed before, no Python script or test, no `ArkLib/Tests` file, and no lakefile, manifest or
toolchain pin. A failure in a pre-existing module therefore has the same source on both sides.

`validate.sh` stops at the first failing step, so every default step was run in order with a
wrapper that records each exit status and continues (same commands as `validate.sh`). Steps 2
onwards ran in a worktree whose `.lake` already held the lane-branch build.

| # | Step | Integration branch | Verdict |
|---|---|---|---|
| 1 | Python regressions | 6253 tests, 15 failures, 35 skipped | pre-existing (table below) |
| 2 | check-layout | pass | |
| 3 | check-imports | pass | |
| 4 | forbidden_tokens | pass | |
| 5 | sorry_census --fail-on-holes | pass | |
| 6 | lake build (default targets) | fail: 12 modules | pre-existing (table below); all 31 swarm modules built |
| 7 | VCVio submodules | pass | |
| 8 | check-kernel-bypass | pass | |
| 9 | lake test (ArkLibTest) | fail: `FixedWorld.lean:89` | pre-existing (same module as step 6) |
| 10 | ArkLibTest warning budget | fail: 32 warnings, all in `ArkLib/Tests/` | pre-existing: `ArkLib/Tests` identical on both sides and on current `main` |
| 11 | ArkLib warning budget | pass | |
| 12 | test-retiredsweep | pass | |
| 13 | retiredsweep --require-empty | pass | |
| 14 | lint-style | fail: 23 errors, all in `ArkLib/Tests/` (lines over 100 characters, two missing copyright headers) | pre-existing: same files, unchanged on current `main` |
| 15 | test-lint-plugin | pass | |
| 16–21 | toyproblem, hachi, sumcheck, fri-extractor, binius64, plonk runtimes | pass | |
| 22 | test-universe-rule | pass | |
| 23 | universe-rule | pass | |
| 24 | interpreter acceptance clients | pass | |
| 25 | axiom audit | fail | pre-existing: the audit's module build fails on `UniformThreeHeadExclusions`, `P1HalfFourFiberStratum`, `FlatSurfacePopulation`, `CarbonMCAGenCurveIntervals` (step 6), and `scripts/flagship_axioms.txt:242` names `ArkLib.Commitments.Functional.KZG.Binding`, a file that exists neither at `60e3c97e1d` nor on current `main` |
| 26 | test-build-timing-report | pass | |
| 27 | check-docs-integrity | pass | |
| 28 | kb check_generated | pass | (it failed on the lane branch alone; the integration branch regenerated `lean-citations.json`) |
| 29 | kb lint | pass | |

The cheap gates (2–5, 27–29) were also run on `60e3c97e1d`: all pass there too.

### Python failures (step 1)

The full suite was run on both `60e3c97e1d` and the integration head: both report exactly the
same 15 failures (identical lists), and the same 15 as the earlier lane-branch run. The four
test modules pass on current `origin/main` (14 tests, OK); they were repaired there by
`79b76964ce` ("Exercise actual proof gates, disappearing sources, portable cubic roots and
braced authors").

| Test | Count | Status |
|---|---|---|
| `test_ci_sorry_census_spaced_paths.test_unscannable_entry_fails_closed` | 1 | pre-existing, fixed on `main` by `79b76964ce` |
| `test_claude_pr_triage_gate.test_both_merge_paths_use_the_same_gate` | 1 | pre-existing, fixed on `main` by `79b76964ce` |
| `test_claude_pr_triage_gate.test_documented_protected_paths_are_blocked` (11 subtests: `.github/workflows/ci.yml`, `DISPROOF_LOG.md`, `CLAUDE.md`, `AGENTS.md`, the two proximity-gap guides, `lean-toolchain`, `lakefile.toml`, `lakefile.lean`, `.gitmodules`, `scripts/arklib-upstream.json`) | 11 | pre-existing, fixed on `main` by `79b76964ce` |
| `test_cubic_benefit_char0_explore_166_arguments.test_valid_run_still_works` (floating-point digits of a root) | 1 | pre-existing; **still fails on current `main`** (integrator correction: the worker's own single-module run on main exited with one error, contradicting the earlier entry here) |
| `test_kb_authors_others.test_real_names_mentioning_others_stay` (`split_authors("{others}")`) | 1 | pre-existing, fixed on `main` by `79b76964ce` |

### Lean build failures (step 6)

Every failing module has identical source at `60e3c97e1d` and at the integration head, so all
are pre-existing. Each has since been changed on `main`; those commits were not built here.

| Module (`ArkLib/...`) | Error | Changed on `main` by |
|---|---|---|
| `Research/ProximityGap/Frontier/McaForcedLift.lean` | invalid induction alternative `h` | `54e048a36c` |
| `Research/ProximityGap/Frontier/BinarySupportRank.lean` | invalid induction alternative `h` | `9c9c83a1f4` |
| `Research/ProximityGap/Frontier/LocatorJetHermite.lean` | type mismatch after simplification | `b48e8ee9b5` |
| `ProofSystem/Spartan/TightSecondCompleteness.lean` | depends on a `noncomputable` definition | `ea9c4a4f83` |
| `Research/ProximityGap/Frontier/QuadraticRegular.lean` | `split_ifs` finds no condition | `6a414838b0` |
| `Research/ProximityGap/Frontier/SharedCircuitWindows.lean` | application type mismatch, `intro` failure | `9589c2afd8` |
| `Research/ProximityGap/Frontier/UniformThreeHeadExclusions.lean` | maximum recursion depth | `551a0b9b24` |
| `Extensions/Interactive/FiatShamir/DuplexSponge/ZeroKnowledge/FixedWorld.lean` | `rewrite` pattern not found | `e17c86b790` |
| `Research/ProximityGap/Frontier/FlatSurfacePopulation.lean` | heartbeat timeout | `e104039bb8` |
| `Research/ProximityGap/Frontier/P1HalfFourFiberStratum.lean` | heartbeat timeout | `dbdd6af648` |
| `Research/ProximityGap/Frontier/CarbonMCAGenCurveIntervals.lean` | kernel deterministic timeout | `2f04f4f98f` |
| `Research/ProximityGap/Frontier/SepticHalfWitness.lean` | Lean exit 137 (killed); a lone retry reached 20 GB resident before I stopped it to protect the shared box | `9589c2afd8` |

### Result

No failure is introduced by the swarm branch, so there was nothing to fix and no
`claude/pp1216-l00-validate-fixes` branch was created. `validate.sh` on the integration head
would exit 1 at step 1; with every step run, the failing steps are 1, 6, 9, 10, 14 and 25, all
pre-existing. The Python failures and the twelve module failures are already repaired on
current `main`, so merging `main` into the integration branch again should clear steps 1, 6, 9
and most of 25; steps 10 and 14 (`ArkLib/Tests` style and warnings) and the stale
`KZG.Binding` entry in `scripts/flagship_axioms.txt` would remain, as they do on `main`.
