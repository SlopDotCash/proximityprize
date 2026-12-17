STATUS: IN PROGRESS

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

Pending; see the section below once the run finishes.
