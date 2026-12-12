# ArkLib public fork review, 12 December 2026

The [network](https://github.com/Verified-zkEVM/ArkLib/network) reported 143 forks. Paginating
the parent [forks](https://github.com/Verified-zkEVM/ArkLib/forks) returned 120. Recursing
into lalalune (20), logical-intelligence (1) and NethermindEth (2) accounted for the rest.
Git advertised 6,867 branch heads and 647 tags across the 143 repositories. All responded.
The review includes forks created, pushed or updated from 12 September UTC, even when only a
non-default branch changed. These 46 repositories advertised 3,251 heads and 280 tags.
Peeling annotated tags and deduplicating equal tips left 466 distinct commits dated within
the window, including copies of other people's branches.

The [ledger](../../scripts/integration/forks-2026-12-12.json) pins downstream and upstream, records every fork and maps
each recent tip to every location in the selected forks. Its path counts compare new and
modified Lean files against each tip's upstream merge base. Blob equality is checked anywhere in
the two main trees and the new or modified files of the 25 open ArkLib PRs. Unmatched names
count candidate declaration suffixes after removing comments. Admission counts screen for
new lines mentioning sorry, sorryAx, axiom, admit or native_decide. These text scans can miss
changes of statement or namespace and can include test fixtures. Only a Lean check and axiom
audit establish correctness. An old commit pushed recently still has its original commit date.

## Findings

- **Already accounted for.** 27 tips were upstream ancestors, 101 matched merged PR heads,
  23 matched open PR heads, and eight were ancestors of open PRs. Of the remaining 307, one
  was an empty orphan, 32 lacked added or modified Lean files, two matched on every changed
  Lean blob and 32 had no additional declaration names. The generated KB branch should be
  regenerated from a selected tree. The seven rows marked covered include Victor Sint
  Nicolaas's roots-of-unity sums already in the downstream extensions, the current FRI nodal
  interpolation and domain bounds, weighted support and pairwise Johnson, and the tensor MCA
  theorem that now works without a seed-cardinality restriction.
- **Quantitative bounds and examples.** [Quang Dao's DKT26 branch](https://github.com/quangvdao/ArkLib/tree/6aa8b6fe8059cecc0e53607ca811a933a0f8e0b7)
  simplifies the maximum defining the uniform capacity length at gaps in (0, 6/25).
  It supplies a theorem index and 29 modules for the ProveKit, ZisK and LambdaVM certificates.
  The underlying exact-list and MCA theorems already have canonical owners. This branch does
  not establish a new numerical threshold on the prize domain.
- **Hachi.** [Batzorig Zorigoo's branch](https://github.com/fractalyze/ArkLib/tree/576084e3133a8f9e83524b80475cd519cb46d155)
  includes the earlier two evaluation identities and nine companion lemmas. The product
  formula evaluates the equality kernel in one factor per coordinate. The dense evaluator
  bridge can use the current canonical multilinear extension theorem.
- **Finite search.** Five copies of [Alexander Hicks’s #1511](https://github.com/Verified-zkEVM/ArkLib/pull/1511)
  at `a97aa3bf58` preserve two useful additions. `Probability.maxEventProbability_le_one`
  bounds the exact rational error even on empty challenge spaces.
  `CompPoly.CPolynomial.degreeLTToPolyEquiv` identifies bounded representations with Mathlib
  polynomials through an equivalence. The current libraries already supply the underlying
  enumeration, probability and quantifier APIs.

## How to read the ledger

The `group` column identifies related snapshots. The separate `disposition` column records
what happened to each tip. `ported` means the identified new declarations were adapted,
and `partial-port` means selected work was adapted with other parts left upstream.
`duplicate` records Git ancestry, a merged PR head or identical changed Lean blobs.
`covered` means another named implementation supplies the result. `separate-pr` routes
the review to the PR inventory. `no-new-lean` covers empty histories and changes with no
added or modified Lean source. `screened` means only declaration names matched.
`open` means the snapshot still has unported work or unresolved differences.
Counts refer to tips. Several tips can represent one family of changes.

## Decoder and numerical bounds

[Quang Dao’s integration](https://github.com/quangvdao/ArkLib/tree/2c75cdd6fe)
changed 1,723 paths and collects four September workstreams. Its
[handoff](https://github.com/quangvdao/ArkLib/blob/2c75cdd6fe/docs/design/decoder-plan/README.md)
distinguishes a zeroth-order decoder on supplied effective fields from positive-order
chart-local recovery. The latter requires coverage of the source components. The
full algorithm still needs common-center normalization, dense solving and composition.

The extension library retains 13 independent modules. Each of the 60 snapshots contains
between seven and thirteen of the exact source blobs for those modules. The ledger gives
the per-tip count and lists the original paths in `decoder_source_paths`. Replacing
`ArkLib/` by `ArkLib/Extensions/` gives each destination.

| Component | Reusable result | Scope |
| --- | --- | --- |
| Fast Taylor recurrence and witness counting | Unique finite output of the triangular gates, degree below the output length and a root count allowing different exceptional witnesses for each root | Requires unit leading coefficients and explicit coverage and fiber bounds |
| Square systems and balanced classes | Injective coordinate selection, evaluation and tail coordinates, and a balanced subset of bounded classes | Does not construct the missing global chart family |
| Agreement recovery | `ComponentScan.point_sound` and `point_complete` for the executable position traversal | Assumes the component splitter has the specified semantics |
| Field and polynomial helpers | Distinct candidate prefixes, checked exact division, grid injectivity, finite root avoidance, nilpotent inverse correction, hyperplane divisibility and Vandermonde recovery | Division is conditional on returning a quotient. Grid injectivity requires the normalized degree budget to be below one |

For 58 other snapshots, every newly detected declaration suffix occurs in the integration
snapshot. The [15 September quantitative tip](https://github.com/quangvdao/ArkLib/tree/a5aa2677fe)
adds 35 suffixes beyond that union comparison. Its optimization of the ordinary split is now
in the canonical `FirstOrder/Squarefree/SharpCurve.lean`, including
`retainedSquarefreeCurveSharpOptimizedCharge_le_chargeAt`. The old rate constants,
identity-pair estimates and selected benchmark witnesses use different presentations.
No stronger general prime-field bound was established by comparing those names.

## Folding and protocol security

The 29 folding-related tips include the following distinct lines of work.

- [The Lean 4.36 port](https://github.com/mitschabaude-bot/ArkLib/tree/aed8ce270d)
  supplies `ArkLib.Extensions.ProofSystem.Fri.LossyQuerySoundness`. It bounds a single
  folding failure by the lossy MCA error and proves `Fri.FoldTrace.query_soundness_lossy`.
  For a safe fixed trace with `m` folds and loss `λ` per fold the acceptance bound is
  `(1 - min (θ - (m - 1)λ) (δ - mλ))^t`. Here `θ` is the agreement radius, `δ` lower
  bounds the initial distance and `t` counts queries. Zero loss recovers ordinary safety.
  The three older lossy histories and two legacy verifier tips also modify transcript
  events and the verifier. Moving those proofs requires reconciling the current bad-event
  types and the cost model. The separate Johnson curve tip is covered by canonical
  `MutualCorrelatedAgreement/Johnson/Curves.lean`.
- [The WHIR reorganization](https://github.com/NethermindEth/ArkLibFri/tree/407fbc30f2)
  contributes `ArkLib.Extensions.ProofSystem.Whir.FoldAlgebra`. The square-root witness
  uses the current domain API even for a singleton domain. Disjoint multilinear
  substitutions preserve individual degree one. The other WHIR specification tip
  (`5f1b519e8f`) has an admission candidate in its previous-sumcheck transition.
- Five WHIR histories culminate in [reduced-rate Johnson accounting](https://github.com/mitschabaude-bot/ArkLib/tree/93fd4833b8).
  The radius uses `(2^vars - 1) / 2^(vars + rate)` inside the square root.
  The extension `ReedSolomon.Interleaved.interleavedCodeSet_isListDecodable_reducedRate`
  applies that argument to arbitrary injective evaluation domains and finite interleaving
  widths. For dimension `1 < m ≤ n` and fixed positive slack `η`, the radius increases
  strictly to `1 - √((m - 1)/n) - η` and the list cap becomes `1 / (2η√((m - 1)/n))`.
  The verifier analysis still requires an encoding and total error comparison.
  Scalar descent and the
  unique-decoding lossy curve estimates already have downstream extension owners.
- Twelve histories combine Plonky3 schedules, grinding, hash-chain Fiat–Shamir and BCS.
  Two explore guarded verifier composition and one concerns Hachi trace conformance.
  These use earlier interaction APIs and require a comparison on the same transcript,
  oracle state and adversary. The current guarded soundness and acceptance modules are
  the starting point for that comparison.

## Ten further tips and the remaining families

- `1a7229e402` supplies the coefficient injection and explicit finite enumeration in
  `ArkLib.Extensions.ToCompPoly.Univariate.DegreeLE`. CompPoly already supplies
  coefficient vanishing above the natural degree. The finite probability and
  bounded-polynomial ports from `a97aa3bf58` are described above.
- `1422398ecd` and `71ca290016` derive a path-depth cap by monotonicity of repeated
  addition. The `DepthBudget` extension retains separate root, step and leaf
  budgets and transfers the length cap to every execution through
  `programAlong_costAtMost_of_length_le`. The step bound must be nonnegative.
- `d3cae1c72d` contributes the optional proof reuse checker described in the
  [quickstart](quickstart.md). Its proof traversal is separate from the authoritative
  axiom sweep and the admitted upstream negative fixtures were excluded.
- `11bd25ec58` and `7f754bf4ab` relate legacy Fiat–Shamir acceptance to stopped
  executions under a fixed-table cache contract. `93a8ac8a5d` prototypes a witness
  context API. Each needs a translation to the current interaction layer.
  `d84ee4764b` and `f1b48b5115` put a specification language and a Verso site under
  documentation prototypes. They would introduce a second specification toolchain.
- The generated tip `e0e4f44441` also contains a sharper Binary Basefold coefficient
  `ϑ / (2^ϑ - 1)`. The current `sumcheckFoldKnowledgeError_le` already retains it,
  as does `FRIBinius/Unrolled/Spec.lean` in `concreteError`.
- Among the 39 duplex-sponge tips, [the native verifier](https://github.com/mmaker/arklib-public/tree/9390c44e0f)
  includes #1692 as an ancestor. It retains the same soundness error term and adds
  concrete BackTrack recovery using a message parser, with the round-trip law
  as an extra hypothesis. `Codec.MessageParser.checked_eq_some_iff` verifies
  each recovered encoding. `dsfsSoundnessCore_eq_prefix` separates adaptive
  transcript generation from the verifier’s decision. The full error theorem
  still needs the collision-free history, word-cache coupling and decoder-bias
  proofs. The [fixed-verifier version](https://github.com/mmaker/arklib-public/tree/f9338b846b)
  instead uses length-indexed protocols and a query-bounded state-restoration
  assumption for a supplied implementation. Its bound is about a different game.
- The 67 interaction histories span earlier restoration and transcript APIs. The ledger
  distinguishes the ports from branches that still need translation or a stronger proof.

## Binius64

The 23 Binius histories include [Chung Thai Nguyen’s computable Binius64
implementation](https://github.com/chung-thai-nguyen/ArkLib/tree/b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8).
The downstream port adds 125 extension modules and 15 acceptance clients. The separate
product-sumcheck polynomial file from the fork duplicates declarations in the pinned
`ProductSumcheck.Basic`. The clients import the canonical definitions. The port uses
`ProtocolSpec` and `OracleProtocolSpec` and keeps both dependency pins unchanged.

All 140 files passed individual Lean 4.36 checks in dependency order. The ordinary and
classical knowledge soundness theorems for batched and ring-switch interactions reported
only `propext`, `Classical.choice` and `Quot.sound`. These bounds require the specified
parameter, schedule and batching hypotheses. The [replay](../../scripts/Binius64Runtime.lean)
matched the oracle values in [the synthetic fixture](../../scripts/binius64/smoke.jsonl)
under the Lean interpreter. See the [module map](repo-map.md#binius64-extensions).
