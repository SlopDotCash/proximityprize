# ArkLib public fork review, 12 December 2026
At [9863da872](https://github.com/Verified-zkEVM/ArkLib/commit/9863da872b31eb41affe0d0c65287e9b34d12b42),
upstream merged the functional commitments, Merkle binding and tree finder
work (#1609, #1611 and #1628). This supersedes the corresponding extension
ports and the dependency limitations in the earlier reviews below.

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

A second check of all 143 forks at 16:22 UTC found the same heads and tags. Repeating the
comparison against [ArkLib at 3470fb8379](https://github.com/Verified-zkEVM/ArkLib/commit/3470fb8379b9e195829cf3c5fb5d632792a68811)
and the 25 open PRs changed three classifications. The fork copies of
[#1609](https://github.com/Verified-zkEVM/ArkLib/pull/1609),
[#1611](https://github.com/Verified-zkEVM/ArkLib/pull/1611) and
[#1612](https://github.com/Verified-zkEVM/ArkLib/pull/1612) are now ancestors of their
new heads. The ledger's `refreshed_prs` table pairs each old and new commit. The other
463 classifications and the per-tip Lean comparison counts are unchanged.

At 19:34 UTC a third read of all 143 public forks found just one changed branch
and no changed tags. The ledger records the replacement in `fork_head_updates`
as the PR number, former head and new head. [#1628](https://github.com/Verified-zkEVM/ArkLib/pull/1628)
now points to `09e4ec5ea7`. After its merge of upstream main the two new commits
clarify the search order and error bound and check the axioms of three results.
The downstream single-block client checks its theorem already. The multi-round
search still requires VCVio's newer `BlockChildren`, `BlockTreeFinder`, `BlockEager`
and `BlockSemantics` modules. It also changes `blockChildren` from a noncomputable
`Fintype.mPi` traversal to a computable `FinEnum.mPi` traversal.

There were now 26 open PRs. Five heads for #1688–92 moved to the exact commits
already reviewed in the `mmaker/arklib-public` fork. These retain their original
`dsfs` comparison groups and counts below, with the new PR numbers added. The
[PR ledger](../../scripts/integration/arklib-pr-review-2026-12-12.json) records the
updated revisions, including the new deletion-only #1798. The historical blob
and declaration comparisons against 25 PRs were not recomputed for this update.

At 20:36 UTC the fourth check found no changes to fork membership, push
times, heads or tags. Checking commit dates across **all 143 forks** after
peeling tags gave 1,546 distinct commits. All 466 dated on or after
12 September UTC matched the recorded hashes and ref locations. The ledger's
`fork_inventory_refresh` records the SHA-256 of all 7,845 advertised rows,
including peeled tags. Each row contains the repository, full ref and object
ID separated by tabs. Sort the rows as UTF-8 bytes, ending each with LF.
This check preserves the original comparison base and classifications.

At 21:17 UTC the fifth check found one new branch and no other ref changes.
The 143 forks now advertised **6,868 heads, 647 tags and 467 recent commits**.
The new `emberian/ArkLib:cwyz26-floored-johnson` branch matches
[ArkLib #1800](https://github.com/Verified-zkEVM/ArkLib/pull/1800) at `370f108738`.
[Downstream commit 029ff8800](https://github.com/SlopDotCash/proximityprize/commit/029ff8800aa7511c5bfadd28351dc1410ceec84c)
imports the stronger integer Johnson bound alongside the existing estimates.
The ledger records this addition in `fork_inventory_delta`. The original
comparison below still covers the first 466 commits.

The sixth pass finished at 19:23 Eastern on 12 December. All 143 forks
responded. The branch, tag and recent commit counts stayed unchanged.
Two references advanced. The nine changed files on
[emberian’s branch](https://github.com/emberian/ArkLib/commit/eb6d1cb20b309c258c044f4677ff00ea5d5ed6bf)
match the canonical #1800 merge. The downstream library now uses those versions.
The [knowledge base refresh](https://github.com/quangvdao/ArkLib/commit/b94f39a593d1f541b3f6bab4021bba641c6ef56f)
only adds generated indexes and paper stubs. The BKS18 files and Hab25
metadata match existing downstream entries after adjusting the bibliography path.
The [Hab25 page](../kb/papers/Hab25.md) already maps the paper to proofs.

The seventh pass finished at 18:23 Eastern on 13 December. The same
143 repositories advertised **6,869 heads, 647 tags and 468 recent tips**
at the original September 12 cutoff. The [new curve-decoding branch](https://github.com/nambeethoven/ArkLib/commit/9643c28abca387e82b4c57b1816c68c75b63893c)
is also [#1820](https://github.com/Verified-zkEVM/ArkLib/pull/1820).
The [canonical implementation](../../ArkLib/Data/CodingTheory/ProximityGap/CurveDecoding.lean)
includes the three line helpers and the MCA estimate under the curve-decoding
hypothesis. Its [test](../../ArkLib/Tests/Data/CodingTheory/ProximityGap/CurveDecoding.lean)
uses the downstream import path. The [generated index update](https://github.com/chung-thai-nguyen/ArkLib/commit/2d3ec19741a5cd2b0c4d60bc2ddb3dd103d4ab3a)
added four stubs already covered here. We retain the more detailed
[book entry](../kb/papers/ChiesaYogev2024.md) with references to its TeX source.

The eighth pass on 13 December at 19:09 Eastern covered all 143 forks
again. Two branch tips changed. The [pvcgen rebase](https://github.com/dtumad/ArkLib/commit/760dfae56c817f0eec1ea5498816969171e91e4e)
keeps the same 35 proof rewrites and updates the cost notes. The
[knowledge-base update](https://github.com/quangvdao/ArkLib/commit/1779bc0b1d2933bb62e933a0d33b2418906d2d29)
has the same patch as the previous revision. Retain the canonical proofs
and the local documentation. All head, tag and recent tip counts are unchanged.

The ninth pass on 13 December at 19:33 Eastern compared the same 143 forks.
All 6,869 branch references and 647 tag references were unchanged.

The tenth pass on 14 December covered **144 repositories, 7,082 branch
heads and 665 tags**. Using the original inclusive cutoff, 47 active
forks account for 3,466 heads and 298 tags. Across the network there are
1,574 distinct tips, with 494 in the review window. The
[additional fork](https://github.com/meerlinconrad-ops/ArkLib) copied 213
branches and 18 tags. Of the 27 tips newly represented, one replaces the
[former curve branch](https://github.com/nambeethoven/ArkLib/commit/1cea1f7a648b2a387fe8abe9d38afa338ed1e9d1).
Its curve sources and tests match canonical [#1820](https://github.com/Verified-zkEVM/ArkLib/pull/1820).

The [batched FRI branch](https://github.com/meerlinconrad-ops/ArkLib/commit/b91088489b8ccf70c66de6ee2171a9a8e319f855)
predates the protocol rewrite in [#1737](https://github.com/Verified-zkEVM/ArkLib/pull/1737)
and the move in [#1795](https://github.com/Verified-zkEVM/ArkLib/pull/1795).
The canonical version retains the three soundness and completeness endpoints,
all 37 named test helpers and the four evaluated examples. Keep the later
knowledge and joint-distance checks. The Sum-check branches through
`c0fbaf2075e` include frames that carry unrelated public data and an extra
oracle unchanged. The downstream [frame module](../../ArkLib/Extensions/ProofSystem/Sumcheck/Frame.lean)
and [client](../../ArkLib/Tests/ProofSystem/Sumcheck/Frame.lean) adapt these
operations to the current protocol API.

The [direct Spartan check](../../ArkLib/Extensions/ProofSystem/Spartan/ResidualEval.lean)
from the same branch evaluates the residual after the first Sum-check.
For matrix tables fixed by the index and a witness fixed before the first
challenge, it has soundness error at most `4ℓ_m / |R|`. It reads
`3 · 2^ℓ_n + 2^ℓ_w` entries. Its [test](../../ArkLib/Tests/ProofSystem/Spartan/ResidualEval.lean)
checks rejection of a forged transcript, the full 14-query trace and an
error bound of 8/17. The [canonical verifier](../../ArkLib/ProofSystem/Spartan/Security.lean)
uses a second Sum-check with three matrix queries and one witness query.
Its bound is `(4ℓ_m + 2ℓ_n + 1) / |R|`. Both are available so callers
can choose between fewer queries and a smaller bound. The ledger lists
all new tips and the exact references of the additional fork.

## 17 December 2026

At 16:35 UTC all **146 public forks** responded. GitHub listed 123 direct
forks and 23 children. The 7,325 heads and 684 tags pointed to 1,613
distinct commits after peeling. The same inclusive 12 September cutoff
gave 49 active repositories with 3,709 heads and 317 tags. Across the
whole network **533 tips** met the commit date cutoff. Of the 494 in the
previous review, 490 remain advertised. All 43 newly represented commits
are in the window.

The [ledger](../../scripts/integration/forks-2026-12-12.json) records the
changes under `december_17_refresh`. Git added 243 branch names and 19
tags, including the new [nicarq](https://github.com/nicarq/ArkLib) and
[mal1keth](https://github.com/mal1keth/ArkLib) forks. Five branch pointers
changed. None disappeared. The 13 new peeled-tag rows bring the total
to 8,365 rows. To reproduce the digest from the previous snapshot, add
`added_rows_by_repository`, replace each `updated_heads` row after checking
its previous value, and sort as above. The relative stems in
`extension_client_pairs` name matching files under `ArkLib/Extensions/`
and `ArkLib/Tests/`, with suffix `.lean`.

### Results from the new tips

- Fifteen tips match PR heads. The six [WHIR](https://github.com/nicarq/ArkLib/branches)
  stage, invariant, stage proof, protocol, ACFY24 and binary-affine
  snapshots are ancestors of #1824, #1826, #1828, #1831, #1832 and #1833
  respectively. The [PR review](../../scripts/integration/arklib-pr-review-2026-12-12.json)
  follows the newer versions.
- [Nico Arqueros’s Akita work](https://github.com/nicarq/ArkLib/tree/c58c040c3d40a1dc3fd637c6a05e60adef321906)
  and [pdezk’s shared pool](https://github.com/pdezk/ArkLib/tree/27a5c62c89506a74ade404941e9dc960f885f3e8)
  contribute 31 extension modules and 30 acceptance clients, including
  #1839–41, #1844–45 and #1847. The [paper page](../kb/papers/DBKVBGLZT26.md)
  maps the assumptions and results. Two weighted Sum-check lemmas live in
  [DeterminingCodec](../../ArkLib/Extensions/ProofSystem/Sumcheck/DeterminingCodec.lean).
  The signed-shell rebase (#1707) retains the same library and test files.
- [Devon Tuma’s verifier proof](https://github.com/dtumad/ArkLib/commit/beff69c064f5b65463e22fd970d483296587572e)
  gives [acceptance before simulation](../../ArkLib/Extensions/ProofSystem/ToyProblem/Spec/Support.lean).
  A successful output on a fixed transcript forces both checks to pass.
  The [client](../../ArkLib/Tests/ProofSystem/ToyProblem/Spec/Support.lean)
  tests the contrapositive and checks kernel dependencies. The other
  verifier rewrites rely on a different VCVio revision. The six event
  equation proofs at `5364527816` target Lean 4.37.
- [Ferinko’s WHIR rebase](https://github.com/NethermindEth/ArkLibFri/commit/6ced436d760b3145f2a9ee78ac890e01848c4ecb)
  imports the VCVio Foxglove bridge in its shared proofs and changes the
  CompPoly pin. Its legacy completeness and soundness modules contain
  four and three admissions respectively. The separate [Zook encoder](../../ArkLib/Extensions/ProofSystem/Whir/Zook/Encoding.lean)
  groups message and randomness blocks. Its [client](../../ArkLib/Tests/ProofSystem/Whir/Zook/Encoding.lean)
  checks that different masks produce different codewords for a fixed message
  and seed. Query hiding and the cost of inversion remain open.
- The two identical generated trees at `c467779835` and `c67cbbe353`
  cover seven references with existing local pages. The other two
  generated heads match their previous trees. Canonical FRI-Binius
  already separates the additive and packing bases and retains the
  geometric block coefficient.

### Second pass on 17 December

The second scan at 17:45 UTC covered all 146 public forks again. Of 7,325
heads and 684 tags, one head moved. [Ferinko’s three WHIR commits](https://github.com/NethermindEth/ArkLibFri/compare/48c4fcb027e693ffc3f2d87f2cf844824c0d0b16...20d8b00d1aa47d366829a6a5281b9de9fda4dbd3)
changed 31 files. The [inventory](../../scripts/integration/forks-2026-12-12.json)
records both digests including peeled tags. The four proof files at that
tip contain three and four admissions for interactive completeness and
soundness, respectively, and four and nine for the legacy versions. The
extension ports use the canonical dependencies and add no admissions.

- [Zook masks](../../ArkLib/Extensions/ProofSystem/Whir/Zook/Mask.lean)
  retain the order of the right action. Swapping the power and the suffix
  requires commutation. The [matrix-unit test](../../ArkLib/Tests/ProofSystem/Whir/Zook/Mask.lean)
  separates the two orders. The row identity and the existence of a close
  masked encoding hold with the original order.
- [WHIR completeness](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Interaction/Completeness.lean)
  covers the honest protocol, including zero folds. The
  [collision argument](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Shared/Collision.lean)
  counts at most $\binom L2(2^m-1)$ bad points for a list of size $L$
  in $m$ variables. Both verifier interfaces use this estimate. The
  [final-query bound](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Interaction/Constraints.lean)
  handles arbitrary codes.
- The [interaction proof](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Interaction/Soundness.lean)
  establishes round-by-round soundness given the domain, rate, list-decoding
  and MCA hypotheses in `whir_rbrSoundness`. All four challenge estimates
  are proved. For [Sum-check](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Interaction/Sumcheck.lean),
  folding reflects the list outside the MCA event. Each nearby candidate
  contributes at most `degZ + degX` roots of a nonzero difference polynomial.
  The [shift proof](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Interaction/Shift.lean)
  uses uniqueness outside the collision event and a polynomial root bound.
  The [legacy proof](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Legacy/ProtocolSoundness.lean)
  establishes `reductionFinalFull_rbrSoundness` for the oracle reduction under
  the domain, list-decoding, MCA and rate hypotheses stated there. Its
  [Sum-check proof](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Legacy/SumcheckSoundness.lean)
  fixes the received word and original WHIR statement through all challenges.
  The [fold and final checks](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Legacy/ChallengeBounds.lean)
  then use the same distance conditions as the interaction proof. Guarded
  composition preserves the error assigned to each challenge in `fullError`.

- [Legacy perfect completeness](../../ArkLib/Extensions/ProofSystem/Whir/Spec/Legacy/Completeness.lean)
  holds for the entire schedule, including a prefix with zero iterations.
  The two protocol implementations now have proofs for the results
  corresponding to all 20 admissions identified at the reviewed fork tip.
  The coding hypotheses of the soundness theorems remain explicit.

Replay the [interaction](../../ArkLib/Tests/ProofSystem/Whir/Interaction.lean),
[collision](../../ArkLib/Tests/ProofSystem/Whir/SpecCollision.lean),
[legacy verifier](../../ArkLib/Tests/ProofSystem/Whir/LegacyVerifiers.lean),
[partial Sum-check](../../ArkLib/Tests/ProofSystem/Whir/LegacySumcheck.lean),
[full schedule](../../ArkLib/Tests/ProofSystem/Whir/LegacyProtocol.lean),
[perfect completeness](../../ArkLib/Tests/ProofSystem/Whir/LegacyCompleteness.lean) and mask
clients with `./scripts/lake-locked.sh test`. Their axiom checks complement
the isolated elaboration of the changed files.

## Findings

- **Already accounted for.** 27 tips were upstream ancestors, 101 matched merged PR heads,
  20 matched open PR heads, and 11 were ancestors of open PRs. Of the remaining 307, one
  was an empty orphan, 32 lacked added or modified Lean files, two matched on every changed
  Lean blob and 32 had no additional declaration names. The generated KB branch should be
  regenerated from a selected tree. The seven original coverage decisions include Victor Sint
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
added or modified Lean source. The `followup` table records a separate decision and its evidence for each of the 216 tips
originally awaiting review and the 32 with only a declaration-name match. Join the two
tables on the full commit hash. Counts describe tips, so the same result can appear in
multiple branches.

## Second pass over 248 tips

The comparison uses [the integrated tree at a6dec6a484](https://github.com/SlopDotCash/proximityprize/tree/a6dec6a48489b80d04ec76376402d5f1796bdba5).
The comparison columns for fork tips use the refreshed upstream revision and the
original downstream baseline.
For each tip the follow-up examines added or modified Lean files under `ArkLib/` since
its upstream merge base, excluding blobs already present anywhere in the integrated Lean
tree. This excludes the root umbrella, separate test trees, deletions and non-Lean files.

- **148 tips have a reviewed descendant.** The ledger gives one such commit for each,
  with the number of compared paths still byte-identical there and the number absent.
  Nineteen have a nonempty set of identical files at every compared path
  (`retained-in-successor`). In 114 cases the descendant retains some files unchanged
  and in 14 it retains none unchanged. One VCVio pin update changed only a test outside
  the library. `earlier-history` records an intermediate version. A descendant may
  rewrite or remove a proof. The counts do not imply a semantic equivalence or that
  the descendant was merged downstream.
- **33 parallel decoder snapshots** have no such ancestry link. All their compared
  paths occur in the decoder integration at `2c75cdd6fe`, with at least 98.6% of the
  files byte-identical at the same path in each case. `parallel-decoder` records these
  alternatives. The decoder comparison column also gives exact counts for the earlier
  decoder histories and the distinct optimized-curve variant.
- **67 additional lineages** have an individual explanation covering their strongest
  identified result, replacement or remaining obstacle. `canonical-counterpart`
  identifies a current implementation of a relevant result. `legacy-api` means the
  branch needs an interface port, while `alternate-contract` marks a change of game,
  assumptions, dependency pins or proof strategy. `prototype` marks the two standalone
  specification workflows. `unfinished-proof` identifies a specific admission in the
  proposed changes. That label also takes precedence for one earlier history.

Across these 248 tips, 189 touch a path owned by pinned ArkLib and 225 mention an import
absent from both the integration and the tip's added or modified Lean files. There are 170
tips in both groups. The ledger records a witness path for each nonzero count.
`canonical_path_count` counts compared paths owned by the pinned tree.
`absent_import_count` counts distinct apparent imports of ArkLib or ProximityPrize
modules in those files, using a text scan after stripping comments. A renamed module or
an import inside generated text can affect the scan. These are indicators of porting
work. They do not establish that a theorem is false or that all other imports resolve.

### Specific decisions

- **Duplex-sponge completeness.** The non-perfect input case at `72e45cd34d` already
  has the same additive loss in
  `DuplexSpongeFS.Optimized.duplex_sponge_fiat_shamir_payload_completeness`.
  `DuplexSpongeFS.FullWalk.uniform_completeness` omits the terminal-state hypothesis
  for the full walk. Neither completeness result establishes adaptive zero knowledge
  or a knowledge extractor.
- **Transcript and knowledge trees.** The formalfaest branches propose a natural-number
  recursion already supplied by `ProtocolSpec/Basic.lean` as `deriveTranscriptSRAux`,
  with zero and successor equations. The node and verifier knowledge conversions in
  `145746937` have current counterparts in `Interactive/Security/RoundByRound/KnowledgeTree`.
  Several apparent admission lines in this family are the failure messages of axiom
  checks. The older `1c5c5bd7` and `036d6f56` diffs do add a `sorry` in
  `OracleReduction/FiatShamir/SingleSalt.lean`. Neither file is imported by this review.
- **Shared state.** The flag-state counterexample and the subsingleton-state implication
  in `6aaaf49a` address different hypotheses from the reachable-output compatibility
  proof in `4c66dceb`. The averaged implication in `ImplicationsCore` keeps its
  marginal premise. Extending it requires a proof that connects the new hypothesis
  to the current reduction execution.
- **Ring switching.** The two candidate-set probability helpers in `2dcb2543`,
  `prEvent_exists_finset_le_card_mul` and `prEvent_exists_and_le_of_subsingleton`, are
  in the pinned VCVio `EvalDist.ProbabilityBounds`. Redeclaring them would conflict.
  The earlier packing and extraction changes are distinct from those helpers.

The [statement-lens port](https://github.com/Abraxas1010/ArkLib/tree/dc01088ff5286b9751c1a5c5074226a4e6a279c2)
adds `ArkLib.Extensions.OracleReduction.LiftContext.StatementCompleteness`. Projection
preserves membership exactly when the outer input language is contained in the preimage
of the inner one. Together with projection soundness this gives equality. Boolean witnesses
separate the two directions. The reduction and extractor rewrites remain outside this port.
Lean 4.36 checked the file. The preimage equality, composition and both separation
examples used at most `propext`, `Classical.choice` and `Quot.sound`.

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

The [power-curve port](https://github.com/mitschabaude-bot/ArkLib/tree/ec1c17cb91147ed9240877d3926bb524ed1621d7)
adds `ArkLib.Extensions.Data.CodingTheory.ReedSolomon.PowerAgreementBoundary`.
A degree-zero generator has MCA error zero for every module code. For the code of constant
words, the degree-`ℓ` generator has error at most `ℓ n² / |F|` at any radius, by counting
roots of coordinate differences. This covers the dimension and generator endpoint cases
excluded by the positive-degree Johnson hypotheses. It does not transport the full verifier.
Lean 4.36 checked the file. All three theorems used only `propext`, `Classical.choice`
and `Quot.sound`.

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
  includes the earlier #1692 head as an ancestor. The revised head `a8bac613a8` has
  the exact same Git tree as `9390c44e0f`, including all proof and test files.
  It retains the same soundness error term and adds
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

## Interactive FRI-Binius

The [interactive opening branch](https://github.com/chung-thai-nguyen/ArkLib/tree/224382a58b470fe6016045b26396e6502615956c)
adds 18 extension modules and one acceptance client. They cover binary Basefold claim
composition, ring-switch tail decoding, and agreement of modular and unrolled verifiers
with their reference executions. The current protocol trees use `OracleProtocolSpec`.
Each soundness result retains its own verifier, parameter and sampling assumptions.

All 19 files passed individual Lean 4.36 checks in dependency order. For both
`Modular` and `Unrolled`, the audit covered `verifier_agrees`, `perfectCompleteness`,
`rbrKnowledgeSoundness`, `knowledgeSoundness` and `soundness`. Each used only
`propext`, `Classical.choice` and `Quot.sound`.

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
