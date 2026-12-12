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
- **Decoder work.** Sixty snapshots include the September realignment at `2c75cdd6fe`
  with 1,723 changed paths. Taylor, Rojas and regular-center routines overlap a much older
  library. They involve algorithmic recovery and additional input contracts. A selective
  port needs to distinguish acceptance from unconditional coverage and to replace duplicated
  quantitative proofs with their current owners.
- **Other prototype families.** 39 duplex-sponge tips include a native-verifier alternative
  at `a8bac613a8` and concrete hybrid games at `f734307005`. Evaluate them against the same
  statement and query assumptions as #1687–1692. The 23 Binius tips include a computable
  Binius64 stack at `b8131317c9` referring to the former Choreo paths. The 29 folding and
  associated STARK tips include lossy FRI at `a21fd97429` and WHIR at `407fbc30f2`.
  The canonical library already has Johnson curve agreement. The alternate soundness games
  and constants require their own clients. The 67 interaction tips span earlier restoration
  and transcript APIs. The ten remaining tips cover experimental specs, resource composition,
  sumcheck and audit tooling. These groups record candidates for individual migration. They
  are not evidence of a completed import, a build, or a stronger prize result.
