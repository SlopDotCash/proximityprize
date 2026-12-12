/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Ported from quangvdao/ArkLib at 6aa8b6fe8059cecc0e53607ca811a933a0f8e0b7.
-/

import ArkLib.Extensions.Data.CodingTheory.ReedSolomon.PaperGuide
import ArkLib.Tests.Examples.ReedSolomon.CurveMigration
import ArkLib.Tests.Examples.ReedSolomon.LambdaVM
import ArkLib.Tests.Examples.ReedSolomon.ProveKit
import ArkLib.Tests.Examples.ReedSolomon.ZisK

/-!
# Concrete applications of the quantitative Reed--Solomon results

This is the application companion to the reusable `ArkLib.Extensions.Data.CodingTheory.ReedSolomon.PaperGuide`.
For [DKT26], the November 2026 revision of ePrint 2026/2056, it imports maintained concrete
parameter instantiations without introducing a dependency from `ArkLib` to `ArkLibExamples`.

## Current curve-aware application rows

`ArkLibExamples.ReedSolomon.CurveMigration` is the semantic owner for the 32 application curves
used by the current paper. Each row obtains an exceptional set from
`ReedSolomon.exists_exceptional_exactPowerAgreement_best`, whose bound is the minimum of
independently proved successive-stage and factorwise-squarefree bounds, and then bounds its
cardinality by the recorded integer budget; exact power agreement holds outside that set. The
squarefree term uses the ordinary threshold `L₀ = D+1`. The reusable mathematical guide also
exposes `ReedSolomon.exists_exceptional_exactPowerAgreement_bestOptimized`, whose independently
minimized ordinary threshold is the paper-exact factorwise objective and is proved no larger. The
application rows keep their chosen code parameters and retention thresholds; ZisK and LambdaVM
record exact squarefree ceilings using the tight Taylor exponent `max(0, 2D-3)`.

For each received tuple, one bounded exceptional set is fixed before the challenge and candidate.
Outside it, every sufficiently agreeing candidate of degree below the profile dimension is an
exact power combination of constituent polynomials of the same degree bound. Its complete
agreement set equals the constituents' common agreement set.

* The 15 ProveKit curves are exposed by
  `ArkLibExamples.ReedSolomon.CurveMigration.ProveKit.passportOuter_exists_exceptional_best` for
  six Passport outer rows,
  `ArkLibExamples.ReedSolomon.CurveMigration.ProveKit.passportInternal_exists_exceptional_best`
  for four internal rows,
  `ArkLibExamples.ReedSolomon.CurveMigration.ProveKit.goldilocksWitness_exists_exceptional_best`
  for four lookup-witness rows, and
  `ArkLibExamples.ReedSolomon.CurveMigration.ProveKit.goldilocksBlind_exists_exceptional_best` for
  the remaining blinding row.
* `ArkLibExamples.ReedSolomon.CurveMigration.ZisK.exists_exceptional_best` covers all eight
  compressed-final-STARK curves.
* `ArkLibExamples.ReedSolomon.CurveMigration.LambdaVM.exists_exceptional_best` covers all nine
  LambdaVM CPU curves.

## Budget, query, and byte-count theorems

These theorems separate inputs from deductions. Curve dimensions, field sizes, proof-system
schedules, measured compressed sizes, and fitted compression ratios are explicit constants or
protocol assumptions. Lean proves the exceptional-set inequalities, query arithmetic, interval
bounds, and byte identities that follow from them. A phase-local certificate does not by itself
claim security for a deployed transcript, and an expected byte count is not a serializer
or a fresh measurement.

* ProveKit schedule witnesses are
  `ArkLibExamples.ReedSolomon.ProveKit.passportOuterWitness_budget`,
  `ArkLibExamples.ReedSolomon.ProveKit.passportInternalZk_budget`,
  `ArkLibExamples.ReedSolomon.ProveKit.goldilocksLookupWitness_budget`, and
  `ArkLibExamples.ReedSolomon.ProveKit.goldilocksLookupBlind_budget`. The byte-count
  conclusions are `ArkLibExamples.ReedSolomon.ProveKit.passportExpectedSaving_interval` and
  `ArkLibExamples.ReedSolomon.ProveKit.goldilocksLookupExpectedSaving_interval`. The budgets certify
  the stated phase allocations from the supplied schedule and field assumptions. The byte-count
  theorems prove exact rational expectation
  intervals from the checked tree model and supplied measurement inputs; they do not measure a
  deployment or combine unrelated protocol phases.
  `ScheduleBudget` covers per-round and adjacent-transition obligations only. For the separate
  Passport phases, see `ProveKit.Passport.outer_localBudgets` and
  `ProveKit.Passport.internal_localBudgets`; their docstrings identify the companion checks.
  For Goldilocks, also read `goldilocksLookupBlindTail_transition`,
  `goldilocksLookupBlindTail_query`, `goldilocksLookupBlindTail_ood`, and
  `goldilocksLookupBlindTail_identity` in `ProveKit/Budgets.lean`.
  No theorem unions these phase bounds into whole-transcript security.
* `ArkLibExamples.ReedSolomon.ZisK.exists_nested_exceptional` composes the powers challenges fixed
  by the stated final-STARK profile; it is a local algebraic error certificate, not an end-to-end
  soundness theorem.
  `ArkLibExamples.ReedSolomon.ZisK.queries_at_target` proves the 51-query target and
  `ArkLibExamples.ReedSolomon.ZisK.proof_size` proves an 11,760-byte reduction in the
  field-and-hash model. That analytical identity is separate from the measured compressed-proof
  reduction reported in the paper.
* `ArkLibExamples.ReedSolomon.LambdaVM.CPU.exists_certified_cpu_budget` combines the nine curve
  sets, the complete candidate list, the early-anchor collision bound, and the 208-query local
  error.
  `ArkLibExamples.ReedSolomon.LambdaVM.CPU.proof_size` proves the 55,992-byte nominal reduction,
  while `ArkLibExamples.ReedSolomon.LambdaVM.CPU.expectedNetSaving_bounds` places the
  deduplicated expected saving strictly between 55,617 and 55,618 bytes. The trace dimensions,
  query schedule, and byte-count model are inputs.
  `ArkLibExamples.ReedSolomon.LambdaVM.CPU.serialized_proof_size` separately checks the recorded
  59,832-byte reduction in both the CPU subproof and the complete benchmark proof. Its file
  lengths and serialized response widths are empirical inputs, not facts derived from a verified
  serializer. Lean proves the local error bound and the stated arithmetic, not the measurements,
  runtime behavior, or whole-proof-system security.

These modules prove concrete mathematical certificates and explicit schedule or byte-count
identities.
They do not formalize complete deployed transcripts, serializers, or an integrated implementation
of the paper's fast decoder.
-/
