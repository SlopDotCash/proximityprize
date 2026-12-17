/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.Completeness

/-! # WHIR oracle reduction completeness under arbitrary external oracle implementations -/

namespace Whir.Spec.LegacyCompletenessTest

open OracleComp OracleSpec

variable {ι σ : Type} {oSpec : OracleSpec ι}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]

/-- The empty prefix preserves honest data even on a singleton domain. -/
example (domain : Domain.SmoothCosetFftDomain 0 F) :
    (sumcheckReduction oSpec domain 0 (degZ := 0) (degX := 0) 0).perfectCompleteness
      init impl (Completeness.relationPre domain 0) (Completeness.relationMid domain 0 0) :=
  Completeness.sumcheckReduction_perfectCompleteness init impl domain 0 le_rfl

private def schedule : FoldingParams 2 where
  num_whir_rounds := 1
  num_sumcheck_rounds _ := 1
  sum_num_sumcheck_rounds_le := by
    rw [Fin.sum_univ_two]
  num_queries _ := 2

/-- One ordinary fold and one final sumcheck prefix, with unequal degree bounds. -/
example [Inhabited F] (domain : Domain.SmoothCosetFftDomain 3 F) :
    (reductionFinalFull (degZ := 2) (degX := 1) oSpec domain schedule).perfectCompleteness
      init impl (Completeness.relationPre domain 2) Set.univ :=
  Completeness.reductionFinalFull_perfectCompleteness init impl domain schedule (by decide)

/--
info: 'Whir.Spec.Completeness.sumcheckReduction_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.Completeness.sumcheckReduction_perfectCompleteness

/--
info: 'Whir.Spec.Completeness.foldReduction_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.Completeness.foldReduction_perfectCompleteness

/--
info: 'Whir.Spec.Completeness.oracleReduction_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.Completeness.oracleReduction_perfectCompleteness

/--
info: 'Whir.Spec.Completeness.reductionFinal_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.Completeness.reductionFinal_perfectCompleteness

/--
info: 'Whir.Spec.Completeness.reductionFinalFull_perfectCompleteness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.Completeness.reductionFinalFull_perfectCompleteness

end Whir.Spec.LegacyCompletenessTest
