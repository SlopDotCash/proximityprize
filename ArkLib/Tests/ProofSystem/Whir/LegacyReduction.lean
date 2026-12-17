/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.Data.Fin.Tuple.AppendEmpty
import ArkLib.Extensions.OracleReduction.Composition.Sequential.Materialize
import ArkLib.Extensions.ProofSystem.Whir.Spec.SoundnessRelations

/-!
# WHIR oracle reduction with two different degree bounds

The schedule folds one variable, then two. Its final Sum-check uses two of
the remaining three variables. A small domain reaches a singleton earlier.
-/

namespace Whir.Spec.Test

private def schedule : FoldingParams 6 where
  num_whir_rounds := 2
  num_sumcheck_rounds i := if i = 0 then 1 else 2
  sum_num_sumcheck_rounds_le := by
    rw [Fin.sum_univ_three]
    decide
  num_queries _ := 3

example : numVarsRec 6 schedule.num_sumcheck_rounds 2 = 3 := by decide

example : subdomainRec_aux 2 schedule.num_sumcheck_rounds 2 = 0 := by decide

example {F : Type} [Field F] (domain : Domain.SmoothCosetFftDomain 2 F) :
    subdomainRec domain schedule.num_sumcheck_rounds 2 ≍ domain.subdomain 3 :=
  Domain.CosetFftDomain.subdomain_subdomain (k := 1) (j := 2)

open MvPolynomial in
example {F : Type} [Field F] (f : F⦃≤ 1⦄[X Fin 6]) (w : WeightPolynomial F 6 2 1) :
    MvPolynomial.eval₂ MvPolynomial.C (Fin.cases f.val MvPolynomial.X) w.val ∈
      F⦃≤ 3⦄[X Fin 6] :=
  Utils.composePolynomials_degree_separate f w

example {F : Type} [Field F] [DecidableEq F] (domain : Domain.SmoothCosetFftDomain 5 F) :
    Soundness.relationRound (degZ := 2) (degX := 1) domain schedule (fun _ ↦ 0) 0 =
      Soundness.relationPre (degZ := 2) (degX := 1) domain 6 0 := rfl

run_cmd do
  for decl in [``Fin.fappend₂_empty,
      ``Domain.CosetFftDomain.subdomain_subdomain,
      ``Whir.Spec.subdomainRec_add,
      ``Whir.Spec.g_hat_degree,
      ``Whir.Spec.reductionFinalFull,
      ``Whir.Spec.Soundness.relationPre,
      ``Whir.Spec.Soundness.relationMid,
      ``Whir.Spec.Soundness.relationRound,
      ``Whir.Spec.Soundness.relationLastRound,
      ``Whir.Spec.Soundness.relationFinal,
      ``Whir.Spec.Utils.composePolynomials_degree_separate,
      ``Whir.Spec.Utils.whirWeightPolynomial_mem_restrictDegree_separate,
      ``OracleVerifier.materializeOutputOracle_heq_messages,
      ``OracleVerifier.seqCompose_materializeOutput_last] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.Test
