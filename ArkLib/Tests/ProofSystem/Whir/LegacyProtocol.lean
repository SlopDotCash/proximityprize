/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.ProtocolSoundness

/-!
# Soundness of the complete legacy WHIR schedule

With no folding iterations and zero variables, the schedule still executes the
final verifier. No rate or correlated agreement hypothesis is needed in this case.
-/

namespace Whir.Spec.Test

open scoped NNReal

private def terminalOnly : FoldingParams 0 where
  num_whir_rounds := 0
  num_sumcheck_rounds _ := 0
  num_queries _ := 2
  sum_num_sumcheck_rounds_le := by simp

example {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F] [Inhabited F]
    {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    {n : ℕ} (D : Domain.SmoothCosetFftDomain n F) (δ ℓ : ℕ → ℝ≥0)
    (hl : Code.IsListDecodable
      (ReedSolomon.code (D : Fin (2 ^ n) ↪ F) 1 : Set (Fin (2 ^ n) → F)) (δ 0) (ℓ 0)) :
    (reductionFinalFull (degZ := 2) (degX := 1) oSpec D terminalOnly).verifier.rbrSoundness
      init impl (Soundness.relationRound D terminalOnly δ 0).language
      (Soundness.relationFinal D terminalOnly).language
      (Soundness.fullError D 2 1 terminalOnly δ ℓ 0) := by
  apply Soundness.reductionFinalFull_rbrSoundness init impl D terminalOnly δ ℓ 0
    (Nat.zero_le _)
  · intro i hi j hj
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst i j
    rw [Domain.CosetFftDomain.subdomain_zero_eq_self]
    exact hl
  · exact fun _ _ j hj => (Nat.not_lt_zero j hj).elim
  · exact fun _ _ j hj => (Nat.not_lt_zero j hj).elim

run_cmd do
  for decl in [``Whir.Spec.Soundness.foldGuarded, ``Whir.Spec.Soundness.finalGuarded,
      ``Whir.Spec.Soundness.roundGuarded, ``Whir.Spec.Soundness.oracleReduction_rbrSoundness,
      ``Whir.Spec.Soundness.reductionFinalFull_rbrSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.Test
