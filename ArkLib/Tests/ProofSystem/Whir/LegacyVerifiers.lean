/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.ChallengeBounds

/-!
# Legacy WHIR verifier simulation clients

The output claims cover an arbitrary external oracle implementation. The final
query bound also works without a sampler for the field.
-/

namespace Whir.Spec.Test

open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F] {m n : ℕ}
  (domain : Domain.SmoothCosetFftDomain n F)

example (k : Fin (m + 1)) (δ : ℝ≥0) :
    Soundness.FinalBound (degZ := 2) (degX := 1) domain k 0 δ :=
  Soundness.finalBound domain k 0 δ

variable [SampleableType F] [Inhabited F]
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

example (k : Fin (m + 1)) (t : ℕ) :
    Soundness.FoldVerifierSpec (degZ := 2) (degX := 1) init impl domain k t :=
  Soundness.foldVerifier_spec init impl domain k t

example (params : FoldingParams m) :
    Soundness.FinalVerifierSpec (degZ := 2) (degX := 1) init impl domain params :=
  Soundness.verifierFinal_spec init impl domain params

run_cmd do
  for decl in [``Whir.Spec.Soundness.foldVerifier_spec,
      ``Whir.Spec.Soundness.verifierFinal_spec,
      ``Whir.Spec.Soundness.foldReduction_rbrSoundness_of_shift_bound,
      ``Whir.Spec.Soundness.foldReduction_rbrSoundness,
      ``Whir.Spec.Soundness.relationPre_iff_roundLanguage,
      ``Whir.Spec.Soundness.relationMid_iff_roundLanguage,
      ``Whir.Spec.Soundness.shiftBound_of_interaction,
      ``Whir.Spec.Soundness.finalBound,
      ``Whir.Spec.Soundness.reductionFinal_rbrSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.Test
