/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.SumcheckSoundness

/-! # Legacy WHIR sumcheck with an empty sequence of challenges -/

namespace Whir.Spec.Test

open scoped NNReal

example {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F]
    {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
    (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
    {n : ℕ} (domain : Domain.SmoothCosetFftDomain n F) (δ : ℝ≥0) :
    (sumcheckReduction oSpec domain n (degZ := 2) (degX := 1) 0).verifier.rbrSoundness
      init impl (Soundness.relationPre domain n δ).language
      (Soundness.relationMid domain n 0 δ).language (fun _ => sumcheckError F 2 1 0 0) :=
  Soundness.sumcheckReduction_rbrSoundness init impl domain 0 δ 0 0 le_rfl
    (fun _ h => (Nat.not_lt_zero _ h).elim) (fun _ h => (Nat.not_lt_zero _ h).elim)
    (fun _ h => (Nat.not_lt_zero _ h).elim)

run_cmd do
  for decl in [``Whir.Spec.Soundness.append_guarded, ``Whir.Spec.Soundness.chain_guarded,
      ``Whir.Spec.Soundness.lift_indexed, ``Whir.Spec.Soundness.sumcheckGuarded,
      ``Whir.Spec.Soundness.sumcheck_challenge_spec,
      ``Whir.Spec.Soundness.sumcheckReduction_rbrSoundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.Test
