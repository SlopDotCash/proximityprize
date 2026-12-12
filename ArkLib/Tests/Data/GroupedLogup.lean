/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Logup.Algebra.Reconstruction
import ArkLib.Extensions.ProofSystem.Logup.Algebra.Grouped
import ArkLib.Extensions.ProofSystem.Logup.Interaction.Config
import ArkLib.Extensions.ProofSystem.Logup.Lookup.Config

/-! # Kernel dependencies of GroupedLogup -/

run_cmd do
  for decl in [``Logup.Reconstruction.reconstructM_id,
      ``Logup.reconstruct_eq_reconstructWithKernel,
      ``Logup.batchedPolynomial_mem_restrictDegree,
      ``Logup.sum_eval_batchedPolynomial,
      ``Logup.eval_clearedNumerator_eq_zero_of_groupResidual_eq_zero,
      ``Logup.Interaction.Config.isSome_create?,
      ``Logup.Lookup.Config.isSome_create?] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
