/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Sumcheck.Interaction.StateRestorationSoundness

/-! # Kernel dependencies of the downstream Sumcheck restoration endpoints -/

run_cmd do
  for decl in [``Sumcheck.Interaction.Restoration.replay_execute_eq,
      ``Sumcheck.Interaction.Restoration.nativeRestoration_expected_soundness,
      ``Sumcheck.Interaction.Restoration.nativeRestoration_queryBound_soundness] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
