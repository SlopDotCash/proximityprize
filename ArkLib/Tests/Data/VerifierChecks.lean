/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Sumcheck.Impl.VerifierChecks

/-! # Kernel dependencies of VerifierChecks -/

run_cmd do
  for decl in [``Sumcheck.Impl.VerifierChecks.sumM_congr_read,
      ``Sumcheck.Impl.VerifierChecks.sumM_id_eq_sum] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
