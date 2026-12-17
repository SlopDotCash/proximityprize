/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma

Adapted from dtumad/ArkLib (beff69c064f5b65463e22fd970d483296587572e).
-/

import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.ToyProblem.Spec.Support

/-!
# Test acceptance without a simulation

A rejected transcript has no successful verifier output, even before simulation.
-/

namespace ToyProblem.Spec

open OracleSpec OracleComp ProtocolSpec

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A] [DecidableEq F] [DecidableEq A]
  (k t : ℕ)

example (encode : (Fin k → F) → (ι → A))
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i))
    (tr : FullTranscript (pSpec (ι := ι) (F := F) k t))
    (h : ¬ Accepts (k := k) (t := t) encode stmtIn.1 stmtIn.2
      (tr ⟨0, by decide⟩) (tr ⟨1, by decide⟩) (tr ⟨2, by decide⟩))
    (y : OutputStatement × (∀ i, OutputOracleStatement i)) :
    some y ∉ support
      (((oracleVerifier (k := k) (t := t) encode).toVerifier).run stmtIn tr).run :=
  fun hy ↦ h (accepts_of_mem_support_verifier (k := k) (t := t) encode stmtIn tr hy)

run_cmd do
  for ax in ← Lean.collectAxioms ``ToyProblem.Spec.accepts_of_mem_support_verifier do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in toy verifier acceptance"

end ToyProblem.Spec
