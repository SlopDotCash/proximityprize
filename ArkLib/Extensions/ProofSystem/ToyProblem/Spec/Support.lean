/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma

Adapted from dtumad/ArkLib (beff69c064f5b65463e22fd970d483296587572e).
-/
module

public import ArkLib.ProofSystem.ToyProblem.Spec.General

/-!
# Toy verifier acceptance before simulation

A successful output in the support of the routed verifier suffices for acceptance.
The caller can check this before choosing a simulation and initial state.
-/

@[expose] public section

namespace ToyProblem.Spec

open OracleSpec OracleComp ProtocolSpec

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A] [DecidableEq F] [DecidableEq A]
  (k t : ℕ)

/-- Successful execution at a fixed transcript forces both checks to pass. -/
lemma accepts_of_mem_support_verifier
    (encode : (Fin k → F) → (ι → A))
    (stmtIn : Statement (F := F) k × (∀ i, OracleStatement ι A i))
    (tr : FullTranscript (pSpec (ι := ι) (F := F) k t))
    {y : OutputStatement × (∀ i, OutputOracleStatement i)}
    (hy' : some y ∈ support
      (((oracleVerifier (k := k) (t := t) encode).toVerifier).run stmtIn tr).run) :
    Accepts (k := k) (t := t) encode stmtIn.1 stmtIn.2
      (tr ⟨0, by decide⟩) (tr ⟨1, by decide⟩) (tr ⟨2, by decide⟩) := by
  -- Peel the output-oracle assembly map introduced by `OracleVerifier.toVerifier`.
  let V := oracleVerifier (k := k) (t := t) encode
  let assemble := fun (stmtOut : OutputStatement) =>
    (stmtOut, V.materializeOutput tr.challenges stmtIn.2 tr.messages)
  have hyMap : some y ∈ support
      (Option.map assemble <$> simulateQ
        (OracleInterface.simOracle2 []ₒ stmtIn.2 tr.messages)
        (V.verify stmtIn.1 tr.challenges).run) := by
    exact hy'
  obtain ⟨result, hresult, hresult_eq⟩ :=
    mem_support_map_peel (Option.map assemble) _ hyMap
  cases result with
  | none => simp at hresult_eq
  | some a =>
      -- Collapse the verifier body itself to the deterministic acceptance predicate.
      have hVerify :
          simulateQ (OracleInterface.simOracle2 []ₒ stmtIn.2 tr.messages)
              (V.verify stmtIn.1 tr.challenges).run =
            pure (if Accepts (k := k) (t := t) encode stmtIn.1 stmtIn.2
              (tr.challenges ⟨0, rfl⟩) (tr.messages ⟨1, rfl⟩)
              (tr.challenges ⟨2, rfl⟩)
              then some () else none) := by
        simpa only [V] using oracleVerifier_simulateQ_eq_pure_ite
          (k := k) (t := t) encode stmtIn.1 stmtIn.2 tr.challenges tr.messages
      rw [hVerify] at hresult
      simp only [support_pure, Set.mem_singleton_iff] at hresult
      split at hresult
      · rename_i hcond
        exact hcond
      · exact absurd hresult (Option.some_ne_none a)

end ToyProblem.Spec
