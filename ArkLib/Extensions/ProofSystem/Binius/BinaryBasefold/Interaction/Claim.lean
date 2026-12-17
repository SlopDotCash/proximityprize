/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Security.Agreement
public import ArkLib.Interactive.Legacy.OracleExecution
public import ArkLib.ProofSystem.Binius.BinaryBasefold.ProductClaim

/-!
# Binary Basefold claim initialization

Before the first protocol message, both parties put the input claim in the Binary Basefold
round-zero format. The honest prover initializes the witness from its polynomial. The input
oracle is passed through unchanged, and no verifier check runs in this phase.
-/

@[expose] public section

namespace Binius.BinaryBasefold.Interaction

open Interactive Interactive.Legacy Interaction.TwoParty.Lens
open OracleComp OracleSpec _root_.ProtocolSpec AdditiveNTT Sumcheck.Structured

variable {r : ℕ} [NeZero r]
variable {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (Fintype.card K = 2)] [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)] [Fact (β 0 = 1)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable {StmtIn WitIn Context : Type} (toClaim : StmtIn → Context × L)
  (multiplier : Multiplier Context L ℓ) (witnessEquiv : WitIn ≃ MultilinearPoly L ℓ)

local notation "inputs" =>
  family (OracleStatement K β (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) 0)
local notation "stmt₀" => Statement (L := L) (ℓ := ℓ) Context 0
local notation "wit₀" => Witness K β (h_ℓ_add_R_rate := h_rate) (ℓ := ℓ) 0

/-- Put the public product claim in round-zero form, without reading any oracle. -/
def claimVerifier :
    Interactive.OracleVerifier OracleProtocolSpec.done StmtIn stmt₀ inputs inputs where
  verify stmt _ := pure (initialStatement (toClaim stmt).1 (toClaim stmt).2)
  outputMap _ _ := OracleMap.fst inputs OracleBundle.empty

/-- Initialize the honest witness and forward the supplied input oracle. -/
noncomputable def claimReduction :
    Interactive.OracleReduction OracleProtocolSpec.done StmtIn inputs WitIn stmt₀ inputs wit₀ where
  prover stmt data witness := pure
    ((initialStatement (toClaim stmt).1 (toClaim stmt).2, data),
      initialWitness K β multiplier.polynomial (h_rate := h_rate)
        (toClaim stmt).1 (witnessEquiv witness))
  verifier := claimVerifier K β toClaim (ϑ := ϑ) (h_rate := h_rate)

omit [SampleableType L] [DecidableEq K] [Fact (Fintype.card K = 2)] [Fact (β 0 = 1)]
  [NeZero R] [Fact (ϑ ∣ ℓ)] in
/-- The native claim setup agrees with the former zero-message verifier. -/
theorem claimVerifier_agrees :
    (claimVerifier K β toClaim (ϑ := ϑ) (h_rate := h_rate)).Agrees
      (embedOracleVerifier
        (ProductClaim.frontVerifier K β toClaim (ϑ := ϑ) (h_rate := h_rate))) := by
  apply Interactive.OracleVerifier.Agrees.of_verifyWith
  · intro stmt data tr
    cases tr
    rfl
  · intro stmt data tr out hout
    funext i
    rfl

omit [SampleableType L] [DecidableEq K] [Fact (β 0 = 1)] [Fact (ϑ ∣ ℓ)] in
/-- Both formulations initialize the same witness and return the same statement and oracle. -/
theorem claimProver_eq (stmt : StmtIn) (data : (inputs).Data) (witness : WitIn) :
    (claimReduction K β toClaim multiplier witnessEquiv
      (ϑ := ϑ) (h_rate := h_rate)).prover stmt data witness =
      Generic.ProverStrategy.simulate (QueryImpl.empty (m := OracleComp unifSpec))
        (embedOracleProver
          (ProductClaim.frontReduction K β multiplier toClaim witnessEquiv
            (ϑ := ϑ) (h_rate := h_rate)).prover stmt data witness) := by
  rfl

end Binius.BinaryBasefold.Interaction
