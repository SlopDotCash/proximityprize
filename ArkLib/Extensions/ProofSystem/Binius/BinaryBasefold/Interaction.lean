/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.ProofSystem.Binius.BinaryBasefold.Opening
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction.ClaimComposition
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction.Prover
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction.Verifier

/-!
# Binary Basefold in the interaction layer

The Interactive prover performs folding, sends the block oracles and final scalar, and
receives the final queries. The Interactive verifier runs the original checks. Both keep the
same input relations and indexed round schedule.
-/

@[expose] public section

noncomputable section

open OracleSpec OracleComp ProtocolSpec Interactive.Legacy AdditiveNTT
open Interaction.TwoParty.Lens
open scoped ENNReal NNReal

namespace Binius.BinaryBasefold.Interaction

variable {r : ℕ} [NeZero r] {L : Type} [Field L] [Fintype L] [DecidableEq L]
  [SampleableType L]
variable (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (Fintype.card K = 2)]
  [Algebra K L]
local instance [Finite K] : Fact (Nat.Prime (ringChar K)) := ⟨CharP.prime_ringChar K⟩
variable (β : Fin r → L) [Fact (LinearIndependent K β)] [Fact (β 0 = 1)]
variable {ℓ R ϑ : ℕ} [NeZero ℓ] [NeZero R] [NeZero ϑ]
  {h_rate : ℓ + R < r} [Fact (ϑ ∣ ℓ)]
variable (γ : ℕ)

open Binius.Interaction (ambient challengeOracle draw nodeError)

section Full

variable {Context : Type} (multiplier : Multiplier Context L ℓ) {𝓑 : Fin 2 ↪ L}

local notation "fullSpec" =>
  fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)

local notation "legacyFullVerifier" =>
  FullBinaryBasefold.fullOracleVerifier K β multiplier γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑)

/-- The oracle tree for the core interaction followed by the proximity check. -/
abbrev fullProtocol := oracleProtocol fullSpec

/-- The original uniform challenge distribution indexed by the oracle tree. -/
def fullChallengeImpl := draw (pSpec := fullSpec)

/-- The core-and-query verifier in the interaction layer. -/
abbrev fullVerifier := nativeFullVerifier K β γ multiplier
  (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)

/-- The core-and-query reduction in the interaction layer. -/
def fullReduction := Interactive.OracleReduction.mk
  (fullProver K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
  (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))

omit [SampleableType L] in
/-- The native verifier agrees with the original verifier on all oracle data and transcripts. -/
theorem fullVerifier_agrees :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).Agrees
      (embedOracleVerifier (pSpec := fullSpec) (Oₛₒ := fun i : Empty => nomatch i)
        legacyFullVerifier) := by
  rw [fullVerifier, nativeFullVerifier_eq K β multiplier γ (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)]
  exact fun _ _ _ => rfl

/-- The legacy challenge error at the corresponding challenge node. -/
def fullChallengeError :=
  nodeError (FullBinaryBasefold.fullRbrKnowledgeError K β γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate))

local notation "fullStrictInput" =>
  strictRoundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0
local notation "fullInput" =>
  roundRelation (multpoly := multiplier.polynomial) K β (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) 0
local notation "fullError" =>
  ((∑ j, FullBinaryBasefold.fullRbrKnowledgeError K β γ (ϑ := ϑ)
    (h_ℓ_add_R_rate := h_rate) j : ℝ≥0) : ℝ≥0∞)

/-- The native prover and verifier are perfectly complete on the exact-encoding relation. -/
theorem fullReduction_perfectCompleteness :
    (fullReduction K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)).completeness
      (challengeOracle (pSpec := fullSpec)) fullStrictInput acceptRejectOracleRel 0 := by
  exact (Interactive.OracleVerifier.Agrees.oracleReduction_completeness_iff
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑)) _ _ _ _ _).mpr
    (fullProver_perfectCompleteness K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))

/-- The native verifier keeps the same error at each challenge node. -/
theorem fullVerifier_rbrKnowledgeSoundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.rbrKnowledgeSoundnessUsing
        (fun stmt wit => (stmt, wit) ∈ fullInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (fullChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (fullChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundnessOfAgreement
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i)
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (FullBinaryBasefold.fullOracleVerifier_rbrKnowledgeSoundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

/-- Ordinary knowledge soundness holds at the original sum of challenge errors. -/
theorem fullVerifier_knowledgeSoundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.nonAdaptiveKnowledgeSoundness (challengeOracle (pSpec := fullSpec))
        fullInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (fullProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        fullError :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i)
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

/-- Ordinary soundness holds at the same sum of challenge errors. -/
theorem fullVerifier_soundness :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.nonAdaptiveSoundness (challengeOracle (pSpec := fullSpec))
        (fullInput).language acceptRejectOracleRel.language fullError :=
  Binius.Interaction.soundnessOfAgreement
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i)
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (FullBinaryBasefold.fullOracleVerifier_soundness K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

local notation "concreteError" =>
  FullBinaryBasefold.concreteBinaryBasefoldKnowledgeError L ℓ R ϑ γ

/-- Ordinary knowledge soundness also holds at the original closed-form bound. -/
theorem fullVerifier_knowledgeSoundness_concrete :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.nonAdaptiveKnowledgeSoundness (challengeOracle (pSpec := fullSpec))
        fullInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (fullProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        concreteError :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i)
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (FullBinaryBasefold.fullOracleVerifier_knowledgeSoundness_concrete K β multiplier γ
      (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init)
      (impl := ambient.impl))

/-- Ordinary soundness holds at the same closed-form bound. -/
theorem fullVerifier_soundness_concrete :
    (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
      |>.nonAdaptiveSoundness (challengeOracle (pSpec := fullSpec))
        (fullInput).language acceptRejectOracleRel.language concreteError :=
  Binius.Interaction.soundnessOfAgreement
    (pSpec := fullSpec) (outputInterface := fun i : Empty => nomatch i)
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := 𝓑))
    (FullBinaryBasefold.fullOracleVerifier_soundness_concrete K β multiplier γ (ϑ := ϑ)
      (h_ℓ_add_R_rate := h_rate) (𝓑 := 𝓑) (init := ambient.init) (impl := ambient.impl))

end Full

section Openings

open MvPolynomial RingSwitching

variable {StmtIn WitIn : Type} (witnessEquiv : WitIn ≃ MultilinearPoly L ℓ)

local notation "tailSpec" =>
  fullPSpec K β γ (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)
local notation "openingSpec" => ((!p[] : ProtocolSpec 0) ++ₚ tailSpec)
local notation "openingError" => ProductClaim.openingError K β γ (ϑ := ϑ) (h_rate := h_rate)

/-- The opening protocol, including the zero-message claim reduction. -/
abbrev openingProtocol := oracleProtocol openingSpec

/-- The uniform sampler for the opening protocol's challenge nodes. -/
def openingChallengeImpl := draw (pSpec := openingSpec)

/-- The error at the corresponding legacy opening challenge. -/
def openingChallengeError := nodeError openingError

section Product

variable {Context : Type} (multiplier : Multiplier Context L ℓ)
  (toClaim : StmtIn → Context × L)

local notation "legacyProductVerifier" =>
  ProductClaim.openingVerifier K β multiplier toClaim γ (ϑ := ϑ) (h_rate := h_rate)
/-- Initialize the product claim and evaluate the native core-and-query verifier. -/
def nativeProductVerifier := openProductClaimVerifier tailSpec K β toClaim
  (ϑ := ϑ) (h_rate := h_rate)
  (fullVerifier K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := boolEmbedding L))

/-- Initialize the product claim and honest witness before running native Binary Basefold. -/
def nativeProductReduction := openProductClaim tailSpec K β toClaim multiplier witnessEquiv
  (ϑ := ϑ) (h_rate := h_rate)
  (fullReduction K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := boolEmbedding L))

omit [SampleableType L] in
/-- The direct product-claim verifier agrees with the original opening. -/
theorem nativeProductVerifier_agrees :
    (nativeProductVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate)).Agrees
      (embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i) legacyProductVerifier) :=
  openProductClaimVerifier_agrees tailSpec K β toClaim _ _
    (fullVerifier_agrees K β γ multiplier (ϑ := ϑ) (h_rate := h_rate) (𝓑 := boolEmbedding L))

omit [SampleableType L] in
/-- The native product reduction uses the direct product verifier. -/
theorem nativeProductReduction_verifier :
    (nativeProductReduction K β γ witnessEquiv multiplier toClaim
      (ϑ := ϑ) (h_rate := h_rate)).verifier =
      nativeProductVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate) :=
  openProductClaim_verifier tailSpec K β toClaim multiplier witnessEquiv _

local notation "productStrictInput" =>
  ProductClaim.strictInputRelation K β multiplier toClaim witnessEquiv
    (ϑ := ϑ) (h_rate := h_rate)
local notation "productInput" =>
  ProductClaim.inputRelation K β multiplier toClaim witnessEquiv (ϑ := ϑ) (h_rate := h_rate)

/-- The native product-claim opening is perfectly complete for exact first-oracle encodings. -/
theorem nativeProductReduction_perfectCompleteness :
    (nativeProductReduction K β γ witnessEquiv multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.completeness (challengeOracle (pSpec := openingSpec))
        productStrictInput acceptRejectOracleRel 0 :=
  openProductClaim_perfectCompleteness tailSpec K β toClaim multiplier witnessEquiv
    (ϑ := ϑ) (h_rate := h_rate) _ _
    (fullReduction_perfectCompleteness K β γ multiplier (ϑ := ϑ)
      (h_rate := h_rate) (𝓑 := boolEmbedding L))

/-- The product opening retains its round-by-round knowledge error. -/
theorem productVerifier_rbrKnowledgeSoundness :
    (nativeProductVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.rbrKnowledgeSoundnessUsing
        (fun stmt wit => (stmt, wit) ∈ productInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (openingChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (openingChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundnessOfAgreement
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i)
    (nativeProductVerifier_agrees K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
    (ProductClaim.openingVerifier_rbrKnowledgeSoundness K β multiplier toClaim witnessEquiv _
      γ ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate) (by exact Set.Subset.rfl))

/-- Ordinary knowledge soundness of the product opening at the sum of its challenge errors. -/
theorem productVerifier_knowledgeSoundness :
    (nativeProductVerifier K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
      |>.nonAdaptiveKnowledgeSoundness (challengeOracle (pSpec := openingSpec))
        productInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (openingProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        ((∑ j, openingError j : ℝ≥0) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i)
    (nativeProductVerifier_agrees K β γ multiplier toClaim (ϑ := ϑ) (h_rate := h_rate))
    (ProductClaim.openingVerifier_knowledgeSoundness K β multiplier toClaim witnessEquiv _
      γ ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate) (by exact Set.Subset.rfl))

end Product

section Evaluation

variable (evalQuery : StmtIn → MLPEvalStatement L ℓ)

local notation "legacyEvaluationVerifier" =>
  Opening.openingVerifier K β evalQuery γ (ϑ := ϑ) (h_rate := h_rate)
/-- A native product-claim verifier specialized to the equality multiplier. -/
abbrev nativeEvaluationVerifier :=
  nativeProductVerifier K β γ evalMultiplier (Opening.toProductClaim ∘ evalQuery)
    (ϑ := ϑ) (h_rate := h_rate)

/-- A native product-claim reduction specialized to the equality multiplier. -/
abbrev nativeEvaluationReduction :=
  nativeProductReduction K β γ witnessEquiv evalMultiplier (Opening.toProductClaim ∘ evalQuery)
    (ϑ := ϑ) (h_rate := h_rate)

omit [SampleableType L] in
/-- The native evaluation verifier agrees with the original evaluation opening. -/
theorem nativeEvaluationVerifier_agrees :
    (nativeEvaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate)).Agrees
      (embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i) legacyEvaluationVerifier) :=
  nativeProductVerifier_agrees K β γ evalMultiplier (Opening.toProductClaim ∘ evalQuery)
    (ϑ := ϑ) (h_rate := h_rate)

omit [SampleableType L] in
/-- The native evaluation reduction uses the direct evaluation verifier. -/
theorem nativeEvaluationReduction_verifier :
    (nativeEvaluationReduction K β γ witnessEquiv evalQuery
      (ϑ := ϑ) (h_rate := h_rate)).verifier =
      nativeEvaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate) :=
  nativeProductReduction_verifier K β γ witnessEquiv evalMultiplier
    (Opening.toProductClaim ∘ evalQuery) (ϑ := ϑ) (h_rate := h_rate)

local notation "evaluationStrictInput" =>
  Opening.strictInputRelation K β evalQuery witnessEquiv (ϑ := ϑ) (h_rate := h_rate)
local notation "evaluationInput" =>
  Opening.inputRelation K β evalQuery witnessEquiv (ϑ := ϑ) (h_rate := h_rate)

/-- The native evaluation opening is perfectly complete for exact first-oracle encodings. -/
theorem nativeEvaluationReduction_perfectCompleteness :
    (nativeEvaluationReduction K β γ witnessEquiv evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.completeness (challengeOracle (pSpec := openingSpec))
        evaluationStrictInput acceptRejectOracleRel 0 := by
  rw [Opening.strictInputRelation_eq K β evalQuery witnessEquiv]
  exact nativeProductReduction_perfectCompleteness K β γ witnessEquiv evalMultiplier
    (Opening.toProductClaim ∘ evalQuery) (ϑ := ϑ) (h_rate := h_rate)

/-- The evaluation opening retains its round-by-round knowledge error. -/
theorem evaluationVerifier_rbrKnowledgeSoundness :
    (nativeEvaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.rbrKnowledgeSoundnessUsing
        (fun stmt wit => (stmt, wit) ∈ evaluationInput)
        (fun _ _ out wit => (out, wit) ∈ acceptRejectOracleRel)
        (openingChallengeImpl K β γ (ϑ := ϑ) (h_rate := h_rate))
        (openingChallengeError K β γ (ϑ := ϑ) (h_rate := h_rate)) :=
  Binius.Interaction.rbrKnowledgeSoundnessOfAgreement
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i)
    (nativeEvaluationVerifier_agrees K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
    (Opening.openingVerifier_rbrKnowledgeSoundness K β evalQuery witnessEquiv γ
      ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate))

/-- Ordinary knowledge soundness of the evaluation opening at the sum of its challenge errors. -/
theorem evaluationVerifier_knowledgeSoundness :
    (nativeEvaluationVerifier K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
      |>.nonAdaptiveKnowledgeSoundness (challengeOracle (pSpec := openingSpec))
        evaluationInput acceptRejectOracleRel
        (knowledgeOutputDecoderOn (openingProtocol K β γ (ϑ := ϑ) (h_rate := h_rate)))
        ((∑ j, openingError j : ℝ≥0) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (pSpec := openingSpec) (outputInterface := fun i : Empty => nomatch i)
    (nativeEvaluationVerifier_agrees K β γ evalQuery (ϑ := ϑ) (h_rate := h_rate))
    (Opening.openingVerifier_knowledgeSoundness K β evalQuery witnessEquiv γ
      ambient.init ambient.impl (ϑ := ϑ) (h_rate := h_rate))

end Evaluation
end Openings

end Binius.BinaryBasefold.Interaction
