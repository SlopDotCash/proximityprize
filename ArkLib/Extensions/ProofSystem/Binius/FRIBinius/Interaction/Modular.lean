/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Composition
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Sampling
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitch

/-!
# Modular FRI-Binius in the Interactive framework

The Interactive protocol appends the Binary Basefold evaluation opening to the tensor
ring-switching reduction. The verifier agrees with the legacy verifier on every transcript.
-/

@[expose] public section

noncomputable section

namespace Binius.FRIBinius.Interaction.Modular

open Module OracleComp OracleSpec ProtocolSpec RingSwitching.Packing Sumcheck.Structured
open scoped NNReal ENNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
  {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] [DecidableEq 𝔽₂] {r : ℕ} [NeZero r]
  (b : Basis (Fin r) 𝔽₂ L) [Fact (b 0 = 1)]
  {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)

/-- The Interactive tree for the frontend and the subsequent Binary Basefold opening. -/
abbrev protocol (γ : ℕ) := Interactive.Legacy.oracleProtocol
  (FRIBinius.RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- The source evaluation claim and proximity of the first oracle to the packed encoding. -/
abbrev inputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (FRIBinius.RingSwitch.inputInterface b (ϑ := ϑ) h_rate)

/-- The same evaluation claim with an exact first-oracle encoding. -/
abbrev strictInputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (FRIBinius.RingSwitch.inputInterface b (ϑ := ϑ) h_rate).strictView

local notation "profile" => biniusProfile κ L K β
local notation "context" => FRIBinius.RingSwitch.Context κ (L := L) (ℓ := ℓ)
local notation "prefixSpec" => TensorPrefix.pSpec profile (ℓ' := ℓ')
local notation "claim" => BinaryBasefold.Opening.contextualQuery (L := L) (ℓ := ℓ') context

/-- The evaluation opening's indexed schedule, including its zero-message claim setup. -/
abbrev tailSpec (γ : ℕ) :=
  (!p[] : ProtocolSpec 0) ++ₚ BinaryBasefold.fullPSpec 𝔽₂ b γ
    (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate)

/-- Open the packed polynomial at the evaluation point output by ring switching. -/
def tailReduction (γ : ℕ) :=
  BinaryBasefold.Interaction.nativeEvaluationReduction 𝔽₂ b γ
    (Equiv.refl (MultilinearPoly L ℓ')) claim (ϑ := ϑ) (h_rate := h_rate)

/-- The modular prover and verifier on the same Interactive oracle tree. -/
def reduction (γ : ℕ) :=
  Binius.Interaction.appendAcceptRejectCast
    (Binius.Interaction.oracleProtocol_append prefixSpec (tailSpec b (ϑ := ϑ) h_rate γ)).symm
    (RingSwitch.reduction κ K β b (ϑ := ϑ) h_rate h_dim)
    (tailReduction κ b (ϑ := ϑ) h_rate (ℓ := ℓ) γ)

/-- The modular verifier on the Interactive oracle tree. -/
abbrev verifier (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).verifier

/-- The honest modular prover on the same oracle tree. -/
abbrev prover (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).prover

/-- The unchanged modular challenge sampler. -/
abbrev challengeOracle (γ : ℕ) := Binius.Interaction.challengeOracle
  (pSpec := FRIBinius.RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- On every completed transcript, the native and reference verifiers make the same decision. -/
theorem verifier_agrees (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).Agrees
      (Interactive.Legacy.embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (FRIBinius.RingSwitch.fullVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ)) := by
  let legacyTail := BinaryBasefold.Opening.contextualVerifier 𝔽₂ b context γ
    (ϑ := ϑ) (h_rate := h_rate)
  have hTail : (tailReduction κ b (ϑ := ϑ) h_rate (ℓ := ℓ) γ).verifier.Agrees
      (Interactive.Legacy.embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i) legacyTail) := by
    unfold tailReduction
    rw [BinaryBasefold.Interaction.nativeEvaluationReduction_verifier]
    exact BinaryBasefold.Interaction.nativeEvaluationVerifier_agrees 𝔽₂ b γ claim
      (ϑ := ϑ) (h_rate := h_rate)
  unfold verifier reduction
  erw [Binius.Interaction.appendAcceptRejectCast_verifier]
  exact Binius.Interaction.appendVerifier_agrees prefixSpec (tailSpec b (ϑ := ϑ) h_rate γ)
    (outputInterface := fun i : Empty => nomatch i)
    (FRIBinius.RingSwitch.verifier κ K β b (ϑ := ϑ) h_rate h_dim)
    legacyTail _ _ (RingSwitch.verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim) hTail _

/-- Exact packed encodings give perfect completeness in the Interactive execution game. -/
theorem perfectCompleteness (γ : ℕ) :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).completeness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (strictInputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel 0 := by
  unfold reduction Binius.Interaction.appendAcceptRejectCast challengeOracle
  rw [show Binius.Interaction.challengeOracle
      (pSpec := FRIBinius.RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ) =
      StatefulOracle.ofStateless (Binius.Interaction.appendDrawCast
        (Binius.Interaction.oracleProtocol_append prefixSpec
          (tailSpec b (ϑ := ϑ) h_rate γ)).symm Binius.Interaction.draw Binius.Interaction.draw) from
    (congrArg StatefulOracle.ofStateless
      (Binius.Interaction.appendDrawCast_eq prefixSpec (tailSpec b (ϑ := ϑ) h_rate γ))).symm]
  apply Binius.Interaction.appendConstCast_perfectCompleteness
    (mid := BinaryBasefold.Opening.contextualStrictInputRelation 𝔽₂ b context
      (ϑ := ϑ) (h_rate := h_rate))
  · rw [← FRIBinius.RingSwitch.opening_strict_input_eq (κ := κ) (ℓ := ℓ) b (ϑ := ϑ) h_rate]
    exact RingSwitch.perfectCompleteness κ K β b (ϑ := ϑ) h_rate h_dim
  · exact BinaryBasefold.Interaction.nativeEvaluationReduction_perfectCompleteness
      𝔽₂ b γ (Equiv.refl (MultilinearPoly L ℓ')) claim (ϑ := ϑ) (h_rate := h_rate)

/-- Round-by-round knowledge soundness transfers with the same error at each challenge. -/
theorem rbrKnowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).rbrKnowledgeSoundnessUsing
      (fun stmt w => (stmt, w) ∈ inputRelation κ K β b (ϑ := ϑ) h_rate h_dim)
      (fun _ _ out w => (out, w) ∈ acceptRejectOracleRel)
      (Binius.Interaction.draw (pSpec := FRIBinius.RingSwitch.pSpec κ K β b (ϑ := ϑ) h_rate γ))
      (Binius.Interaction.nodeError (FRIBinius.RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ)) :=
  Binius.Interaction.rbrKnowledgeSoundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.RingSwitch.fullVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary knowledge soundness at the sum of the original challenge errors. -/
theorem knowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).nonAdaptiveKnowledgeSoundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel
      (Interactive.Legacy.knowledgeOutputDecoderOn (protocol κ K β b (ϑ := ϑ) h_rate γ))
      (↑(∑ j, FRIBinius.RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.RingSwitch.fullVerifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary soundness for the input language at the same challenge-error sum. -/
theorem soundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).nonAdaptiveSoundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim).language acceptRejectOracleRel.language
      (↑(∑ j, FRIBinius.RingSwitch.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.soundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.RingSwitch.fullVerifier_soundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

end Binius.FRIBinius.Interaction.Modular
