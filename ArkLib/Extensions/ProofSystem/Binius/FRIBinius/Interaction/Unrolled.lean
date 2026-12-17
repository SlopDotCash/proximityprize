/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Sampling
public import ArkLib.Extensions.ProofSystem.Binius.BinaryBasefold.Interaction
public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitch
public import ArkLib.ProofSystem.Binius.FRIBinius.Unrolled.General

/-!
# Unrolled FRI-Binius in the Interactive framework

The native Interactive reduction composes the tensor batching head with the Binary Basefold
opening at the ring-switching multiplier. One sumcheck serves both folding and ring switching.
-/

@[expose] public section

noncomputable section

namespace Binius.FRIBinius.Interaction.Unrolled

open Module OracleComp OracleSpec ProtocolSpec RingSwitching.Packing Sumcheck.Structured
open scoped NNReal ENNReal Binius.FRIBinius

variable (κ : ℕ) {L : Type} [Field L] [Fintype L] [DecidableEq L] [SampleableType L]
  (K : Type) [Field K] [Algebra K L] (β : Basis (Fin (2 ^ κ)) K L)
  {𝔽₂ : Type} [Field 𝔽₂] [Fintype 𝔽₂] [Fact (Fintype.card 𝔽₂ = 2)]
  [Algebra 𝔽₂ L] [DecidableEq 𝔽₂] {r : ℕ} [NeZero r]
  (b : Basis (Fin r) 𝔽₂ L) [Fact (b 0 = 1)]
  {ℓ ℓ' R ϑ : ℕ} [NeZero ℓ'] [NeZero R] [NeZero ϑ] [Fact (ϑ ∣ ℓ')]
  (h_rate : ℓ' + R < r) (h_dim : ℓ = ℓ' + κ)

/-- The Interactive tree for the tensor batching head and multiplier-parametrized opening. -/
abbrev protocol (γ : ℕ) := Interactive.Legacy.oracleProtocol
  (FRIBinius.Unrolled.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- The source evaluation claim and proximity of the first oracle to the packed encoding. -/
abbrev inputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (binaryBasefoldInput L b ℓ' R ϑ h_rate)

/-- The same evaluation claim with an exact first-oracle encoding. -/
abbrev strictInputRelation := TensorPrefix.relIn (biniusProfile κ L K β) h_dim
  (binaryBasefoldInput L b ℓ' R ϑ h_rate).strictView

local notation "profile" => biniusProfile κ L K β
local notation "headSpec" => TensorPrefix.headPSpec profile
local notation "tailSpec" γ =>
  ((!p[] : ProtocolSpec 0) ++ₚ BinaryBasefold.fullPSpec 𝔽₂ b γ
    (ϑ := ϑ) (h_ℓ_add_R_rate := h_rate))
local notation "nativeHead" => RingSwitch.headReduction κ K β b (ϑ := ϑ) h_rate h_dim
local notation "multiplier" => TensorPrefix.multiplier profile h_dim
local notation "toClaim" => ProductSumcheck.Statement.claim (m := ℓ')
local notation "nativeTail" γ =>
  BinaryBasefold.Interaction.nativeProductReduction 𝔽₂ b γ (Equiv.refl (MultilinearPoly L ℓ'))
    multiplier toClaim (ϑ := ϑ) (h_rate := h_rate)

/-- Compose the native batching head and the native product-claim opening. -/
def reduction (γ : ℕ) :=
  Binius.Interaction.appendAcceptRejectCast
    (Binius.Interaction.oracleProtocol_append headSpec (tailSpec γ)).symm nativeHead (nativeTail γ)

/-- The unrolled verifier on the Interactive oracle tree. -/
abbrev verifier (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).verifier

/-- The honest unrolled prover on the same oracle tree. -/
abbrev prover (γ : ℕ) := (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).prover

/-- The unchanged challenge sampler of the unrolled protocol. -/
abbrev challengeOracle (γ : ℕ) := Binius.Interaction.challengeOracle
  (pSpec := FRIBinius.Unrolled.pSpec κ K β b (ϑ := ϑ) h_rate γ)

/-- The native and legacy unrolled verifiers agree on every oracle and transcript. -/
theorem verifier_agrees (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).Agrees
      (Interactive.Legacy.embedOracleVerifier (Oₛₒ := fun i : Empty => nomatch i)
        (FRIBinius.Unrolled.fullVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ)) := by
  unfold verifier reduction
  erw [Binius.Interaction.appendAcceptRejectCast_verifier]
  refine Binius.Interaction.appendVerifier_agrees headSpec (tailSpec γ)
    (outputInterface := fun i : Empty => nomatch i)
    (TensorPrefix.headVerifier profile h_dim (binaryBasefoldInput L b ℓ' R ϑ h_rate))
    (FRIBinius.Unrolled.tailVerifier κ K β b (ϑ := ϑ) h_rate h_dim γ) _ _ ?_ ?_ _
  · exact RingSwitch.headVerifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim
  · rw [BinaryBasefold.Interaction.nativeProductReduction_verifier]
    exact BinaryBasefold.Interaction.nativeProductVerifier_agrees 𝔽₂ b γ multiplier toClaim
      (ϑ := ϑ) (h_rate := h_rate)

/-- Perfect completeness composes across the strict product-claim relation. -/
theorem perfectCompleteness (γ : ℕ) :
    (reduction κ K β b (ϑ := ϑ) h_rate h_dim γ).completeness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (strictInputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel 0 := by
  unfold reduction Binius.Interaction.appendAcceptRejectCast challengeOracle
  rw [show Binius.Interaction.challengeOracle
      (pSpec := FRIBinius.Unrolled.pSpec κ K β b (ϑ := ϑ) h_rate γ) =
      StatefulOracle.ofStateless (Binius.Interaction.appendDrawCast
        (Binius.Interaction.oracleProtocol_append headSpec (tailSpec γ)).symm
        Binius.Interaction.draw Binius.Interaction.draw) from
    (congrArg StatefulOracle.ofStateless
      (Binius.Interaction.appendDrawCast_eq headSpec (tailSpec γ))).symm]
  apply Binius.Interaction.appendConstCast_perfectCompleteness
    (mid := BinaryBasefold.ProductClaim.strictInputRelation 𝔽₂ b multiplier toClaim
      (Equiv.refl (MultilinearPoly L ℓ')) (ϑ := ϑ) (h_rate := h_rate))
  · erw [← FRIBinius.Unrolled.headRelOut_strictView_eq κ K β b (ϑ := ϑ) h_rate h_dim]
    exact RingSwitch.headPerfectCompleteness κ K β b (ϑ := ϑ) h_rate h_dim
  · exact BinaryBasefold.Interaction.nativeProductReduction_perfectCompleteness
      𝔽₂ b γ (Equiv.refl (MultilinearPoly L ℓ')) multiplier toClaim
      (ϑ := ϑ) (h_rate := h_rate)

/-- Round-by-round knowledge soundness transfers with the same error at each challenge. -/
theorem rbrKnowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).rbrKnowledgeSoundnessUsing
      (fun stmt w => (stmt, w) ∈ inputRelation κ K β b (ϑ := ϑ) h_rate h_dim)
      (fun _ _ out w => (out, w) ∈ acceptRejectOracleRel)
      (Binius.Interaction.draw (pSpec := FRIBinius.Unrolled.pSpec κ K β b (ϑ := ϑ) h_rate γ))
      (Binius.Interaction.nodeError
        (FRIBinius.Unrolled.fullError κ K β b (ϑ := ϑ) h_rate γ)) :=
  Binius.Interaction.rbrKnowledgeSoundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.Unrolled.fullVerifier_rbrKnowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary knowledge soundness at the sum of the original challenge errors. -/
theorem knowledgeSoundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).nonAdaptiveKnowledgeSoundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim) acceptRejectOracleRel
      (Interactive.Legacy.knowledgeOutputDecoderOn (protocol κ K β b (ϑ := ϑ) h_rate γ))
      (↑(∑ j, FRIBinius.Unrolled.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.knowledgeSoundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.Unrolled.fullVerifier_knowledgeSoundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

/-- Ordinary soundness for the input language at the same challenge-error sum. -/
theorem soundness (γ : ℕ) :
    (verifier κ K β b (ϑ := ϑ) h_rate h_dim γ).nonAdaptiveSoundness
      (challengeOracle κ K β b (ϑ := ϑ) h_rate γ)
      (inputRelation κ K β b (ϑ := ϑ) h_rate h_dim).language acceptRejectOracleRel.language
      (↑(∑ j, FRIBinius.Unrolled.fullError κ K β b (ϑ := ϑ) h_rate γ j) : ℝ≥0∞) :=
  Binius.Interaction.soundnessOfAgreement
    (outputInterface := fun i : Empty => nomatch i)
    (verifier_agrees κ K β b (ϑ := ϑ) h_rate h_dim γ)
    (FRIBinius.Unrolled.fullVerifier_soundness κ K β b (ϑ := ϑ) h_rate h_dim γ
      Binius.Interaction.ambient.init Binius.Interaction.ambient.impl)

end Binius.FRIBinius.Interaction.Unrolled
