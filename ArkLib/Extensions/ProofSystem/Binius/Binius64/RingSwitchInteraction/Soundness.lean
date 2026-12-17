/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.Interactive.Security.Implications.KnowledgeToSoundness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Soundness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.Relations
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
import ArkLib.Interactive.Security.RoundByRound.KnowledgeTree
import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.HeadSoundness

/-!
# Soundness of the Binius64 single-oracle opening

The input oracle determines at most one packed witness. Thus the bad transition at
the row challenge can only match the product sum of this fixed witness. The later
relation-batching challenge does not affect the claim or the witness.
The opening then checks the product-sum claim against the same input oracle.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Encoding Interactive _root_.Interaction OracleComp OracleSpec
open Binius.Binius64.Interaction (productClaimProximity)
open PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped BigOperators Binius.Binius64 NNReal ENNReal

attribute [local instance] sampleableGhash

/-- Only the row challenge contributes error to the ring-switching head. -/
noncomputable def headError (node : ChallengeNode oracleRoles headProtocol) : ℝ≥0∞ :=
  match node with
  | ⟨.inr ⟨_, .inl _⟩, _⟩ => ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0)
  | _ => 0

private def goodAfterRow (config : Fri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash)
    (row : Fin 7 → Ghash) (witness : PackedWitness config) : Prop :=
  SingleOracle.compatible claim.1 config = true ∧ oracleCompatible config claim.2 witness ∧
    RingSwitch.headVerify claim.1.packingPoint claim.1.value columns row =
      some (∑ y, witness y * RingSwitch.multiplierTable claim.1.packedLength claim.1.packedPoint
        claim.1.surplusPoint row y)

private theorem badRows_bound (config : Fri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[∃ w,
      (claim, w) ∉ proximityRelation config s ∧ goodAfterRow config claim columns row w] ≤
      ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  by_cases hExists : ∃ w, oracleCompatible config claim.2 w
  · obtain ⟨w₀, h₀⟩ := hExists
    by_cases hClaim : claim.1.value = sourceEvaluation config claim.1 w₀
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · intro row
        rintro ⟨w, hBad, hShape, hOracle, _⟩
        have hw := oracleCompatible_witness_unique config h₀ hOracle
        exact hBad ⟨hShape, hw ▸ hClaim, hOracle⟩
    · refine (prEvent_mono _ _ _ ?_).trans
        (pr_head_target_collision_le config claim.1 w₀ claim.2 columns (fun _ => 0) hClaim)
      rintro row ⟨w, _, hShape, hOracle, hTarget⟩
      obtain rfl := oracleCompatible_witness_unique config hOracle h₀
      rw [headVerifier_verifyWith]
      simp [hShape, hTarget, SingleOracle.Statement.productClaim]
  · rw [prEvent_eq_zero_of_forall_not]
    · exact zero_le
    · intro row
      rintro ⟨w, _, _, hOracle, _⟩
      exact hExists ⟨w, hOracle⟩

private theorem validAcceptance_goodAfterRow (config : Fri.Config) {s : ℕ}
    (claim : SourceClaim config s) (columns : RingSwitch.BasisIndex → Ghash)
    (row : Fin 7 → Ghash) (μ : Ghash) (witness : PackedWitness config)
    (h : (headVerifier config s).validAcceptance claim ⟨columns, row, μ, ⟨⟩⟩
      {out | productClaimProximity config out witness}) :
    goodAfterRow config claim columns row witness := by
  obtain ⟨out, hVerify, hOut⟩ := (OracleVerifier.validAcceptance_iff_verifyWith _ _ _ _).mp h
  change (headVerifier config s).verifyWith claim.1 ⟨columns, row, μ, ⟨⟩⟩ (claim.2, ()) =
    some out at hVerify
  change productClaimProximity config (out, ((headVerifier config s).outputMap claim.1
    ⟨columns, row, μ, ⟨⟩⟩).f (claim.2, ())) witness at hOut
  rw [headVerifier_output_input] at hOut
  rw [headVerifier_verifyWith] at hVerify
  by_cases hShape : SingleOracle.compatible claim.1 config = true
  · simp only [hShape, ite_true, Option.map_eq_some_iff] at hVerify
    obtain ⟨target, hTarget, rfl⟩ := hVerify
    obtain ⟨hSum, hOracle⟩ := hOut
    change target = ∑ y, witness y * RingSwitch.multiplierTable claim.1.packedLength
      claim.1.packedPoint claim.1.surplusPoint row y at hSum
    exact ⟨hShape, hOracle, hTarget.trans (congrArg some hSum)⟩
  · simp [hShape] at hVerify

private noncomputable def headCert (config : Fri.Config) {s : ℕ} (claim : SourceClaim config s) :
    RBRKnowledgeCert oracleRoles headProtocol (PackedWitness config)
      (fun w => (claim, w) ∈ proximityRelation config s) (fun _ => PackedWitness config)
      (fun tr w => (headVerifier config s).validAcceptance claim tr
        {out | productClaimProximity config out w}) headUniformDraw headError := by
  apply RBRKnowledgeCert.ofTree
  change RBRKnowledgeTree oracleRoles
    (OracleProtocolSpec.message (RingSwitch.BasisIndex → Ghash) fun _ =>
      OracleProtocolSpec.challenge (Fin 7 → Ghash) (OracleProtocolSpec.challenge Ghash .done))
    _ _ _ _ _ _
  refine .messageKeep fun columns => ?_
  refine .oracleChallenge (fun _ => PackedWitness config)
    (goodAfterRow config claim columns) (fun _ => id) ?_ fun row => ?_
  · exact badRows_bound config claim columns
  · refine .oracleChallenge (fun _ => PackedWitness config)
      (fun _ => goodAfterRow config claim columns row) (fun _ => id) ?_ ?_
    · rw [prEvent_eq_zero_of_forall_not]
      · exact zero_le
      · exact fun _ ⟨_, hn, hg⟩ => hn hg
    · exact fun μ => .done id fun w => validAcceptance_goodAfterRow config claim columns row μ w

/-- The head reduces a source evaluation claim to a product-sum claim with the same witness
and input oracle, with error `7 / 2^128` at the row challenge and zero elsewhere. -/
theorem head_rbrKnowledgeSoundness (config : Fri.Config) (s : ℕ) :
    (headVerifier config s).rbrKnowledgeSoundnessUsing
      (fun claim w => (claim, w) ∈ proximityRelation config s)
      (fun _ _ => productClaimProximity config) headUniformDraw headError :=
  RBRKnowledgeCert.oracleVerifier_rbrKnowledgeSoundnessUsing _ _ _ _ _ (headCert config)

private def headAccepts (config : Fri.Config) (s : ℕ) : (headVerifier config s).Accepts where
  out stmt v _ := stmt.productClaim (RingSwitch.batchColumns v.1 v.2.1) v.2.1
  outQ stmt v := pure (stmt.productClaim (RingSwitch.batchColumns v.1 v.2.1) v.2.1)
  simulateQ_outQ := by intros; rfl
  accepted := by
    rintro stmt ⟨columns, row, μ, ⟨⟩⟩ ⟨input, ⟨⟩⟩ out h
    rw [headVerifier_verifyWith] at h
    by_cases hShape : SingleOracle.compatible stmt config = true
    · by_cases hReadback : stmt.value = RingSwitch.reconstruct stmt.packingPoint columns
      · simpa [hShape, RingSwitch.headVerify, hReadback] using h.symm
      · simp [hShape, RingSwitch.headVerify, hReadback] at h
    · simp [hShape] at h

/-- The head errors followed by the opening's local errors. -/
noncomputable def rbrError (config : Fri.Config)
    (openingError : ChallengeNode oracleRoles (Interaction.protocol Ghash config) → ℝ≥0∞) :
    ChallengeNode oracleRoles (protocol config) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles headProtocol
    (fun _ => Interaction.protocol Ghash config) headError (fun _ => openingError)

/-- A round-by-round knowledge soundness theorem for the native opening yields one for the
composed verifier, with the two components' challenge draws and local errors unchanged. -/
theorem rbrKnowledgeSoundness_of_opening (config : Fri.Config) (s : ℕ)
    (openingError : ChallengeNode oracleRoles (Interaction.protocol Ghash config) → ℝ≥0∞)
    (hOpening : (Interaction.verifier config gaoMateerTwiddle).rbrKnowledgeSoundnessUsing
      (productClaimProximity config) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (Interaction.uniformDraw Ghash config) openingError) :
    (oracleProof config s).verifier.rbrKnowledgeSoundnessUsing
      (fun claim w => (claim, w) ∈ proximityRelation config s) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (uniformDraw config) (rbrError config openingError) := by
  obtain ⟨compatible, hverifier⟩ := oracleProof_verifier_eq_append config s
  rw [hverifier, uniformDraw_eq]
  exact OracleVerifier.rbrKnowledgeSoundnessUsing_append
    (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True) _ _ compatible (headAccepts config s)
    (fun _ _ => id) (fun _ _ _ _ => ()) (head_rbrKnowledgeSoundness config s)
    (fun _ => by rw [Interaction.oracleProof_verifier]; exact hOpening)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)

/-- The composed native verifier is round-by-round knowledge sound for a source
evaluation with an input oracle within the witness encoding's unique-decoding radius. -/
theorem oracleProof_rbrKnowledgeSoundness (config : Fri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.isValid = true) (hDomain : config.logLength < 128) :
    (oracleProof config s).verifier.rbrKnowledgeSoundnessUsing
      (fun claim w => (claim, w) ∈ proximityRelation config s) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (uniformDraw config)
      (rbrError config (Interaction.openingRbrError config)) :=
  rbrKnowledgeSoundness_of_opening config s _ (Interaction.rbrKnowledgeSoundness config
    hValid hDomain)

/-- With fresh challenges, the composed verifier accepts a false source claim with probability
at most the supremum of the summed local errors along a protocol path. -/
theorem oracleProof_soundness (config : Fri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.isValid = true) (hDomain : config.logLength < 128) :
    (oracleProof config s).verifier.nonAdaptiveSoundness (.ofStateless (uniformDraw config))
      { claim | ∃ w, (claim, w) ∈ proximityRelation config s } Set.univ
      (⨆ path : Path (protocol config),
        ∑ node ∈ challengeNodesOn oracleRoles (protocol config) path,
          rbrError config (Interaction.openingRbrError config) node) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit
    (oracleProof_rbrKnowledgeSoundness config s hValid hDomain)

end Binius.Binius64.RingSwitchInteraction
