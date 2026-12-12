/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Security.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Relations
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.Relations

/-!
# Completeness of the Binius64 ring-switching head

On an exact input, every verifier challenge leads to the claimed product sum and
the same input oracle, ready for the Binius64 opening.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Encoding Interactive _root_.Interaction OracleComp OracleSpec
open Binius.Binius64.Interaction (productClaimRelation)
open PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped BigOperators ENNReal

private def rowNode (columns : RingSwitch.BasisIndex → Ghash) :
    ChallengeNode oracleRoles headProtocol :=
  ⟨.inr ⟨columns, .inl ⟨⟩⟩, rfl⟩

private def batchNode (columns : RingSwitch.BasisIndex → Ghash) :
    ChallengeNode oracleRoles headProtocol :=
  ⟨.inr ⟨columns, .inr ⟨⟨⟩, .inl ⟨⟩⟩⟩, rfl⟩

private abbrev Claim (config : Fri.Config) :=
  OracleVerifier.Output (Opening.Statement Ghash config.challengeCount)
    (Interaction.inputOracle Ghash config)

private abbrev HeadOutcome (config : Fri.Config) :=
  Outcome oracleRoles headProtocol (fun _ => Claim config × PackedWitness config) (Claim config)

private def headStrategy {m : Type → Type} [Pure m] {α : Type}
    (columns : RingSwitch.BasisIndex → Ghash) (output : (Fin 7 → Ghash) → α) :
    Focal oracleRoles m headProtocol (fun _ => α) :=
  pure ⟨columns, pure fun row => pure fun _ => pure (output row)⟩

private theorem simulate_headStrategy {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (impl : QueryImpl unifSpec m) (columns : RingSwitch.BasisIndex → Ghash)
    (output : (Fin 7 → Ghash) → α) :
    Generic.ProverStrategy.simulate impl (headStrategy columns output) =
      headStrategy columns output := by
  simp only [headStrategy, headProtocol, OracleProtocolSpec.message, OracleProtocolSpec.challenge,
    OracleProtocolSpec.done, Generic.ProverStrategy.simulate,
    simulateQ_pure, LawfulApplicative.map_pure, owner, oracleRoles, Choice.map]
  erw [simulateQ_pure, LawfulApplicative.map_pure]
  congr 3
  funext row
  erw [simulateQ_pure, LawfulApplicative.map_pure]
  congr 1

private theorem run_headStrategy {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (columns : RingSwitch.BasisIndex → Ghash) (output : (Fin 7 → Ghash) → α)
    (draw : (node : ChallengeNode oracleRoles headProtocol) →
      m (challengeSpec oracleRoles headProtocol node))
    (k : ((_ : OracleTranscript headProtocol) × α × Unit) → m β) :
    (run headProtocol (headStrategy columns output) (sampler oracleRoles headProtocol draw) >>= k) =
    (do
      let row ← draw (rowNode columns)
      let μ ← draw (batchNode columns)
      k ⟨⟨columns, row, μ, ⟨⟩⟩, output row, ()⟩) := by
  unfold headStrategy
  erw [run_sampler_sender (roles := oracleRoles) rfl]
  change (pure (⟨columns, pure fun row => pure fun _ => pure (output row)⟩ :
    (c : RingSwitch.BasisIndex → Ghash) × m ((Fin 7 → Ghash) → m (Ghash → m α))) >>= _) = _
  erw [LawfulMonad.pure_bind]
  erw [run_sampler_receiver (roles := oracleRoles) rfl]
  change (pure (fun row : Fin 7 → Ghash => pure fun _ : Ghash => pure (output row)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun row => ?_
  erw [run_sampler_receiver (roles := oracleRoles) rfl]
  change (pure (fun _ : Ghash => pure (output row)) >>= _) = _
  erw [LawfulMonad.pure_bind]
  refine bind_congr fun μ => ?_
  erw [run_pure]
  erw [LawfulMonad.pure_bind, LawfulMonad.pure_bind, LawfulMonad.pure_bind]
  rfl

/-- The honest head sends the columns, draws the two challenges, and outputs the claim and
unchanged oracle to both parties. -/
private theorem head_runOutcome (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s)
    (input : (Interaction.inputOracle Ghash config).Data) (witness : PackedWitness config)
    (hCompat : SingleOracle.compatible stmt config = true)
    (hValue : stmt.value = sourceEvaluation config stmt witness) :
    (head config s).runOutcome stmt input witness = (do
      let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
        stmt.surplusPoint witness
      let row ← (unifSpec + challengeSpec oracleRoles headProtocol).query (.inr (rowNode columns))
      let μ ← (unifSpec + challengeSpec oracleRoles headProtocol).query (.inr (batchNode columns))
      let claim := stmt.productClaim (RingSwitch.batchColumns columns row) row
      pure ⟨⟨columns, row, μ, ⟨⟩⟩, ((claim, input), witness), some (claim, input)⟩) := by
  let columns := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
    stmt.surplusPoint witness
  let output := fun row =>
    ((stmt.productClaim (RingSwitch.batchColumns columns row) row, input), witness)
  rw [OracleReduction.runOutcome, OracleVerifier.run_eq]
  change (run headProtocol (Generic.ProverStrategy.simulate _ (headStrategy columns output))
    (sampler oracleRoles headProtocol _) >>= fun r => _) = _
  rw [simulate_headStrategy]
  erw [run_headStrategy columns output]
  refine bind_congr fun row => ?_
  refine bind_congr fun μ => ?_
  change (Fin 7 → Ghash) at row
  change Ghash at μ
  have hVerify := headVerifier_verify_honest config stmt witness input row μ hCompat hValue
  dsimp only at hVerify
  change (pure ⟨_, _, Option.map (fun t => (t, input))
    ((headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ()))⟩ :
    OracleComp (unifSpec + challengeSpec oracleRoles headProtocol) (HeadOutcome config)) = _
  dsimp only [output, columns]
  erw [hVerify, RingSwitch.batchColumns_honestColumns]
  rfl

/-- The native head is perfectly complete for every challenge implementation, including the
uniform sampler of the composed Binius64 proof. -/
theorem head_perfectCompleteness (config : Fri.Config) (s : ℕ)
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles headProtocol)) :
    (head config s).completeness oracle (exactEncodingRelation config s)
      (productClaimRelation config) 0 := by
  let : MeasurableSpace (HeadOutcome config) := ⊤
  rintro ⟨stmt, input⟩ witness ⟨hCompat, hValue, _, hEncoding⟩
  change 1 - 0 ≤ 𝒟[oracle.experiment ((head config s).runOutcome stmt input witness)] _
  rw [head_runOutcome config stmt input witness hCompat hValue]
  rw [← prEvent_eq_evalDist_of_discrete, prEvent_eq_one_of_forall_mem_support]
  · simp
  · intro obs hobs
    have hobs := StatefulOracle.support_experiment_subset _ _ hobs
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hobs
    obtain ⟨row, _, μ, _, rfl⟩ := hobs
    refine OutputJudgement.ofPair_honest_iff.mpr ⟨_, rfl, rfl, ?_⟩
    have hParams := hCompat
    simp only [SingleOracle.compatible, Bool.and_eq_true] at hParams
    refine ⟨hParams.1.1.1.1, of_decide_eq_true hParams.1.1.1.2,
      of_decide_eq_true hParams.1.1.2, ?_, hEncoding⟩
    exact RingSwitch.batchColumns_honestColumns _ _ _ _ _

end Binius.Binius64.RingSwitchInteraction
