/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.Interactive.Security.Implications.RoundByRoundKnowledge
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.Soundness
import ArkLib.Extensions.Interactive.Security.Implications.KnowledgeToSoundness
import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.Schedule
import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.ErrorAccounting

/-!
# Ordinary security of the Binius64 batched opening

All paths pay the same sum of local errors. Relation batching uses the bound for
the specified claim-count cap. Only the masked profile pays for a mask challenge,
and the suffix pays for the sumcheck challenges and the final query tuple.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open Fri.Batch (Config)
open BatchedOpening (hasOpeningProfile sumcheckChallengeCount)
open Interactive _root_.Interaction OracleComp OracleSpec
open PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped BigOperators ENNReal

private theorem sum_batchedHeadError (config : Config) (cap : ℕ) (masked : Bool)
    (path : Path (headProtocol Ghash masked)) :
    ∑ node ∈ challengeNodesOn oracleRoles (headProtocol Ghash masked) path,
      batchedHeadError config cap masked node =
        ((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash +
          if masked then maskHeadError config else 0 := by
  cases masked with
  | false =>
    obtain ⟨⟨⟩, rest⟩ := path
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
    simp only [batchedHeadError, OracleProtocolSpec.done, challengeNodesOn_pure,
      Finset.sum_empty, Bool.false_eq_true, ite_false, add_zero]
  | true =>
    obtain ⟨⟨⟩, maskClaim, ⟨⟩, rest⟩ := path
    erw [sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl,
      sum_challengeNodesOn_sender (roles := oracleRoles) (a := .message Ghash) rfl,
      sum_challengeNodesOn_receiver (roles := oracleRoles) (a := .challenge Ghash) rfl]
    simp only [batchedHeadError, OracleProtocolSpec.done, challengeNodesOn_pure,
      Finset.sum_empty, ite_true, add_zero]

private theorem sum_batchedSuffixError (config : Config)
    (hProfile : hasOpeningProfile config = true)
    (path : Path (Interaction.protocolOf Ghash (suffixSchedule config))) :
    ∑ node ∈ challengeNodesOn oracleRoles _ path, batchedSuffixError config node =
      sumcheckChallengeCount config • Interaction.openingFieldError config.toFri +
        config.toFri.queryError := by
  unfold batchedSuffixError
  generalize hMoves : suffixSchedule config = moves at path ⊢
  rw [suffixSchedule_eq_preQuerySuffixSchedule] at hMoves
  subst moves
  rw [Interaction.sum_suffixErrors config.toFri _ _ _
    (not_query_in_preQuerySuffixSchedule config), preQuerySuffix_fieldCount config hProfile]

/-- The ordinary error pays for relation batching, the optional mask draw, each
sumcheck challenge in the suffix, and the final query tuple. -/
noncomputable def ordinaryError (config : Config) (cap : ℕ) : ℝ≥0∞ :=
  (((cap - 1 : ℕ) : ℝ≥0∞) / Fintype.card Ghash +
    (if isMasked config then maskHeadError config else 0)) +
    (sumcheckChallengeCount config * Interaction.openingFieldError config.toFri +
      config.toFri.queryError)

/-- Every path pays the same sum of the native verifier's local errors. -/
theorem sum_batchedRbrError (config : Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true)
    (path : Path (protocol Ghash config)) :
    ∑ node ∈ challengeNodesOn oracleRoles (protocol Ghash config) path,
      batchedRbrError config cap node =
        ordinaryError config cap := by
  unfold protocol at path ⊢
  unfold batchedRbrError ordinaryError
  erw [Interactive.sum_challengeNodesOn_combineDraw, sum_batchedHeadError,
    sum_batchedSuffixError config hProfile, nsmul_eq_mul]

private def zeroHeadPath : (masked : Bool) → Path (headProtocol Ghash masked)
  | false => ⟨(), ⟨⟩⟩
  | true => ⟨(), (0 : Ghash), (), ⟨⟩⟩

/-- The path supremum in the ordinary security theorems is the sum for any single path. -/
theorem iSup_sum_batchedRbrError (config : Config) (cap : ℕ)
    (hProfile : hasOpeningProfile config = true) :
    (⨆ path : Path (protocol Ghash config),
      ∑ node ∈ challengeNodesOn oracleRoles (protocol Ghash config) path,
        batchedRbrError config cap node) =
      ordinaryError config cap := by
  let : Nonempty (Path (protocol Ghash config)) :=
    ⟨Path.append (headProtocol Ghash (isMasked config))
      (fun _ => Interaction.protocolOf Ghash (suffixSchedule config))
      (zeroHeadPath (isMasked config)) (Interaction.zeroPath Ghash (suffixSchedule config))⟩
  simp_rw [sum_batchedRbrError config cap hProfile]
  exact ciSup_const

local instance : SampleableType Ghash := sampleableGhash

/-- Under fresh challenges, the error bounds acceptance of false inputs with at
most `cap` public relations. The theorem makes no claim for larger lists. -/
theorem oracleProof_soundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (cap : ℕ) :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.nonAdaptiveSoundness
      (.ofStateless (uniformDraw Ghash config))
      {claim | ∃ w, proximityRelationWithinCap config hDomain cap claim w} Set.univ
      (ordinaryError config cap) := by
  rw [← iSup_sum_batchedRbrError config cap hProfile]
  exact OracleVerifier.nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit
    (rbrKnowledgeSoundness config hDomain hProfile cap)

/-- Under fresh challenges, the verifier admits a classical straight-line extractor
for the proximity relation on inputs with at most `cap` public relations. Its error is
the same sum of local errors as in ordinary soundness. -/
theorem oracleProof_classicalKnowledgeSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (hProfile : hasOpeningProfile config = true) (cap : ℕ)
    {ProverOut : OracleTranscript (protocol Ghash config) → Type} :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.nonAdaptiveKnowledgeSoundness
      (.ofStateless (uniformDraw Ghash config))
      {pair | proximityRelationWithinCap config hDomain cap pair.1 pair.2}
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (ordinaryError config cap) := by
  rw [← iSup_sum_batchedRbrError config cap hProfile]
  exact OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing
    (rbrKnowledgeSoundness config hDomain hProfile cap)

end Binius.Binius64.BatchedInteraction
