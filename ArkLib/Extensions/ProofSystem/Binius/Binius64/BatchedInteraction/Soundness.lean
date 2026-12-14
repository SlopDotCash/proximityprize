/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedInteraction.SuffixSoundness
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness

/-!
# Round-by-round knowledge soundness of the Binius64 batched opening

The prefix batches evaluation claims and, in masked openings, samples the mask challenge.
The suffix performs sumcheck and FRI on the resulting claim.
-/

@[expose] public section

namespace Binius.Binius64.BatchedInteraction

open BatchedOpening
open Fri.Batch (Config)
open Interactive _root_.Interaction OracleComp OracleSpec
open scoped ENNReal

attribute [local instance] sampleableGhash

/-- Per-challenge errors on the native batched opening, with a cap on the claim count. -/
noncomputable def batchedRbrError (config : Config) (cap : ℕ) :
    ChallengeNode oracleRoles (protocol Ghash config) → ℝ≥0∞ :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (headProtocol Ghash (isMasked config))
    (fun _ => Interaction.protocolOf Ghash (suffixSchedule config))
    (batchedHeadError config cap (isMasked config)) (fun _ => batchedSuffixError config)

/-- Round-by-round knowledge soundness for the actual batched verifier and its typed
oracle messages. The input relation requires the proximity and evaluation conditions
for all claim lists of length at most `cap`. -/
theorem rbrKnowledgeSoundness (config : Config) [NeZero config.toFri.logInvRate]
    (hDomain : config.toFri.logLength < 128)
    (hProfile : BatchedOpening.hasOpeningProfile config = true) (cap : ℕ) :
    (oracleProof (F := Ghash) config gaoMateerTwiddle).verifier.rbrKnowledgeSoundnessOfNodes
      (proximityRelationWithinCap config hDomain cap) (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) (uniformDraw Ghash config)
      (batchedRbrError config cap) := by
  have hValid : config.toFri.isValid = true := by
    simp only [hasOpeningProfile, Config.isValid, Bool.and_eq_true] at hProfile
    exact hProfile.1.1.1.2
  rw [oracleProof_verifier]
  unfold verifier uniformDraw batchedRbrError
  exact OracleVerifier.rbrKnowledgeSoundnessOfNodes_append
    (W := fun _ _ => Unit) (relOut := fun _ _ _ _ => True) _ _ _ (headAccepts config)
    (fun _ _ => id) (fun _ _ _ _ => ())
    (batchedHead_rbrKnowledgeSoundness sampleableGhash config hDomain hProfile cap)
    (fun _ => suffix_rbrKnowledgeSoundness config hValid hDomain hProfile)
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ => trivial)

end Binius.Binius64.BatchedInteraction
