/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.Interactive.Security.Implications.RoundByRoundKnowledge
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.OrdinarySoundness

/-!
# Straight-line knowledge soundness of the Binius64 single-oracle opening
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Interactive

/-- With fresh challenges, the composed single-oracle opening admits a classical straight-line
extractor for the source evaluation and proximity relation. The extractor's error is bounded
by the same row, field, and query contributions as ordinary soundness. -/
theorem oracleProof_classicalKnowledgeSoundness (config : Fri.Config) (s : ℕ)
    [NeZero config.logInvRate] (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    {ProverOut : OracleTranscript (protocol config) → Type} :
    (oracleProof config s).verifier.nonAdaptiveKnowledgeSoundness
      (.ofStateless (uniformDraw config)) (proximityRelation config s)
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (ordinaryError config) := by
  rw [← iSup_sum_rbrError]
  exact OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing
    (oracleProof_rbrKnowledgeSoundness config s hValid hDomain)

end Binius.Binius64.RingSwitchInteraction
