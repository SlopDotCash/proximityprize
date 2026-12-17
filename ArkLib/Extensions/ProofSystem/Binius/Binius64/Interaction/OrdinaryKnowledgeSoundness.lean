/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.Interactive.Security.Implications.RoundByRoundKnowledge
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Soundness

/-!
# Straight-line knowledge soundness of the Binius64 product-sum opening
-/

@[expose] public section

namespace Binius.Binius64.Interaction

open Interactive _root_.Interaction OracleSpec PFunctor FreeM _root_.Interaction.TwoParty.Lens
open scoped Binius.Binius64 ENNReal

attribute [local instance] sampleableGhash

/-- With fresh challenges, the native product-sum opening admits a classical straight-line
extractor for the proximity input relation. The bound is the sum of errors along a worst-case
protocol path. -/
theorem nonAdaptiveKnowledgeSoundness (config : Fri.Config) [NeZero config.logInvRate]
    (hValid : config.isValid = true) (hDomain : config.logLength < 128)
    {ProverOut : OracleTranscript (protocol Ghash config) → Type} :
    (verifier config gaoMateerTwiddle).nonAdaptiveKnowledgeSoundness
      (.ofStateless (uniformDraw Ghash config)) {z | productClaimProximity config z.1 z.2}
      Set.univ (OracleVerifier.acceptanceDecoder (ProverOut := ProverOut))
      (⨆ path : Path (protocol Ghash config), ∑ node ∈
        challengeNodesOn oracleRoles (protocol Ghash config) path, openingRbrError config node) :=
  OracleVerifier.nonAdaptiveKnowledgeSoundness_of_rbrKnowledgeSoundnessUsing
    (rbrKnowledgeSoundness config hValid hDomain)

end Binius.Binius64.Interaction
