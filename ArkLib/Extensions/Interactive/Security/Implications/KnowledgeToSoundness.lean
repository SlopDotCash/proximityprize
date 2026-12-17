/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.RoundByRound.KnowledgeSoundness

/-!
# Soundness from round-by-round knowledge soundness

Declare a state true if it has a witness satisfying the knowledge-state predicate.
When this state changes from false to true at a challenge, any witness for the new
state certifies a bad challenge for knowledge soundness. The node error is unchanged.
-/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe u

/-- Existentially quantifying input, intermediate and output witnesses turns node-indexed
round-by-round knowledge soundness into round-by-round soundness with the same errors. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing
    {P : PFunctor.{u, 0}} (roles : PFunctor.Lens P rolePoly)
    {StmtIn : Type} {protocol : FreeM P Unit} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOut : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (h : rbrKnowledgeSoundnessUsing roles protocol relIn validOut draw ε) :
    rbrSoundnessUsing roles protocol {stmt | ∃ w, relIn stmt w}
      (fun stmt tr => ∃ w, validOut stmt tr w) draw ε := by
  obtain ⟨K, hK⟩ := h
  refine ⟨{
    toFun := fun p history stmt => ∃ w, K.toFun stmt p history w
    emptyTranscript := ?_
    proverMove := ?_
    fullTranscript := ?_ }, ?_⟩
  · rintro stmt ⟨w, hw⟩
    obtain ⟨wit, _, hwit⟩ := K.emptyTranscript stmt w hw
    exact ⟨wit, hwit⟩
  · rintro a next p history stmt hSender hFalse x ⟨w, hw⟩
    exact hFalse ⟨_, K.proverMove p history stmt hSender x w hw⟩
  · rintro p history stmt hFalse ⟨w, hw⟩
    exact hFalse ⟨_, K.fullTranscript p history stmt w hw⟩
  · intro stmt _ a next p hReceiver history
    have hBound := hK stmt a next p hReceiver history
    rw [prefixSampleAt_ofNodes] at hBound
    refine (prEvent_mono _ _ _ ?_).trans hBound
    rintro c ⟨hFalse, w, hw⟩
    exact ⟨w, fun hprior => hFalse ⟨_, hprior⟩, hw⟩

namespace OracleVerifier

variable {protocol : OracleProtocolSpec} {StmtIn StmtOut : Type}
  {In Out : OracleBundle} {WitIn : (StmtIn × In.Data) → Type}
  {V : OracleVerifier protocol StmtIn StmtOut In Out}
  {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- If the output witness is `Unit` and the output relation is `True`, round-by-round
knowledge soundness implies round-by-round soundness for all accepted outputs. -/
theorem rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_trueUnit
    (h : V.rbrKnowledgeSoundnessUsing relIn (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) draw ε) :
    V.rbrSoundnessUsing {stmt | ∃ w, relIn stmt w} Set.univ draw ε := by
  apply (V.rbrSoundnessUsing_iff _ _ _ _).mpr
  have hKnowledge := (V.rbrKnowledgeSoundnessUsing_iff relIn
    (W := fun _ _ => Unit) (fun _ _ _ _ => True) draw ε).mp h
  have hSound := Interactive.rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing oracleRoles hKnowledge
  simpa only [Set.ofPred_true, exists_const] using hSound

/-- Under fresh node draws, round-by-round knowledge soundness with unit output witnesses
and the trivial output relation bounds ordinary acceptance on false inputs. The error
is the supremum of the sums of the node errors over protocol paths. -/
theorem nonAdaptiveSoundness_of_rbrKnowledgeSoundnessUsing_trueUnit
    (h : V.rbrKnowledgeSoundnessUsing relIn (W := fun _ _ => Unit)
      (fun _ _ _ _ => True) draw ε) :
    V.nonAdaptiveSoundness (.ofStateless draw) {stmt | ∃ w, relIn stmt w} Set.univ
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) :=
  OracleVerifier.nonAdaptiveSoundness_of_rbrSoundnessUsing
    (rbrSoundnessUsing_of_rbrKnowledgeSoundnessUsing_trueUnit h)

end OracleVerifier

end Interactive
