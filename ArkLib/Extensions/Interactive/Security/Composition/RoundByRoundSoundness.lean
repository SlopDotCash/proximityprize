/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1831 at 5a251bfcd05c708b9f46d423b8d368c1ab1fbac7
-/
module

public import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Extensions.Interactive.Security.Composition.RoundByRoundKnowledge

/-! # A statement-specific bound for the composed oracle verifier -/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

section OracleVerifierComposition

variable {StmtIn : Type} {protocol₁ : OracleProtocolSpec}
    {protocol₂ : Path protocol₁ → OracleProtocolSpec}
  {StmtMid StmtOut : Type} {inputOracles middle outputOracles : OracleBundle}

namespace OracleVerifier

section appendKnowledge

variable {WitIn : (StmtIn × inputOracles.Data) → Type}
  {Wmid : (StmtIn × inputOracles.Data) → OracleTranscript protocol₁ → Type}
  {WitIn₂ : OracleVerifier.Output StmtMid middle → Type}
  {W : (StmtIn × inputOracles.Data) → OracleTranscript (protocol₁.append protocol₂) → Type}
  {W₂ : (path : Path protocol₁) → OracleVerifier.Output StmtMid middle →
    OracleTranscript (protocol₂ path) → Type}
  (V₁ : OracleVerifier protocol₁ StmtIn StmtMid inputOracles middle)
  (V₂ : (path : Path protocol₁) → OracleVerifier (protocol₂ path) StmtMid StmtOut
    middle outputOracles)
  (compatible : V₁.OutputCompatibility V₂) (acc₁ : V₁.Accepts)
  {relIn : (stmt : StmtIn × inputOracles.Data) → WitIn stmt → Prop}
  {relOut₁ : (stmt : StmtIn × inputOracles.Data) → (tr : OracleTranscript protocol₁) →
    OracleVerifier.Output StmtMid middle → Wmid stmt tr → Prop}
  {relMid : (t : OracleVerifier.Output StmtMid middle) → WitIn₂ t → Prop}
  {relOut₂ : (path : Path protocol₁) → (t : OracleVerifier.Output StmtMid middle) →
    (tr₂ : OracleTranscript (protocol₂ path)) →
    OracleVerifier.Output StmtOut outputOracles → W₂ path t tr₂ → Prop}
  {relOut : (stmt : StmtIn × inputOracles.Data) →
    (tr : OracleTranscript (protocol₁.append protocol₂)) →
    OracleVerifier.Output StmtOut outputOracles → W stmt tr → Prop}
  (midWitness : ∀ stmt tr₁, WitIn₂ (acc₁.claim stmt tr₁) → Wmid stmt tr₁)
  (outWitness : ∀ stmt tr₁ tr₂,
    W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) →
    W₂ tr₁.path (acc₁.claim stmt tr₁) tr₂)

/-- **The composed state function is bounded at a statement** with the combined draws and errors,
if `F₁` is bounded at `stmt` and, after every first transcript `tr₁`, the state function
`F₂ tr₁.path` is bounded at the accepted claim `acc₁.claim stmt tr₁`. -/
theorem boundedAt_appendKnowledgeStateFunction
    (F₁ : V₁.KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (V₂ path).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid (acc₁.claim stmt tr₁) w →
      relOut₁ stmt tr₁ (acc₁.claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path (acc₁.claim stmt tr₁) tr₂ out (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) →
      QueryImpl (challengeSpec oracleRoles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode oracleRoles (protocol₂ path) → ℝ≥0∞}
    (stmt : StmtIn × inputOracles.Data)
    (h₁ : Interactive.KnowledgeStateFunction.BoundedAt F₁ draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁ : OracleTranscript protocol₁, Interactive.KnowledgeStateFunction.BoundedAt
      (F₂ tr₁.path) (draw₂ tr₁.path) (ε₂ tr₁.path) (acc₁.claim stmt tr₁)) :
    Interactive.KnowledgeStateFunction.BoundedAt
      (appendKnowledgeStateFunction V₁ V₂ compatible acc₁ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles protocol₁ protocol₂ draw₁ (fun path => draw₂ path)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles protocol₁ protocol₂ ε₁ ε₂) stmt :=
  Interactive.KnowledgeStateFunction.BoundedAt.append _ stmt h₁ fun tr₁ => by
    unfold appendSuffixKnowledgeStateFunction
    exact Interactive.KnowledgeStateFunction.BoundedAtPrefixDraw.condition
      (Interactive.KnowledgeStateFunction.BoundedAtPrefixDraw.comap (h₂ tr₁))

end appendKnowledge

end OracleVerifier

end OracleVerifierComposition

end Interactive
