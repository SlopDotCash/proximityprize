/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1831 at 5a251bfcd05c708b9f46d423b8d368c1ab1fbac7
-/
module

public import ArkLib.Interactive.Security.Composition.RoundByRoundKnowledge

/-! # Composition bounds at one statement -/

@[expose] public section

universe uA

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

namespace KnowledgeStateFunction

variable {roles} {StmtIn : Type}

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly}

section security

variable {protocol₁ : FreeM P Unit} {protocol₂ : Path protocol₁ → FreeM P Unit}
  {Wmid : StmtIn → Generic.Transcript roles protocol₁ → Type}
  {W : StmtIn → Generic.Transcript roles (protocol₁.append protocol₂) → Type}
  {WitIn : StmtIn → Type}
  {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
  {validMid : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol₁) → Wmid stmt tr → Prop}
  {relMid : (tr₁ : Generic.Transcript roles protocol₁) → (stmt : StmtIn) → Wmid stmt tr₁ → Prop}
  {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles (protocol₁.append protocol₂))
    → W stmt tr → Prop}

/-- Bounds at one statement indexed by challenge node compose: if the prefix state function is
bounded at `stmt` and every suffix state function is bounded at `stmt`, the composite is bounded at
`stmt` by `combineDraw` of the errors. This is `LocallyBounded.append` for one statement. -/
theorem BoundedAt.append
    {F₁ : KnowledgeStateFunction roles protocol₁ StmtIn Wmid WitIn relIn validMid}
    {F₂ : (tr₁ : Generic.Transcript roles protocol₁) →
      KnowledgeStateFunction roles (protocol₂ tr₁.path) StmtIn
      (fun stmt tr₂ => W stmt (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂))
        (fun stmt => Wmid stmt tr₁)
      (relMid tr₁) (fun stmt tr₂ w => validOutput stmt
        (Generic.Transcript.append protocol₁ protocol₂ tr₁ tr₂) w)}
    (seam : ∀ tr₁ stmt w, (F₂ tr₁).toFun stmt (.root _) ⟨⟩ w →
      ∃ wit, (F₂ tr₁).extractRoot stmt w = some wit ∧ validMid stmt tr₁ wit)
    {draw₁ : QueryImpl (challengeSpec roles protocol₁) ProbComp}
    {draw₂ : (path : Path protocol₁) → QueryImpl (challengeSpec roles (protocol₂ path)) ProbComp}
    {ε₁ : ChallengeNode roles protocol₁ → ℝ≥0∞}
    {ε₂ : (path : Path protocol₁) → ChallengeNode roles (protocol₂ path) → ℝ≥0∞}
    (stmt : StmtIn) (h₁ : F₁.BoundedAt draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁, (F₂ tr₁).BoundedAt (draw₂ tr₁.path) (ε₂ tr₁.path) stmt) :
    (append F₁ F₂ seam).BoundedAt ⟨combineDraw roles protocol₁ protocol₂ draw₁ fun
      path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) roles protocol₁ protocol₂ ε₁ ε₂) stmt := by
  simpa only [combinePrefixDraw_ofNodes (draw₂ := fun path => draw₂ path),
    combinePrefixError_ofNodes] using
    (BoundedAtPrefixDraw.append F₁ F₂ seam _ _ _ _ stmt h₁ h₂)

end security

end KnowledgeStateFunction

end Interactive
