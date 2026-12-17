/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Security.Composition.Completeness
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Composition

/-!
# Completeness of sequential Binius phases

On the concatenated tree, the sampler uses each phase's draw at the nodes of that phase.
Perfect completeness composes when the first verifier's output relation is the second
verifier's input relation.
-/

@[expose] public section

namespace Binius.Interaction

open Interactive Interaction.TwoParty.Lens OracleSpec OracleComp PFunctor FreeM

variable {p q pq : OracleProtocolSpec} {I M O : OracleBundle}
  {S W T X U Y : Type}

/-- The sampler that draws from each phase at its own challenge nodes. -/
def appendDraw (draw₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (draw₂ : QueryImpl (challengeSpec oracleRoles q) ProbComp) :
    QueryImpl (challengeSpec oracleRoles (p.append fun _ => q)) ProbComp :=
  ⟨combineDraw oracleRoles p (fun _ => q) draw₁ (fun _ => draw₂)⟩

/-- The composed challenge sampler on any tree with the same schedule. -/
def appendDrawCast (e : (p.append fun _ => q) = pq)
    (draw₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (draw₂ : QueryImpl (challengeSpec oracleRoles q) ProbComp) :
    QueryImpl (challengeSpec oracleRoles pq) ProbComp :=
  e ▸ appendDraw draw₁ draw₂

/-- Compose the completeness proofs using the joined per-phase samplers. -/
theorem appendConstCast_perfectCompleteness
    (e : (p.append fun _ => q) = pq)
    (R₁ : Interactive.OracleReduction p S I W T M X)
    (R₂ : Interactive.OracleReduction q T M X U O Y)
    (compatible :
      OracleVerifier.OutputCompatibility R₁.verifier (protocol₂ := fun _ => q)
        (fun _ => R₂.verifier))
    (draw₁ : QueryImpl (challengeSpec oracleRoles p) ProbComp)
    (draw₂ : QueryImpl (challengeSpec oracleRoles q) ProbComp)
    {input : Set ((S × I.Data) × W)} {mid : Set ((T × M.Data) × X)}
    {output : Set ((U × O.Data) × Y)}
    (h₁ : R₁.completeness (.ofStateless draw₁) input mid 0)
    (h₂ : R₂.completeness (.ofStateless draw₂) mid output 0) :
    (appendConstCast e R₁ R₂ compatible).completeness
      (.ofStateless (appendDrawCast e draw₁ draw₂)) input output 0 := by
  subst pq
  apply OracleReduction.append_perfectCompleteness R₁ (fun _ => R₂) compatible
      (appendDraw draw₁ draw₂) input mid output
  · simpa only [appendDraw, prefixDraw_combineDraw] using h₁
  · intro path
    have h := congrFun (suffixDraw_combineDraw oracleRoles p (fun _ => q)
      draw₁ (fun _ => draw₂)) path
    simpa only [appendDraw, h] using h₂

end Binius.Interaction
