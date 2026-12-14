/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at ba319344ff1c1c2ae96aa1387e774d13c216f578.
-/
module

public import ArkLib.Interactive.Choreo.Knowledge

/-! # Extraction through binds and countdown loops -/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

namespace Choreo

/-! ### Composition -/

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}

variable {WitIn WitMid WitOut : Type} {relIn : StmtIn × In.Data → WitIn → Prop}
  {relMid : OracleVerifier.Output StmtMid Mid → WitMid → Prop}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

section extraction

variable {p : OracleProtocolSpec} {S : Type} {A : S → Type}
  {B : S → OracleTranscript p → Type} {rel : (s : S) → A s → Prop}
  {out out' : (s : S) → (tr : OracleTranscript p) → B s tr → Prop}

/-- Restricting which outputs are valid leaves the extraction maps unchanged. -/
private theorem extractAlong_restrictOutput
    (G : KnowledgeStateFunction oracleRoles p S B A rel out)
    (h : ∀ s tr w, out' s tr w → out s tr w) (s : S) (tr : OracleTranscript p) (w : B s tr) :
    (G.restrictOutput h).extractAlong s tr w = G.extractAlong s tr w := rfl

/-- Conditioning the states on a predicate leaves the extraction maps unchanged. -/
private theorem extractAlong_condition
    (G : KnowledgeStateFunction oracleRoles p S B A rel out) (gate : S → Prop)
    (h : ∀ s tr w, out' s tr w → gate s ∧ out s tr w)
    (s : S) (tr : OracleTranscript p) (w : B s tr) :
    (G.condition gate h).extractAlong s tr w = G.extractAlong s tr w := rfl

end extraction

/-- Extraction along two scripts first extracts the intermediate witness from the second
transcript, then uses that witness to extract from the first transcript. -/
theorem bindKnowledgeStateFunction_extractAlong {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut))
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript p₂)
    (w : WitOut) :
    (bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong stmt
      (Generic.Transcript.append p₁ (fun _ => p₂) tr₁ tr₂) w =
      (F₂.extractAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂ w).bind
        (F₁.extractAlong stmt tr₁) := by
  unfold bindKnowledgeStateFunction bindPathKnowledgeStateFunction
    OracleVerifier.appendKnowledgeStateFunction
  erw [extractAlong_restrictOutput, KnowledgeStateFunction.extractAlong_append]
  unfold OracleVerifier.appendSuffixKnowledgeStateFunction
  erw [extractAlong_condition, KnowledgeStateFunction.extractAlong_comap]
  simp

end bind

section repeatDown

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The knowledge state function of a loop that counts down.** From state functions `Fbody k`
of the verifiers of the rounds, from `rel (k + 1)` to `rel k`, and a state function `Ftail` of the
verifier of the tail, from `rel 0` to `relOut`, this is the state function of
`repeatDown n body tail` from `rel n` to `relOut`. It recurses as `repeatDown` does: the first
round, the one that runs from `rel (n + 1)` to `rel n`, composes with the state function of the
rest of the loop (`bindKnowledgeStateFunction`). -/
def repeatDownKnowledgeStateFunction : (n : ℕ) → {q : OracleProtocolSpec} →
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k)) →
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q) →
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop) →
    (Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)) →
    (Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)) →
    (oracleVerifier (repeatDown n body tail)).KnowledgeStateFunction (W := fun _ _ => WitOut)
      (rel n) (fun _ _ => relOut)
  | 0, _, _, _, _, _, Ftail => Ftail
  | n + 1, _, body, tail, rel, Fbody, Ftail =>
    bindKnowledgeStateFunction _ _ (Fbody (Fin.last n))
      (repeatDownKnowledgeStateFunction n (fun k => body k.castSucc) tail rel
        (fun k => Fbody k.castSucc) Ftail)

/-- **The state function of a loop that counts down is locally bounded** with the samplers and
errors of `Choreo.repeatDownNodes`, if the state functions of the rounds and of the tail are. -/
theorem locallyBoundedOfNodes_repeatDownKnowledgeStateFunction (n : ℕ) {q : OracleProtocolSpec}
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    {Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)}
    (draw : (k : Fin n) → QueryImpl (challengeSpec oracleRoles (p k)) ProbComp)
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {drawTail : QueryImpl (challengeSpec oracleRoles q) ProbComp}
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k, KnowledgeStateFunction.LocallyBoundedOfNodes (Fbody k) (draw k) (ε k))
    (htail : KnowledgeStateFunction.LocallyBoundedOfNodes Ftail drawTail εTail) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨repeatDownNodes n q (fun k => draw k) drawTail⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n with
  | zero => exact htail
  | succ n ih =>
    exact locallyBoundedOfNodes_bindKnowledgeStateFunction (body (Fin.last n))
      (repeatDown n (fun k => body k.castSucc) tail) (hbody (Fin.last n))
      (ih (fun k => body k.castSucc) (fun k => draw k.castSucc) (fun k => ε k.castSucc)
        fun k => hbody k.castSucc)

/-- **The state function of a loop that counts down is locally bounded with uniform samplers**,
if the state functions of the rounds and of the tail are locally bounded with theirs. -/
theorem locallyBoundedOfNodes_repeatDownKnowledgeStateFunction_uniform (n : ℕ)
    {q : OracleProtocolSpec} [∀ k : Fin n, HasUniformChallenges (p k)] [HasUniformChallenges q]
    (body : (k : Fin n) → T (k + 1) →
      Choreo .oracle (.base (B (k + 1))) (B k) (W (k + 1)) (W k) (T k) (p k))
    (tail : T 0 → Choreo .oracle (.base (B 0)) Out (W 0) R StmtOut q)
    (rel : (k : ℕ) → T k × (B k).Data → Wit k → Prop)
    {Fbody : ∀ k : Fin n, (oracleVerifier (body k)).KnowledgeStateFunction
      (W := fun _ _ => Wit k) (rel (k + 1)) (fun _ _ => rel k)}
    {Ftail : (oracleVerifier tail).KnowledgeStateFunction (W := fun _ _ => WitOut) (rel 0)
      (fun _ _ => relOut)}
    (ε : (k : Fin n) → ChallengeNode oracleRoles (p k) → ℝ≥0∞)
    {εTail : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hbody : ∀ k, KnowledgeStateFunction.LocallyBoundedOfNodes (Fbody k) ⟨uniformDraw (p k)⟩
      (ε k))
    (htail : KnowledgeStateFunction.LocallyBoundedOfNodes Ftail ⟨uniformDraw q⟩ εTail) :
    KnowledgeStateFunction.LocallyBoundedOfNodes
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail)
      ⟨uniformDraw (repeatDownProtocolSpec p n q)⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  rw [uniformDraw_repeatDownProtocolSpec]
  exact locallyBoundedOfNodes_repeatDownKnowledgeStateFunction n body tail rel
    (fun k => ⟨uniformDraw (p k)⟩) ε hbody htail

end repeatDown

end Choreo

end Interactive
