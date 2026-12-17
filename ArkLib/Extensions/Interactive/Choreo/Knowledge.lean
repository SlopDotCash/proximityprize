/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1831 at 5a251bfcd05c708b9f46d423b8d368c1ab1fbac7
-/
module

public import ArkLib.Interactive.Choreo.Knowledge
public import ArkLib.Extensions.Interactive.Choreo.Draw
public import ArkLib.Extensions.Interactive.Security.Composition.RoundByRoundSoundness
public import ArkLib.Extensions.Interactive.Choreo.IntermediateClaims
public import ArkLib.Extensions.Interactive.Choreo.BadEventExtraction

/-! # Uniform bounds and extraction for composed scripts -/

@[expose] public section

namespace Interactive

open Choreo Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

/-- Extraction after selecting a state function by the statement uses that member of the family
at the mapped statement. -/
theorem KnowledgeStateFunction.extractAlong_comapFamily
    {p : OracleProtocolSpec} {ρ : Type*} {X Y : Type}
    {W : ρ → X → OracleTranscript p → Type} {V : ρ → X → Type}
    {rel : (r : ρ) → (x : X) → V r x → Prop}
    {valid : (r : ρ) → (x : X) → (tr : OracleTranscript p) → W r x tr → Prop}
    (F : ∀ r, KnowledgeStateFunction oracleRoles p X (W r) (V r) (rel r) (valid r))
    (param : Y → ρ) (f : Y → X) (y : Y) (tr : OracleTranscript p) (w : W (param y) (f y) tr) :
    (KnowledgeStateFunction.comapFamily F param f).extractAlong y tr w =
      (F (param y)).extractAlong (f y) tr w := by
  have aux : ∀ {t : OracleProtocolSpec} (path : Cursor.Spine p t)
      (h : PartialTranscriptAt oracleRoles path) (u : OracleTranscript t)
      (v : W (param y) (f y) (PartialTranscriptAt.completeWith oracleRoles path h u)),
      (KnowledgeStateFunction.comapFamily F param f).extractFrom y path h u v =
        (F (param y)).extractFrom (f y) path h u v := by
    intro t
    induction t with
    | pure => intros; rfl
    | liftBind a next ih =>
      rintro path h ⟨x, u⟩ v
      exact congrArg ((F (param y)).extractStep (f y) path h x) (ih _ _ _ u v)
  exact congrArg ((F (param y)).extractRoot (f y)) (aux (.root p) ⟨⟩ tr _)

namespace Choreo

section bind

variable {In Mid Out : OracleBundle} {StmtIn StmtMid StmtOut P Q R : Type}

/-- **The state function of `bindPath` is bounded at a statement** with the combined samplers and
errors, if the state function of `s₁` is bounded at the statement and, after every first transcript
`tr₁`, the state function of `s₂ tr₁.path` is bounded at the claim that `s₁` accepts. -/
theorem boundedAt_bindPathKnowledgeStateFunction {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    {draw₁ : QueryImpl (challengeSpec oracleRoles p₁) ProbComp}
    {draw₂ : (path : Path p₁) → QueryImpl (challengeSpec oracleRoles (p₂ path)) ProbComp}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    {ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞}
    (stmt : StmtIn × In.Data)
    (h₁ : KnowledgeStateFunction.BoundedAt F₁ draw₁ ε₁ stmt)
    (h₂ : ∀ tr₁ : OracleTranscript p₁, KnowledgeStateFunction.BoundedAt (F₂ tr₁.path)
      (draw₂ tr₁.path) (ε₂ tr₁.path) ((oracleAccepts s₁).claim stmt tr₁)) :
    KnowledgeStateFunction.BoundedAt
      (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout)
      ⟨combineDraw oracleRoles p₁ p₂ draw₁ fun path => draw₂ path⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂) stmt :=
  KnowledgeStateFunction.BoundedAtPrefixDraw.restrictOutput
    (OracleVerifier.boundedAt_appendKnowledgeStateFunction _ _ _ _ midWitness
      outWitness F₁ F₂ glue hout stmt h₁ h₂)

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

/-- **Extraction along `bindPath`.** The extractor first extracts a witness of `s₂ tr₁.path` from
the second transcript, maps it with `midWitness`, and then extracts from the first transcript. -/
theorem bindPathKnowledgeStateFunction_extractAlong {p₁ : OracleProtocolSpec}
    {p₂ : Path p₁ → OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : (path : Path p₁) → StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut (p₂ path))
    {WitIn : (StmtIn × In.Data) → Type}
    {Wmid : (StmtIn × In.Data) → OracleTranscript p₁ → Type}
    {WitIn₂ : OracleVerifier.Output StmtMid Mid → Type}
    {W : (StmtIn × In.Data) → OracleTranscript (FreeM.append p₁ p₂) → Type}
    {W₂ : (path : Path p₁) → OracleVerifier.Output StmtMid Mid →
      OracleTranscript (p₂ path) → Type}
    {relIn : (stmt : StmtIn × In.Data) → WitIn stmt → Prop}
    {relOut₁ : (stmt : StmtIn × In.Data) → (tr : OracleTranscript p₁) →
      OracleVerifier.Output StmtMid Mid → Wmid stmt tr → Prop}
    {relMid : (t : OracleVerifier.Output StmtMid Mid) → WitIn₂ t → Prop}
    {relOut₂ : (path : Path p₁) → (t : OracleVerifier.Output StmtMid Mid) →
      (tr₂ : OracleTranscript (p₂ path)) → OracleVerifier.Output StmtOut Out → W₂ path t tr₂ → Prop}
    {relOut : (stmt : StmtIn × In.Data) → (tr : OracleTranscript (FreeM.append p₁ p₂)) →
      OracleVerifier.Output StmtOut Out → W stmt tr → Prop}
    (midWitness : ∀ stmt tr₁, WitIn₂ ((oracleAccepts s₁).claim stmt tr₁) → Wmid stmt tr₁)
    (outWitness : ∀ stmt tr₁ tr₂, W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) →
      W₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction relIn relOut₁)
    (F₂ : ∀ path, (oracleVerifier (s₂ path)).KnowledgeStateFunction relMid (relOut₂ path))
    (glue : ∀ stmt tr₁ w, relMid ((oracleAccepts s₁).claim stmt tr₁) w →
      relOut₁ stmt tr₁ ((oracleAccepts s₁).claim stmt tr₁) (midWitness stmt tr₁ w))
    (hout : ∀ stmt tr₁ tr₂ out w,
      relOut stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) out w →
      relOut₂ tr₁.path ((oracleAccepts s₁).claim stmt tr₁) tr₂ out
        (outWitness stmt tr₁ tr₂ w))
    (stmt : StmtIn × In.Data) (tr₁ : OracleTranscript p₁) (tr₂ : OracleTranscript (p₂ tr₁.path))
    (w : W stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂)) :
    (bindPathKnowledgeStateFunction s₁ s₂ midWitness outWitness F₁ F₂ glue hout).extractAlong
      stmt (Generic.Transcript.append p₁ p₂ tr₁ tr₂) w =
      ((F₂ tr₁.path).extractAlong ((oracleAccepts s₁).claim stmt tr₁) tr₂
        (outWitness stmt tr₁ tr₂ w)).bind
        fun v => F₁.extractAlong stmt tr₁ (midWitness stmt tr₁ v) := by
  unfold bindPathKnowledgeStateFunction OracleVerifier.appendKnowledgeStateFunction
  erw [extractAlong_restrictOutput, KnowledgeStateFunction.extractAlong_append]
  unfold OracleVerifier.appendSuffixKnowledgeStateFunction
  erw [extractAlong_condition, KnowledgeStateFunction.extractAlong_comap]
  rw [Option.bind_map]
  rfl

/-- On an arbitrary transcript, extraction uses the suffix witness to extract from the prefix. -/
theorem bindKnowledgeStateFunction_extractAlong_split {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    (F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid))
    (F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut))
    (stmt : StmtIn × In.Data) (tr : OracleTranscript (p₁.append fun _ => p₂)) (w : WitOut) :
    (bindKnowledgeStateFunction s₁ s₂ F₁ F₂).extractAlong stmt tr w =
      (F₂.extractAlong ((oracleAccepts s₁).claim stmt
        (Generic.Transcript.split p₁ (fun _ => p₂) tr).1)
        (Generic.Transcript.split p₁ (fun _ => p₂) tr).2 w).bind
        (F₁.extractAlong stmt (Generic.Transcript.split p₁ (fun _ => p₂) tr).1) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, tr = Generic.Transcript.append p₁ (fun _ => p₂) a b :=
    ⟨_, _, (Generic.Transcript.append_split _ _ tr).symm⟩
  rw [bindKnowledgeStateFunction_extractAlong, Generic.Transcript.split_append]

/-- **The state function of `bind` is bounded at a statement with uniform samplers**, if the state
function of `s₁` is bounded at the statement and the state function of `s₂` is bounded at every
claim that `s₁` accepts, each with any uniform sampler of its protocol. -/
theorem boundedAt_bindKnowledgeStateFunction_uniform {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (stmt : StmtIn × In.Data)
    (h₁ : ∀ u : HasUniformChallenges p₁,
      KnowledgeStateFunction.BoundedAt F₁ ⟨u.uniform.draw⟩ ε₁ stmt)
    (h₂ : ∀ (tr₁ : OracleTranscript p₁) (u : HasUniformChallenges p₂),
      KnowledgeStateFunction.BoundedAt F₂ ⟨u.uniform.draw⟩ ε₂ ((oracleAccepts s₁).claim stmt tr₁))
    (u : UniformChallenges (p₁.append fun _ => p₂)) :
    KnowledgeStateFunction.BoundedAt (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) stmt := by
  obtain ⟨v, w, rfl⟩ := split_uniform p₁ p₂ u
  rw [UniformChallenges.draw_append]
  exact boundedAt_bindPathKnowledgeStateFunction (p₂ := fun _ => p₂) s₁ (fun _ => s₂) _ _ F₁
    (fun _ => F₂) _ _ stmt (h₁ ⟨v⟩) fun tr₁ => h₂ tr₁ ⟨w tr₁.path⟩

/-- **The state function of `bind` is locally bounded with uniform samplers**, if the state
functions of the parts are locally bounded with any uniform samplers of their protocols. The
sampler of the second part may differ from one path of the first part to another. -/
theorem locallyBounded_bindKnowledgeStateFunction_uniform {p₁ p₂ : OracleProtocolSpec}
    (s₁ : StmtIn → Choreo .oracle (.base In) Mid P Q StmtMid p₁)
    (s₂ : StmtMid → Choreo .oracle (.base Mid) Out Q R StmtOut p₂)
    {F₁ : (oracleVerifier s₁).KnowledgeStateFunction (W := fun _ _ => WitMid) relIn
      (fun _ _ => relMid)}
    {F₂ : (oracleVerifier s₂).KnowledgeStateFunction (W := fun _ _ => WitOut) relMid
      (fun _ _ => relOut)}
    {ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {ε₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : ∀ u : HasUniformChallenges p₁,
      KnowledgeStateFunction.LocallyBounded F₁ ⟨u.uniform.draw⟩ ε₁)
    (h₂ : ∀ u : HasUniformChallenges p₂,
      KnowledgeStateFunction.LocallyBounded F₂ ⟨u.uniform.draw⟩ ε₂)
    (u : UniformChallenges (p₁.append fun _ => p₂)) :
    KnowledgeStateFunction.LocallyBounded (bindKnowledgeStateFunction s₁ s₂ F₁ F₂) ⟨u.draw⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) ε₁ fun _ => ε₂) :=
  fun stmt => boundedAt_bindKnowledgeStateFunction_uniform s₁ s₂ stmt (fun u => h₁ u stmt)
    (fun _ u => h₂ u _) u

end bind

section repeatDown

variable {T : ℕ → Type} {B : ℕ → OracleBundle} {W : ℕ → Type} {p : ℕ → OracleProtocolSpec}
  {Out : OracleBundle} {R StmtOut : Type} {Wit : ℕ → Type} {WitOut : Type}
  {relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop}

/-- **The state function of a loop that counts down is locally bounded with any uniform
sampler**, if the state functions of the rounds and of the tail are locally bounded with any
uniform samplers of their protocols. The evidence `u` may differ from the instance that instance
search builds for the loop. -/
theorem locallyBounded_repeatDownKnowledgeStateFunction_anyUniform (n : ℕ)
    {q : OracleProtocolSpec}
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
    (hbody : ∀ (k : Fin n) (u : HasUniformChallenges (p k)),
      KnowledgeStateFunction.LocallyBounded (Fbody k) ⟨u.uniform.draw⟩ (ε k))
    (htail : ∀ u : HasUniformChallenges q,
      KnowledgeStateFunction.LocallyBounded Ftail ⟨u.uniform.draw⟩ εTail)
    (u : UniformChallenges (repeatDownProtocolSpec p n q)) :
    KnowledgeStateFunction.LocallyBounded
      (repeatDownKnowledgeStateFunction n body tail rel Fbody Ftail) ⟨u.draw⟩
      (repeatDownNodes (M := fun _ => ℝ≥0∞) n q ε εTail) := by
  induction n with
  | zero => exact htail ⟨u⟩
  | succ n ih =>
    exact locallyBounded_bindKnowledgeStateFunction_uniform (body (Fin.last n))
      (repeatDown n (fun k => body k.castSucc) tail) (hbody (Fin.last n))
      (fun v => ih (fun k => body k.castSucc) (fun k => ε k.castSucc)
        (fun k => hbody k.castSucc) v.uniform) u

end repeatDown

end Choreo

end Interactive
