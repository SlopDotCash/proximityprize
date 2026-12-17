/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1842 at 1ee625428e614cd3b64f74abc2dd30b1d4135289
  #1846 at 740364d46e7fc52fde8948013abc6fa24f385795
  #1831 at 5a251bfcd05c708b9f46d423b8d368c1ab1fbac7
-/
module

public import ArkLib.Interactive.Choreo.KnowledgeBadEvents

/-! # Bad-event extraction and local bounds at a single input -/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp
open scoped ENNReal

universe uA

namespace KnowledgeStateFunction

variable {P : PFunctor.{uA, 0}} {roles : PFunctor.Lens P rolePoly0} {StmtIn Wit : Type}
  {protocol : FreeM P Unit} {W : StmtIn → Generic.Transcript roles protocol → Type}

/-- **The bad-event state function is bounded at a statement** whose bad events are bounded by
`ε`. At a challenge, a witness can become true only if the challenge is bad at its node and no bad
event had occurred before, and `BadEventTree.prob_badAt_le` bounds that event. -/
theorem boundedAt_ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    {draw : QueryImpl (challengeSpec roles protocol) ProbComp}
    {ε : ChallengeNode roles protocol → ℝ≥0∞}
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (stmt : StmtIn) (hbound : (bad stmt).Bounded draw ε) :
    (ofBadEvents relIn validOutput bad leaf hterminal).BoundedAt draw ε stmt := by
  intro a next pathPrefix h history
  by_cases hocc : (bad stmt).OccursAt pathPrefix history
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_not _ _ fun _ ⟨_, hnot, _⟩ =>
      hnot (.inr hocc)) zero_le
  · refine le_trans (prEvent_mono _ _ _ fun ch ⟨w, hnot, hw⟩ => ?_)
      ((bad stmt).prob_badAt_le hbound pathPrefix h history hocc)
    rcases hw with hrel | hsnoc
    · exact absurd (.inl hrel) hnot
    · exact (((bad stmt).occursAt_snoc pathPrefix history ch).mp hsnoc).resolve_left hocc

/-- **The bad-event state function extracts with its leaf map.** Along every transcript, the
backward extraction of `ofBadEvents relIn validOutput bad leaf hterminal` returns `some` of the
leaf map at the output witness. -/
theorem extractAlong_ofBadEvents (relIn : StmtIn → Wit → Prop)
    (validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop)
    (bad : StmtIn → BadEventTree roles protocol)
    (leaf : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Wit)
    (hterminal : ∀ stmt tr w, validOutput stmt tr w →
      relIn stmt (leaf stmt tr w) ∨ (bad stmt).Occurs tr)
    (stmt : StmtIn) (tr : Generic.Transcript roles protocol) (w : W stmt tr) :
    (ofBadEvents relIn validOutput bad leaf hterminal).extractAlong stmt tr w =
      some (leaf stmt tr w) := by
  let K := ofBadEvents relIn validOutput bad leaf hterminal
  have aux (t : FreeM P Unit) (path : Cursor.Spine protocol t)
      (hist : PartialTranscriptAt roles path) (rest : Generic.Transcript roles t)
      (w : W stmt (PartialTranscriptAt.completeWith roles path hist rest)) :
      K.extractFrom stmt path hist rest w =
        leaf stmt (PartialTranscriptAt.completeWith roles path hist rest) w := by
    induction t with
    | pure => rfl
    | lift_bind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc roles path hist y) rest w
  have key : ∀ (tr' : Generic.Transcript roles protocol) (_ : tr' = tr) (w' : W stmt tr'),
      HEq w' w → leaf stmt tr' w' = leaf stmt tr w := by
    rintro _ rfl w' hw
    rw [eq_of_heq hw]
  have e := PartialTranscriptAt.completeWith_root roles tr
  exact congrArg some
    ((aux protocol (.root protocol) ⟨⟩ tr (cast (congrArg (W stmt) e.symm) w)).trans
      (key _ e _ (cast_heq _ _)))

end KnowledgeStateFunction

namespace Choreo

section badEvents

variable {In Out : OracleBundle} {StmtIn P Q StmtOut Wit WitOut : Type} {p : OracleProtocolSpec}

/-- **The extractor of the bad-event state function is the leaf map.** Along every transcript `tr`,
the state function `badEventsKnowledgeStateFunction` extracts from the output witness `w` the
input witness `leaf x tr w`: every step map is the identity and the root map is `some`. -/
theorem badEventsKnowledgeStateFunction_extractAlong
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) (w : WitOut) :
    (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal).extractAlong x tr w =
      some (leaf x tr w) := by
  unfold badEventsKnowledgeStateFunction
  rw [KnowledgeStateFunction.extractAlong_ofBadEvents]

/-- **The bad-event state function of a script is bounded at an input** whose bad events are
bounded by `ε` (`KnowledgeStateFunction.boundedAt_ofBadEvents`). -/
theorem boundedAt_badEventsKnowledgeStateFunction
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (relIn : StmtIn × In.Data → Wit → Prop)
    (relOut : OracleVerifier.Output StmtOut Out → WitOut → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {ε : ChallengeNode oracleRoles p → ℝ≥0∞}
    (bad : StmtIn × In.Data → BadEventTree oracleRoles p)
    (leaf : StmtIn × In.Data → OracleTranscript p → WitOut → Wit)
    (hterminal : ∀ x tr w,
      (∀ chk ∈ ((s x.1).eval x.2 tr).1, chk.holds = true) →
      relOut (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) w →
      relIn x (leaf x tr w) ∨ (bad x).Occurs tr)
    (x : StmtIn × In.Data) (hbound : (bad x).Bounded draw ε) :
    KnowledgeStateFunction.BoundedAt
      (badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal) draw ε x :=
  KnowledgeStateFunction.boundedAt_ofBadEvents relIn _ bad leaf _ x hbound

end badEvents

end Choreo

end Interactive
