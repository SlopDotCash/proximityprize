/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 6033c6ed22588c957ace45ae9a4baacb6e33022b.
-/
module

public import ArkLib.Interactive.Choreo.KnowledgeBadEvents

/-! # Extraction along a bad-event transcript -/

@[expose] public section

namespace Interactive

open Interaction
open PFunctor FreeM OracleComp
open scoped ENNReal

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
  let K := badEventsKnowledgeStateFunction s relIn relOut bad leaf hterminal
  have aux (t : OracleProtocolSpec) (path : Cursor.Spine p t)
      (hist : PartialTranscriptAt oracleRoles path) (rest : OracleTranscript t) :
      K.extractFrom x path hist rest w =
        leaf x (PartialTranscriptAt.completeWith oracleRoles path hist rest) w := by
    induction t with
    | pure => rfl
    | liftBind a next ih =>
      obtain ⟨y, rest⟩ := rest
      exact ih _ _ (PartialTranscriptAt.snoc oracleRoles path hist y) rest
  have h := aux p (.root p) ⟨⟩ tr
  rw [PartialTranscriptAt.completeWith_root] at h
  exact congrArg some h

end badEvents

end Choreo

end Interactive
