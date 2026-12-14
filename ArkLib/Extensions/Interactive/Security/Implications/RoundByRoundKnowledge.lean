/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Security.Implications.RoundByRound
public import ArkLib.Interactive.Security.KnowledgeSoundness
import ArkLib.Interactive.Security.RoundByRound.Extraction

/-!
# Round-by-round knowledge soundness implies straight-line knowledge soundness

For an oracle proof, acceptance is the output relation and there is no output witness to
decode. The extractor runs the knowledge state function's backward witness maps on the
accepted transcript. Acceptance without a valid extracted witness implies a bad verifier
challenge. The worst-case sum of node errors bounds the probability of this event.
-/

@[expose] public section

namespace Interactive

open Interaction PFunctor FreeM Interaction.TwoParty.Lens OracleComp MeasureTheory
open scoped ENNReal

universe uA

section LocalBad

variable {P : PFunctor.{uA, 0}} (roles : PFunctor.Lens P rolePoly0)

private abbrev LocalBad (protocol : FreeM P Unit) :=
  ∀ {a : P.A} {next : P.B a → FreeM P Unit}
    (pre : Cursor.Spine protocol (.liftBind a next)),
    PartialTranscriptAt roles pre → Move roles a → Prop

private def LocalBad.afterFirst {a : P.A} {next : P.B a → FreeM P Unit}
    (B : LocalBad roles (.liftBind a next)) (x : Move roles a) :
    LocalBad roles (next (roles.toFunB a x)) :=
  fun pre history y => B (.down (roles.toFunB a x) pre) ⟨⟨x, rfl⟩, history⟩ y

private def LocalBad.seen : {protocol t : FreeM P Unit} →
    (pre : Cursor.Spine protocol t) → PartialTranscriptAt roles pre →
    (B : LocalBad roles protocol) → Prop
  | _, _, .root _, _, _ => False
  | _, _, .down (a := a) b tail, hist, B =>
    PartialTranscriptAt.downCases roles (motive := fun _ _ _ => Prop)
      (fun x tail rest => (owner roles a = .receiver ∧ B (.root _) ⟨⟩ x) ∨
        LocalBad.seen tail rest (B.afterFirst roles x)) b tail hist

private theorem LocalBad.seen_snoc {a : P.A} {next : P.B a → FreeM P Unit} :
    ∀ {protocol : FreeM P Unit} (B : LocalBad roles protocol)
    (pre : Cursor.Spine protocol (.liftBind a next))
    (history : PartialTranscriptAt roles pre) (x : Move roles a),
    LocalBad.seen roles (pre.comp (.down (roles.toFunB a x) (.root _)))
      (PartialTranscriptAt.snoc roles pre history x) B ↔
      LocalBad.seen roles pre history B ∨ (owner roles a = .receiver ∧ B pre history x)
  | _, B, .root _, hist, x => by
    rcases hist with ⟨⟩
    let R := owner roles a = .receiver ∧ B (.root _) ⟨⟩ x
    simp only [Cursor.Spine.comp, PartialTranscriptAt.snoc]
    rw [LocalBad.seen.eq_2 roles _ a next (roles.toFunB a x) B (.root _) ⟨⟨x, rfl⟩, ⟨⟩⟩]
    change R ∨ LocalBad.seen roles (.root (next (roles.toFunB a x))) PUnit.unit
      (B.afterFirst roles x) ↔ LocalBad.seen roles (.root (.liftBind a next)) PUnit.unit B ∨ R
    rw [LocalBad.seen.eq_1 roles _ (B.afterFirst roles x), LocalBad.seen.eq_1 roles _ B]
    simp only [or_false, false_or]
  | _, B, .down b tail, hist, x => by
    rcases hist with ⟨⟨y, rfl⟩, rest⟩
    change _ ∨ LocalBad.seen roles _ _ (B.afterFirst roles y) ↔
      (_ ∨ LocalBad.seen roles tail rest (B.afterFirst roles y)) ∨ _
    rw [LocalBad.seen_snoc (B := B.afterFirst roles y)]
    exact or_assoc.symm

private def LocalBad.along : {protocol : FreeM P Unit} → (B : LocalBad roles protocol) →
    Generic.Transcript roles protocol → Prop
  | .pure _, _, _ => False
  | .liftBind a _, B, ⟨x, tr⟩ =>
    (owner roles a = .receiver ∧ B (.root _) ⟨⟩ x) ∨ LocalBad.along (B.afterFirst roles x) tr

private theorem LocalBad.escapeAlong_of_snoc (protocol : FreeM P Unit)
    (B : LocalBad roles protocol)
    (G : ∀ {t : FreeM P Unit}, (pre : Cursor.Spine protocol t) →
      PartialTranscriptAt roles pre → Prop)
    (hsnoc : ∀ {a : P.A} {next : P.B a → FreeM P Unit}
      (pre : Cursor.Spine protocol (.liftBind a next))
      (history : PartialTranscriptAt roles pre) (x : Move roles a),
      G (pre.comp (.down (roles.toFunB a x) (.root _)))
        (PartialTranscriptAt.snoc roles pre history x) ↔
        G pre history ∨ (owner roles a = .receiver ∧ B pre history x))
    (hroot : ¬ G (.root _) ⟨⟩) (tr : Generic.Transcript roles protocol)
    (h : B.along roles tr) :
    EscapeAlong roles protocol G tr := by
  induction protocol using FreeM.rec with
  | pure _ => exact h.elim
  | liftBind a next ih =>
    rcases tr with ⟨x, tr⟩
    by_cases hbad : owner roles a = .receiver ∧ B (.root _) ⟨⟩ x
    · exact Or.inl ⟨hbad.1, hroot, (hsnoc (.root _) ⟨⟩ x).2 (Or.inr hbad)⟩
    · apply Or.inr
      refine ih (roles.toFunB a x) (B.afterFirst roles x)
        (fun pre history => G (.down _ pre) ⟨⟨x, rfl⟩, history⟩)
        (fun pre history y => hsnoc (.down _ pre) ⟨⟨x, rfl⟩, history⟩ y)
        (fun hseen => (hsnoc (.root _) ⟨⟩ x).1 hseen |>.elim hroot hbad) tr ?_
      exact h.resolve_left hbad

private theorem LocalBad.escapeAlong {protocol : FreeM P Unit} (B : LocalBad roles protocol)
    (tr : Generic.Transcript roles protocol)
    (h : B.along roles tr) :
    EscapeAlong roles protocol (fun pre history => LocalBad.seen roles pre history B) tr :=
  LocalBad.escapeAlong_of_snoc roles protocol B (fun pre hist => LocalBad.seen roles pre hist B)
    (B.seen_snoc roles)
    (by simp [LocalBad.seen]) tr h

private theorem KnowledgeStateFunction.escapeAlong_of_badChallengeAlong
    {protocol : FreeM P Unit} {StmtIn : Type} {WitIn : StmtIn → Type}
    {W : StmtIn → Generic.Transcript roles protocol → Type}
    {relIn : (stmt : StmtIn) → WitIn stmt → Prop}
    {validOutput : (stmt : StmtIn) → (tr : Generic.Transcript roles protocol) → W stmt tr → Prop}
    (F : KnowledgeStateFunction roles protocol StmtIn W WitIn relIn validOutput) (stmt : StmtIn)
    (tr : Generic.Transcript roles protocol) (w : W stmt tr)
    (h : F.BadChallengeAlong stmt tr w) :
    EscapeAlong roles protocol
      (fun pre hist => LocalBad.seen roles pre hist (fun pre history x =>
        x ∈ F.badChallenge pre history stmt)) tr := by
  apply LocalBad.escapeAlong
  induction protocol using FreeM.rec generalizing WitIn with
  | pure _ => exact h
  | liftBind a next ih =>
    rcases tr with ⟨x, tr⟩
    rcases (F.badChallengeAlong_liftBind stmt x tr w).mp h with ⟨ho, hbad⟩ | hrest
    · exact Or.inl ⟨ho, _, hbad⟩
    · exact Or.inr (ih (roles.toFunB a x) (F := F.child x) (tr := tr) (w := w) hrest)

end LocalBad

namespace OracleVerifier

open OracleSpec

variable {protocol : OracleProtocolSpec} {StmtIn WitIn StmtOut : Type}
  {inputOracles outputOracles : OracleBundle} {ProverOut : OracleTranscript protocol → Type}
  {V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles}
  {inputRelation : Set ((StmtIn × inputOracles.Data) × WitIn)}
  {draw : QueryImpl (challengeSpec oracleRoles protocol) ProbComp}
  {ε : ChallengeNode oracleRoles protocol → ℝ≥0∞}

/-- Read a unit witness from every accepted verdict, independent of the prover's output. -/
def acceptanceDecoder :
    Extractor.OutputDecoder (roles := oracleRoles) (ProverOut := ProverOut)
      (WitOut := fun (_ : OracleTranscript protocol) => Unit) (Output StmtOut outputOracles)
      Unit where
  claim := fun _ _ => none
  witness := fun _ _ _ => some ()
  convert := fun _ _ _ => ()

/-- For an oracle verifier with no output witness, fresh draws turn node-indexed round-by-round
knowledge soundness into classical straight-line knowledge soundness. The extractor reads a
single accepted transcript, without rewinding or querying any additional oracles. The theorem
does not bound the extractor's running time. -/
theorem classicalKnowledgeSoundness_of_rbrKnowledgeSoundnessOfNodes
    (h : V.rbrKnowledgeSoundnessOfNodes (W := fun _ _ => Unit)
      (fun stmt w => (stmt, w) ∈ inputRelation) (fun _ _ _ _ => True) draw ε) :
    V.classicalKnowledgeSoundness (.ofStateless draw) inputRelation Set.univ
      (acceptanceDecoder (ProverOut := ProverOut))
      (⨆ path : Path protocol, ∑ c ∈ challengeNodesOn oracleRoles protocol path, ε c) := by
  obtain ⟨F, hF⟩ :=
    (V.rbrKnowledgeSoundnessOfNodes_iff_nodes _ _ draw ε).mp h
  let D := acceptanceDecoder (ProverOut := ProverOut) (StmtOut := StmtOut)
    (outputOracles := outputOracles)
  let E : Extractor.OracleStraightLine protocol (StmtIn × inputOracles.Data) WitIn
      (fun _ => Unit) := fun stmt tr w => OptionT.mk (pure (F.extractAlong stmt tr w))
  apply (V.classicalKnowledgeSoundness_iff (.ofStateless draw) inputRelation Set.univ D _).mpr
  refine ⟨E, ?_⟩
  simp only [classicalStraightLine, classicalModel,
    AdversaryModel.knowledgeSoundnessWith_ofFamily_iff]
  intro stmt p
  refine ⟨V.classicalStraightLine_marginal WitIn (.ofStateless draw) D.reader E stmt p,
    le_rfl, ?_⟩
  let spec := unifSpec + challengeSpec oracleRoles protocol
  let Obs := Outcome oracleRoles protocol ProverOut (OracleVerifier.Output StmtOut outputOracles)
  let k : (tr : OracleTranscript protocol) → ProverOut tr → OracleComp spec (Obs × Option WitIn) :=
    fun tr out => pure (⟨tr, out, V.decisionOn stmt tr⟩,
      if (V.decisionOn stmt tr).isSome then F.extractAlong stmt tr () else none)
  have hread (tr : OracleTranscript protocol) (out : ProverOut tr)
      (verdict : Option (Output StmtOut outputOracles)) :
      let obs : Obs := ⟨tr, out, verdict⟩
      Prod.mk obs <$> (match h : obs.2.2 with
        | none => pure none
        | some t => (D.reader obs t h).elim (pure none) (fun out =>
            OracleComp.liftComp (E stmt obs.1 out).run spec)) =
        pure (obs, if verdict.isSome then F.extractAlong stmt tr () else none) := by
    cases verdict <;> simp [D, acceptanceDecoder, E, Extractor.OutputDecoder.reader]
  have hrun : V.extractionGame D.reader E stmt p =
      TwoParty.Lens.run protocol (p.simulate ⟨fun q => liftM (spec.query (.inl q))⟩)
        (sampler oracleRoles protocol fun c => liftM (spec.query (.inr c))) >>=
        fun r => k r.1 r.2.1 := by
    unfold extractionGame
    rw [OracleVerifier.run_eq, bind_assoc]
    apply bind_congr
    intro r
    simp only [LawfulMonad.pure_bind]
    exact hread r.1 r.2.1 (V.decisionOn stmt r.1)
  let : MeasurableSpace (Obs × Option WitIn) := ⊤
  rw [experiment_ofStateless, hrun, ← prEvent_eq_evalDist_of_discrete]
  let B : LocalBad oracleRoles protocol := fun pre hist x =>
    x ∈ F.badChallenge pre hist stmt
  refine prEvent_run_le (QueryImpl.id' unifSpec + draw)
    (fun z : Obs × Option WitIn =>
      D.judgement.valid Set.univ z.1 ∧ ∀ wit ∈ z.2, (stmt, wit) ∉ inputRelation) protocol
    (fun pre hist => LocalBad.seen oracleRoles pre hist B) draw ε
    (fun c => liftM (spec.query (.inr c))) k ?_ ?_ ?_ _
  · intro c event
    rw [simulateQ_spec_query]
    rfl
  · intro a next pre ho hist
    refine (prEvent_mono _ _ _ (fun x hx => ?_)).trans (hF stmt a next pre ho hist)
    exact ((LocalBad.seen_snoc oracleRoles B pre hist x).1 hx.2).resolve_left hx.1 |>.2
  · intro tr out hne
    classical
    simp only [k, simulateQ_pure, LawfulApplicative.map_pure, prEvent_pure_prop]
    refine ite_eq_right_iff.mpr fun he => ?_
    obtain ⟨t, ht, _⟩ := he.1
    change V.decisionOn stmt tr = some t at ht
    have hv : V.validAcceptance stmt tr {out | True} := ⟨t, ht, trivial⟩
    have hf : ∀ w ∈ F.extractAlong stmt tr (), (stmt, w) ∉ inputRelation := by
      simpa only [ht, Option.isSome_some, Bool.true_eq, ite_true] using he.2
    exact (hne (F.escapeAlong_of_badChallengeAlong oracleRoles stmt tr ()
      (F.extraction_failure_implies_badChallengeAlong stmt tr () hv hf))).elim

end OracleVerifier

end Interactive
