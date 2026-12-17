/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 7cd7828303ca4077dcad586709e604a062d9b57e.
-/
module

public import ArkLib.Extensions.Interaction.Oracle.Restoration.Execution
public import ArkLib.Extensions.Interaction.Oracle.Restoration.Knowledge
public import VCVio.OracleComp.QueryTracking.CostModel
public import PolyFun.Interaction.TwoParty.Strategy

/-!
# Restoration replay and round-specific error charges

Pair the scripted prover with a restricted verifier on the completed path. The randomized
restoration game uses this equality to identify the observed terminal output.
-/

@[expose] public section

open Interaction.Oracle Interaction.TwoParty OracleComp OracleSpec
open Interaction.Oracle.TypeTree

universe u

namespace Interaction.Oracle

/-- Mapping a counterpart output maps the same output returned by the ordinary paired runner. -/
theorem run_counterpart_mapOutput {m : Type u → Type u} [Monad m] [LawfulMonad m]
    {tree : Interaction.TypeTree.{u}} {roles : TwoParty.RoleDecoration tree}
    {OutP A B : tree.Path → Type u}
    (f : (path : tree.Path) → A path → B path)
    (prover : StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.focal
      tree roles OutP)
    (verifier : StrategyOver (SyntaxOver.TwoParty.pairedTypeTree m) Participant.counterpart
      tree roles A) :
    TwoParty.run tree roles prover (StrategyOver.TwoParty.Counterpart.mapOutput f verifier) =
      (fun result => ⟨result.1, result.2.1, f result.1 result.2.2⟩) <$>
        TwoParty.run tree roles prover verifier := by
  simpa only [StrategyOver.TwoParty.Focal.mapOutput_id] using
    (TwoParty.run_mapOutput_mapOutput (fun _ out => out) f prover verifier)

end Interaction.Oracle

namespace Interaction.Oracle.Security.StateRestoration

/-- Actual ambient challenge programs, followed by their public-response-dependent continuation.
This is verifier authoring data; execution uses the existing interpreter. -/
def ChallengePrograms {ι : Type} (ambient : OracleSpec ι) : List Round → Type
  | [] => PUnit
  | round :: rounds => OracleComp ambient round.Challenge ×
      (round.Challenge → ChallengePrograms ambient rounds)

/-- Forward ambient challenge queries into the ambient side of the restricted signature. -/
def ambientQueries {ι : Type} (ambient : OracleSpec ι) (access : PFunctor) :
    QueryImpl ambient (OracleComp (ambient + ofPFunctor access)) :=
  ⟨fun q => liftM ((ambient + ofPFunctor access).query (Sum.inl q))⟩

/-- Forward source-only terminal queries into the accumulated input/message access. -/
def sourceQueries {ι : Type} (ambient : OracleSpec ι) (access : PFunctor) :
    QueryImpl (ofPFunctor access) (OracleComp (ambient + ofPFunctor access)) :=
  ⟨fun q => liftM ((ambient + ofPFunctor access).query (Sum.inr q))⟩

/-- Restricted verifier: oracle receives are pure; each public challenge is the supplied
ambient program. No concrete oracle payload is available to authoring. -/
def challengeFragment {ι : Type} (ambient : OracleSpec ι) : (rounds : List Round) →
    (initial : PFunctor) → ChallengePrograms ambient rounds →
    Verifier.Fragment ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial (fun _ => Unit)
  | [], _, _ => ()
  | round :: rounds, initial, programs =>
      let extended := Access.extend initial round.interface
      pure (do
        let challenge ← simulateQ (ambientQueries ambient extended) programs.1
        pure ⟨challenge, challengeFragment ambient rounds extended (programs.2 challenge)⟩)

/-- Complete the fragment with a deterministic source-only terminal program. It can
query accumulated inputs/messages; ambient randomness is confined to challenge programs. -/
def challengeVerifier {ι : Type} (ambient : OracleSpec ι) (rounds : List Round)
    (initial : PFunctor) (programs : ChallengePrograms ambient rounds)
    (Out : (protocol rounds).tree.BranchPath → Type)
    (terminal : (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (Out p)) :
    Verifier.Strategy ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial Out :=
  Verifier.Fragment.mapOutput ambient (fun p _ =>
    simulateQ (sourceQueries ambient (accessAfter (protocol rounds).tree
      (protocol rounds).oracles initial p)) (terminal p))
    (challengeFragment ambient rounds initial programs)

/-- Fixed message authoring, responding to each public challenge. -/
def messageProver {ι : Type} {Salt : Type} (ambient : OracleSpec ι) :
    (rounds : List Round) → Messages Salt rounds →
    Prover.Strategy ambient (protocol rounds).tree (protocol rounds).roles (fun _ => Unit)
  | [], _ => ()
  | _ :: rounds, (message, _, messages) =>
      pure ⟨message, fun _ => pure (messageProver ambient rounds messages)⟩

/-- Scripted prover retains every public response in its private output. Salts only select
restoration keys and are never added to the protocol. -/
def scriptedProver {ι : Type} {Salt : Type} (ambient : OracleSpec ι)
    (rounds : List Round) (messages : Messages Salt rounds) :
    Prover.Strategy ambient (protocol rounds).tree (protocol rounds).roles
      (fun _ => (protocol rounds).tree.BranchPath) :=
  StrategyOver.TwoParty.Focal.mapOutput
    (fun path _ => (ExecutionPath.ofTypeTreePath path).toBranchPath)
    (messageProver ambient rounds messages)

/-- Replay data reads only challenges from the path already obtained by completion. -/
def pathPrograms {ι : Type} (ambient : OracleSpec ι) : (rounds : List Round) →
    (protocol rounds).tree.ExecutionPath → ChallengePrograms ambient rounds
  | [], _ => PUnit.unit
  | _ :: rounds, path => ⟨pure path.2.1, fun _ => pathPrograms ambient rounds path.2.2⟩

/-- Concrete oracle messages match the selected restoration messages; salts have no role in the
protocol. -/
def MatchesMessages {Salt : Type} : (rounds : List Round) → Messages Salt rounds →
    (protocol rounds).tree.ExecutionPath → Prop
  | [], _, _ => True
  | _ :: rounds, (message, _, messages), path =>
      path.1 = message ∧ MatchesMessages rounds messages path.2.2

/-- Every path in the actual open completion program has exactly the authored oracle messages. -/
theorem complete_support_matches {Input Salt : Type} (rounds : List Round) (z : Input)
    (messages : Messages Salt rounds) (path : (protocol rounds).tree.ExecutionPath)
    (supported : path ∈ support (complete rounds z messages)) :
    MatchesMessages rounds messages path := by
  induction rounds with
  | nil => trivial
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete] at supported
      obtain ⟨challenge, _, hs⟩ := OracleComp.mem_support_bind_peel _ _ supported
      obtain ⟨tail, htail, hpure⟩ := OracleComp.mem_support_bind_peel _ _ hs
      have same := OracleComp.eq_of_mem_support_pure _ hpure
      subst path
      exact ⟨rfl, ih messages tail (OracleComp.support_simulateQ_subset _ _ htail)⟩

private theorem simulate_ambientQueries {ι : Type} (ambient : OracleSpec ι) (access : PFunctor)
    (impl : QueryImpl (ofPFunctor access) Id) {α : Type} (program : OracleComp ambient α) :
    simulateQ (Verifier.liftAccessImpl ambient access impl)
      (simulateQ (ambientQueries ambient access) program) = program := by
  rw [← QueryImpl.simulateQ_compose]
  have h : QueryImpl.compose (Verifier.liftAccessImpl ambient access impl)
      (ambientQueries ambient access) = QueryImpl.id' ambient := by
    apply QueryImpl.ext
    intro q
    simp [QueryImpl.compose, ambientQueries]
  rw [h, simulateQ_id']

private theorem simulate_sourceQueries {ι : Type} (ambient : OracleSpec ι) (access : PFunctor)
    (impl : QueryImpl (ofPFunctor access) Id) {α : Type}
    (program : OracleComp (ofPFunctor access) α) :
    simulateQ (Verifier.liftAccessImpl ambient access impl)
      (simulateQ (sourceQueries ambient access) program) =
      pure (evalWithAnswerFn impl program) := by
  rw [← QueryImpl.simulateQ_compose]
  exact (simulateQ_natural impl (MonadHom.pure (OracleComp ambient)) program).symm

/-- The actual terminal observation uses exactly the run's accumulated closing handler. -/
private theorem execute_sourceTerminal {ι : Type} (ambient : OracleSpec ι)
    (rounds : List Round) (initial : PFunctor)
    (impl : QueryImpl (ofPFunctor initial) Id) (programs : ChallengePrograms ambient rounds)
    (OutP : (protocol rounds).tree.ExecutionPath → Type)
    (prover : Prover.Strategy ambient (protocol rounds).tree (protocol rounds).roles OutP)
    (Out : (protocol rounds).tree.BranchPath → Type)
    (terminal : (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (Out p)) :
    executeStrategies ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial impl prover
      (challengeVerifier ambient rounds initial programs Out terminal) =
    (fun result => let path := ExecutionPath.ofTypeTreePath result.1
      ⟨path, result.2.1, evalWithAnswerFn
        (path.closingImpl (protocol rounds).oracles initial impl)
        (terminal path.toBranchPath)⟩) <$>
      TwoParty.run (protocol rounds).tree.toTypeTree
        (RoleDecoration.toTypeTreeRoles (protocol rounds).tree (protocol rounds).roles)
        prover (Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
          (protocol rounds).oracles initial impl (fun _ => Unit)
          (challengeFragment ambient rounds initial programs)) := by
  have interpreted : Verifier.toCounterpart ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial impl Out
      (challengeVerifier ambient rounds initial programs Out terminal) =
    StrategyOver.TwoParty.Counterpart.mapOutput (fun path _ =>
      pure (evalWithAnswerFn ((ExecutionPath.ofTypeTreePath path).closingImpl
        (protocol rounds).oracles initial impl)
        (terminal (ExecutionPath.ofTypeTreePath path).toBranchPath)))
      (Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
        (protocol rounds).oracles initial impl (fun _ => Unit)
        (challengeFragment ambient rounds initial programs)) := by
    unfold Verifier.toCounterpart challengeVerifier
    rw [Verifier.toCounterpartWith_mapOutput]
    simp only [simulate_sourceQueries]
    exact Verifier.toCounterpartWith_finish_eq_mapOutput ambient (protocol rounds).tree
      (protocol rounds).roles (protocol rounds).oracles initial impl (fun _ => Unit)
      (fun p => OracleComp ambient (Out p))
      (fun path actual _ => pure (evalWithAnswerFn actual (terminal path)))
      (challengeFragment ambient rounds initial programs)
  rw [executeStrategies_eq_run, interpreted, run_counterpart_mapOutput]
  simp only [map_eq_pure_bind, bind_assoc]
  apply bind_congr
  intro result
  rfl

/-- The existing paired runner replays the supplied path when concrete messages match. -/
private theorem pathReplay_run {ι Salt : Type} (ambient : OracleSpec ι)
    (rounds : List Round) (initial : PFunctor)
    (impl : QueryImpl (ofPFunctor initial) Id) (messages : Messages Salt rounds)
    (path : (protocol rounds).tree.ExecutionPath) (matched : MatchesMessages rounds messages path) :
    TwoParty.run (protocol rounds).tree.toTypeTree
      (RoleDecoration.toTypeTreeRoles (protocol rounds).tree (protocol rounds).roles)
      (messageProver ambient rounds messages)
      (Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
        (protocol rounds).oracles initial impl (fun _ => Unit)
        (challengeFragment ambient rounds initial (pathPrograms ambient rounds path))) =
      pure ⟨path.toTypeTreePath, (), ()⟩ := by
  induction rounds generalizing initial with
  | nil => cases path; rfl
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      rcases path with ⟨actualMessage, challenge, tail⟩
      rcases matched with ⟨same, matched⟩
      change actualMessage = message at same
      change MatchesMessages rounds messages tail at matched
      subst actualMessage
      simp only [messageProver, pathPrograms, challengeFragment,
        protocol, Protocol.oracleWith, Protocol.public,
        Verifier.toCounterpartValue, Verifier.toCounterpartWith]
      change TwoParty.run
        (.node round.Message (fun _ => .node round.Challenge
          (fun _ => (protocol rounds).tree.toTypeTree)))
        ⟨.sender, fun _ => ⟨.receiver, fun _ => RoleDecoration.toTypeTreeRoles
          (protocol rounds).tree (protocol rounds).roles⟩⟩ _ _ = _
      refine (TwoParty.run_sender (m := OracleComp ambient) (X := round.Message)
        (rest := fun _ => _root_.Interaction.TypeTree.node round.Challenge
          (fun _ => (protocol rounds).tree.toTypeTree))
        (rRest := fun _ => ⟨.receiver, fun _ => RoleDecoration.toTypeTreeRoles
          (protocol rounds).tree (protocol rounds).roles⟩)
        (OutputP := fun _ => Unit) (OutputC := fun _ => Unit)
        (pure ⟨message, fun _ => pure (messageProver ambient rounds messages)⟩)
        (fun actualMessage => pure (pure ⟨challenge,
          Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
            (protocol rounds).oracles (Access.extend initial round.interface)
            (Access.extendImpl initial round.interface impl actualMessage) (fun _ => Unit)
            (challengeFragment ambient rounds (Access.extend initial round.interface)
              (pathPrograms ambient rounds tail))⟩))).trans ?_
      simp only [pure_bind]
      have receiverStep := TwoParty.run_receiver (m := OracleComp ambient) (X := round.Challenge)
        (rest := fun _ => (protocol rounds).tree.toTypeTree)
        (rRest := fun _ => RoleDecoration.toTypeTreeRoles
          (protocol rounds).tree (protocol rounds).roles)
        (OutputP := fun _ => Unit) (OutputC := fun _ => Unit)
        (fun _ => pure (messageProver ambient rounds messages))
        (pure ⟨challenge,
          Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
            (protocol rounds).oracles (Access.extend initial round.interface)
            (Access.extendImpl initial round.interface impl message) (fun _ => Unit)
            (challengeFragment ambient rounds (Access.extend initial round.interface)
              (pathPrograms ambient rounds tail))⟩)
      refine (congrArg (fun computation => do
        let tailOut ← computation
        pure (⟨⟨message, tailOut.1⟩, tailOut.2⟩ :
          (path : _root_.Interaction.TypeTree.Path
            (_root_.Interaction.TypeTree.node round.Message (fun _ =>
              _root_.Interaction.TypeTree.node round.Challenge (fun _ =>
                (protocol rounds).tree.toTypeTree)))) × Unit × Unit)) receiverStep).trans ?_
      simp only [pure_bind]
      simp only [bind_assoc, pure_bind]
      refine (congrArg (fun computation => do
        let tailOut ← computation
        pure (⟨⟨message, ⟨challenge, tailOut.1⟩⟩, tailOut.2⟩ :
          (path : _root_.Interaction.TypeTree.Path
            (_root_.Interaction.TypeTree.node round.Message (fun _ =>
              _root_.Interaction.TypeTree.node round.Challenge (fun _ =>
                (protocol rounds).tree.toTypeTree)))) × Unit × Unit))
        (ih (Access.extend initial round.interface)
          (Access.extendImpl initial round.interface impl message) messages tail matched)).trans ?_
      rfl

/-- Exact path-based replay in the actual executor. The real game has only this completed
path; its verifier never inspects a global response table or makes additional oracle queries. -/
theorem execute_pathReplay {ι Salt : Type} (ambient : OracleSpec ι)
    (rounds : List Round) (initial : PFunctor)
    (impl : QueryImpl (ofPFunctor initial) Id) (messages : Messages Salt rounds)
    (path : (protocol rounds).tree.ExecutionPath) (matched : MatchesMessages rounds messages path)
    (Out : (protocol rounds).tree.BranchPath → Type)
    (terminal : (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (Out p)) :
    executeStrategies ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial impl (scriptedProver ambient rounds messages)
      (challengeVerifier ambient rounds initial (pathPrograms ambient rounds path) Out terminal) =
    pure ⟨path, path.toBranchPath, evalWithAnswerFn
      (path.closingImpl (protocol rounds).oracles initial impl)
      (terminal path.toBranchPath)⟩ := by
  rw [execute_sourceTerminal]
  unfold scriptedProver
  have mapped := TwoParty.run_mapOutput_mapOutput
    (fun path (_ : Unit) => (ExecutionPath.ofTypeTreePath path).toBranchPath)
    (fun _ (out : Unit) => out) (messageProver ambient rounds messages)
    (Verifier.toCounterpartValue ambient (protocol rounds).tree (protocol rounds).roles
      (protocol rounds).oracles initial impl (fun _ => Unit)
      (challengeFragment ambient rounds initial (pathPrograms ambient rounds path)))
  simp only [StrategyOver.TwoParty.Counterpart.mapOutput_id] at mapped
  rw [mapped, pathReplay_run ambient rounds initial impl messages path matched]
  simp only [map_pure]
  congr 1
  rw [ExecutionPath.ofTypeTreePath_toTypeTreePath]

end Interaction.Oracle.Security.StateRestoration

open Interaction.Oracle Interaction.TwoParty OracleComp OracleSpec
open Interaction.Oracle.TypeTree

namespace Interaction.Oracle.Security.StateRestoration

universe w

variable {Input Salt W : Type} {rounds : List Round}

/-- The verifier's actual terminal observation of the closed input and oracle messages. -/
def terminalObservation (initial : PFunctor)
    (impl : Input → QueryImpl (ofPFunctor initial) Id)
    (Out : Input → (protocol rounds).tree.BranchPath → Type)
    (terminal : (z : Input) → (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (Out z p))
    (z : Input) (path : (protocol rounds).tree.ExecutionPath) : Out z path.toBranchPath :=
  evalWithAnswerFn (path.closingImpl (protocol rounds).oracles initial (impl z))
    (terminal z path.toBranchPath)

/-- The supplied output witness is transported by a named equivalence and extracted backwards
through the actual completed path. No valid intermediate witness is selected. -/
def extractInputWitness (state : Input → KnowledgeState.{w})
    (extractor : (z : Input) → RoundExtractor (protocol rounds).tree (state z))
    (terminalWitness : (z : Input) → (path : (protocol rounds).tree.ExecutionPath) →
      W ≃ ((extractor z).terminalState path).Witness)
    (z : Input) (path : (protocol rounds).tree.ExecutionPath) (witness : W) : (state z).Witness :=
  (extractor z).extractWitness path (terminalWitness z path witness)

end Interaction.Oracle.Security.StateRestoration

open Interaction.Oracle Interaction.TwoParty OracleComp OracleSpec
open Interaction.Oracle.TypeTree

namespace Interaction.Oracle.Security.StateRestoration

universe w

variable {Input Salt W : Type} {rounds : List Round}

/-- The terminal program may reject or return an open claim over declared source access. -/
abbrev OracleOutput (initial : PFunctor)
    (Stmt : Input → (protocol rounds).tree.BranchPath → Type)
    {Idx : Input → (protocol rounds).tree.BranchPath → Type}
    {Realization : (z : Input) → (p : (protocol rounds).tree.BranchPath) → Idx z p → Type}
    (family : (z : Input) → (p : (protocol rounds).tree.BranchPath) →
      OracleFamily (Idx z p) (Realization z p))
    (z : Input) (p : (protocol rounds).tree.BranchPath) :=
  Option (OpenClaim
    (ofPFunctor (accessAfter (protocol rounds).tree (protocol rounds).oracles initial p))
    (Stmt z p) (family z p))

/-- Observe the output oracle behavior using the accumulated handler of the completed path. -/
def closedTerminalObservation (initial : PFunctor)
    (impl : Input → QueryImpl (ofPFunctor initial) Id)
    (Stmt : Input → (protocol rounds).tree.BranchPath → Type)
    {Idx : Input → (protocol rounds).tree.BranchPath → Type}
    {Realization : (z : Input) → (p : (protocol rounds).tree.BranchPath) → Idx z p → Type}
    (family : (z : Input) → (p : (protocol rounds).tree.BranchPath) →
      OracleFamily (Idx z p) (Realization z p))
    (terminal : (z : Input) → (p : (protocol rounds).tree.BranchPath) →
      OracleComp (ofPFunctor (accessAfter (protocol rounds).tree
        (protocol rounds).oracles initial p)) (OracleOutput initial Stmt family z p))
    (z : Input) (path : (protocol rounds).tree.ExecutionPath) :
    Option (ClosedClaim (Stmt z path.toBranchPath) (family z path.toBranchPath)) :=
  (terminalObservation initial impl (OracleOutput initial Stmt family) terminal z path).map
    (fun claim => claim.closeWith
      (path.closingImpl (protocol rounds).oracles initial (impl z)))

end Interaction.Oracle.Security.StateRestoration

open Interaction.Oracle Interaction.TwoParty OracleComp OracleSpec
open Interaction.Oracle.TypeTree

namespace Interaction.Oracle.Security.StateRestoration

universe w

/-- A vector of local knowledge errors, indexed in protocol order. -/
abbrev RoundErrors (rounds : List Round) := Fin rounds.length → ENNReal

/-- Every receiver samples its round's uniform challenge with that round's local error. -/
def roundErrorSchedule : (rounds : List Round) → RoundErrors rounds →
    RoundExtractor.ChallengeSchedule (protocol rounds).tree (protocol rounds).roles
  | [], _ => PUnit.unit
  | round :: rounds, errors => fun _ => ⟨⟨$ᵗ round.Challenge, errors 0⟩,
      fun _ => roundErrorSchedule rounds (fun j => errors j.succ)⟩

/-- The charge of a restoration key is the local error at its round. -/
def keyError {Input Salt : Type} : {rounds : List Round} → RoundErrors rounds →
    Key Input Salt rounds → ENNReal
  | [], _, key => nomatch key
  | _ :: _, errors, .inl _ => errors 0
  | _ :: _, errors, .inr (_, _, key) => keyError (fun j => errors j.succ) key

/-- Every key charge is bounded by the maximum round error, including zero or infinite errors. -/
theorem keyError_le_max {Input Salt : Type} {rounds : List Round}
    (errors : RoundErrors rounds) (key : Key Input Salt rounds) :
    keyError errors key ≤ Finset.univ.sup errors := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact Finset.le_sup (Finset.mem_univ (0 : Fin (rounds.length + 1)))
      | inr data =>
          apply (ih (fun j => errors j.succ) data.2.2).trans
          apply Finset.sup_le
          intro j _
          exact Finset.le_sup (Finset.mem_univ j.succ)

/-- All authored-prefix local bounds apply to each key's reconstructed pre-challenge state. -/
theorem keyExtractor_round_bound {Input Salt : Type} {rounds : List Round}
    {state : KnowledgeState.{w}} (extractor : RoundExtractor (protocol rounds).tree state)
    (errors : RoundErrors rounds)
    (bounded : RoundExtractor.IsLocallyBounded extractor (protocol rounds).roles
      (roundErrorSchedule rounds errors))
    (key : Key Input Salt rounds) (table : Table Input Salt rounds) :
    Pr{let response ← $ᵗ key.Challenge}[
      RoundExtractor.badChallenge (keyExtractor extractor key table).2 response] ≤
      keyError errors key := by
  induction rounds generalizing state with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl data =>
          rcases data with ⟨z, message, salt⟩
          exact (_root_.RoundByRound.GameFamily.isBounded_iff _ _).mp
            (bounded message).1 PUnit.unit PUnit.unit
      | inr data =>
          rcases data with ⟨message, salt, key⟩
          exact ih ((extractor message).2.2 (table (Key.here key.input message salt))).2.2
            (fun j => errors j.succ) ((bounded message).2 (table (Key.here key.input message salt)))
            key (fun q => table (Key.later message salt q))

/-- Resampling a key in any background table has bad-event probability at most its round error. -/
theorem badKey_round_resample_bound {Input Salt : Type} {rounds : List Round}
    [DecidableEq Input] [DecidableEq Salt]
    (state : Input → KnowledgeState.{w})
    (extractor : (z : Input) → RoundExtractor (protocol rounds).tree (state z))
    (Z : Set Input) (errors : RoundErrors rounds)
    (bounded : ∀ z ∈ Z, RoundExtractor.IsLocallyBounded (extractor z) (protocol rounds).roles
      (roundErrorSchedule rounds errors))
    (key : Key Input Salt rounds) (table : Table Input Salt rounds) :
    Pr{let response ← $ᵗ key.Challenge}[
      badKey state extractor Z key (Function.update table key response)] ≤ keyError errors key := by
  have hevent : ∀ response, badKey state extractor Z key (Function.update table key response) ↔
      key.input ∈ Z ∧
        RoundExtractor.badChallenge (keyExtractor (extractor key.input) key table).2 response := by
    intro response
    unfold badKey
    rw [keyExtractor_update]
    simp
  simp_rw [hevent]
  by_cases hz : key.input ∈ Z
  · simp only [hz, true_and]
    exact keyExtractor_round_bound (extractor key.input) errors (bounded key.input hz) key table
  · simp only [hz, false_and]
    simp

end Interaction.Oracle.Security.StateRestoration
