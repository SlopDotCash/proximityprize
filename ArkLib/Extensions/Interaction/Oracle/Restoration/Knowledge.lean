/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 7cd7828303ca4077dcad586709e604a062d9b57e.
-/
module

public import ArkLib.Extensions.Interaction.Oracle.Restoration.Path
public import VCVio.CryptoFoundations.RoundByRound
public import VCVio.OracleComp.QueryTracking.RandomOracle.FreshQuery

/-!
# Fixed-round messages and restoration keys

The extractor follows an actual path backwards. The hash key retains input, salts and prover
messages. Challenges are reconstructed from the same table, so each key has a well-defined
local error before resampling its own response.
-/

@[expose] public section

universe w

namespace Interaction.Oracle.Security

open Interaction.Oracle.TypeTree PFunctor.FreeM

/-- A witness carrier and its knowledge predicate at one concrete transcript prefix.
The carrier may be empty; existence of witnesses is never assumed by the extraction theory. -/
structure KnowledgeState where
  Witness : Type w
  holds : Witness → Prop

/-- Equality of knowledge states transports both the witness carrier and its predicate. -/
theorem KnowledgeState.holds_cast {first second : KnowledgeState.{w}} (same : first = second)
    (witness : second.Witness) : first.holds (same.symm ▸ witness) ↔ second.holds witness := by
  cases same
  rfl

/-- Total backward witness maps on actual messages, supplied independently of knowledge.
Each child retains its own witness type and predicate. At oracle nodes that type may depend on
the concrete payload even though the structural branch is `PUnit`. Maps from an inhabited later
carrier to an empty earlier carrier cannot be supplied; that is an explicit extraction premise.
The maps are Lean functions with no cost bound, and need not be computable. -/
def RoundExtractor : (tree : Oracle.TypeTree.{0}) → KnowledgeState.{w} → Type (w+1)
  | .done, _ => PUnit
  | .public Moves next, state =>
      (move : Moves) → (after : KnowledgeState.{w}) ×
        ((after.Witness → state.Witness) × RoundExtractor (next move) after)
  | .oracle Messages next, state =>
      (message : Messages) → (after : KnowledgeState.{w}) ×
        ((after.Witness → state.Witness) × RoundExtractor (next PUnit.unit) after)

namespace RoundExtractor

/-- The witness carrier and predicate at the terminal prefix of this actual path. -/
def terminalState : {tree : Oracle.TypeTree.{0}} → {state : KnowledgeState.{w}} →
    RoundExtractor tree state → tree.ExecutionPath → KnowledgeState.{w}
  | .done, state, _, _ => state
  | .public _ _, _, extractor, path => terminalState (extractor path.1).2.2 path.2
  | .oracle _ _, _, extractor, path => terminalState (extractor path.1).2.2 path.2

/-- Execute the named backward extractor on the supplied complete path and terminal witness.
The algorithm applies the supplied maps and neither decides knowledge nor selects a witness. -/
def extractWitness : {tree : Oracle.TypeTree.{0}} → {state : KnowledgeState.{w}} →
    (extractor : RoundExtractor tree state) → (path : tree.ExecutionPath) →
    (terminalState extractor path).Witness → state.Witness
  | .done, _, _, _, witness => witness
  | .public _ _, _, extractor, path, witness =>
      (extractor path.1).2.1 (extractWitness (extractor path.1).2.2 path.2 witness)
  | .oracle _ _, _, extractor, path, witness =>
      (extractor path.1).2.1 (extractWitness (extractor path.1).2.2 path.2 witness)

/-- Prover messages preserve knowledge after applying their named witness map. -/
def IsProverPreserving : {tree : Oracle.TypeTree.{0}} → {state : KnowledgeState.{w}} →
    RoundExtractor tree state → tree.RoleDecoration → Prop
  | .done, _, _, _ => True
  | .public _ _, state, extractor, roles =>
      (∀ move, roles.1 = .sender → ∀ witness,
        (extractor move).1.holds witness → state.holds ((extractor move).2.1 witness)) ∧
      ∀ move, IsProverPreserving (extractor move).2.2 (roles.2 move)
  | .oracle _ _, state, extractor, roles =>
      (∀ message witness, (extractor message).1.holds witness →
        state.holds ((extractor message).2.1 witness)) ∧
      ∀ message, IsProverPreserving (extractor message).2.2 (roles.2 PUnit.unit)

/-- A bad verifier challenge on this actual path, using the witness extracted from its
actual suffix. No existential witness is selected from a knowledge-state proof. -/
def BadChallengeOnPath : {tree : Oracle.TypeTree.{0}} → {state : KnowledgeState.{w}} →
    (extractor : RoundExtractor tree state) → tree.RoleDecoration →
    (path : tree.ExecutionPath) → (terminalState extractor path).Witness → Prop
  | .done, _, _, _, _, _ => False
  | .public _ _, state, extractor, roles, path, witness =>
      (roles.1 = .receiver ∧
        ¬ state.holds ((extractor path.1).2.1
          (extractWitness (extractor path.1).2.2 path.2 witness)) ∧
        (extractor path.1).1.holds
          (extractWitness (extractor path.1).2.2 path.2 witness)) ∨
      BadChallengeOnPath (extractor path.1).2.2 (roles.2 path.1) path.2 witness
  | .oracle _ _, _, extractor, roles, path, witness =>
      BadChallengeOnPath (extractor path.1).2.2 (roles.2 PUnit.unit) path.2 witness

/-- A known terminal witness whose extracted input witness is unknown identifies a bad verifier
challenge on that same path, assuming prover preservation. Its later witness is the named suffix
extractor's output, including for dependent witness types and empty protocols. -/
theorem extraction_failure_implies_bad_challenge : {tree : Oracle.TypeTree.{0}} →
    {state : KnowledgeState.{w}} → (extractor : RoundExtractor tree state) →
    (roles : tree.RoleDecoration) → IsProverPreserving extractor roles →
    (path : tree.ExecutionPath) → (witness : (terminalState extractor path).Witness) →
    (terminalState extractor path).holds witness →
    ¬ state.holds (extractWitness extractor path witness) →
    BadChallengeOnPath extractor roles path witness
  | .done, _, _, _, _, _, _, good, bad => (bad good).elim
  | .public _ _, _, extractor, roles, preserving, path, witness, good, bad => by
      by_cases nextGood : (extractor path.1).1.holds
          (extractWitness (extractor path.1).2.2 path.2 witness)
      · refine Or.inl ⟨?_, bad, nextGood⟩
        cases roleEq : roles.1 with
        | sender => exact (bad (preserving.1 path.1 roleEq _ nextGood)).elim
        | receiver => rfl
      · exact Or.inr (extraction_failure_implies_bad_challenge (extractor path.1).2.2
          (roles.2 path.1) (preserving.2 path.1) path.2 witness good nextGood)
  | .oracle _ _, _, extractor, roles, preserving, path, witness, good, bad => by
      have nextBad : ¬ (extractor path.1).1.holds
          (extractWitness (extractor path.1).2.2 path.2 witness) :=
        fun nextGood => bad (preserving.1 path.1 _ nextGood)
      exact extraction_failure_implies_bad_challenge (extractor path.1).2.2
        (roles.2 PUnit.unit) (preserving.2 path.1) path.2 witness good nextBad

/-- The local event has its eventual witness inside the probability. -/
def badChallenge {Moves : Type} {next : Moves → Oracle.TypeTree.{0}}
    {state : KnowledgeState.{w}} (extractor : RoundExtractor (.public Moves next) state)
    (challenge : Moves) : Prop :=
  ∃ witness, ¬ state.holds ((extractor challenge).2.1 witness) ∧
    (extractor challenge).1.holds witness

/-- VCVio's existing event-game interface, specialized to one fixed authored prefix. -/
def localGame {Moves : Type} {next : Moves → Oracle.TypeTree}
    {state : KnowledgeState.{w}} (extractor : RoundExtractor (.public Moves next) state)
    (sample : ProbComp Moves) : _root_.RoundByRound.GameFamily Unit (fun _ => Unit) where
  Result := fun _ => Moves
  sample := fun _ _ => sample
  event := fun _ _ => badChallenge extractor

/-- Fresh-challenge programs and local errors at verifier nodes; prover choices and concrete
oracle messages index every later authored prefix. This metadata does not run a protocol. -/
def ChallengeSchedule : (tree : Oracle.TypeTree.{0}) → tree.RoleDecoration → Type
  | .done, _ => PUnit
  | .public Moves next, roles =>
      (match roles.1 with
        | .sender => PUnit.{1}
        | .receiver => ProbComp Moves × ENNReal) ×
      ((move : Moves) → ChallengeSchedule (next move) (roles.2 move))
  | .oracle Messages next, roles =>
      (message : Messages) → ChallengeSchedule (next PUnit.unit) (roles.2 PUnit.unit)

/-- Every authored verifier prefix has the stated local bound, including prefixes with zero
probability in ordinary execution. The sampled challenge is fresh at that fixed prefix. -/
def IsLocallyBounded : {tree : Oracle.TypeTree.{0}} → {state : KnowledgeState.{w}} →
    (extractor : RoundExtractor tree state) → (roles : tree.RoleDecoration) →
    ChallengeSchedule tree roles → Prop
  | .done, _, _, _, _ => True
  | .public _ _, _, extractor, ⟨.sender, roles⟩, schedule =>
      ∀ move, IsLocallyBounded (extractor move).2.2 (roles move) (schedule.2 move)
  | .public _ _, _, extractor, ⟨.receiver, roles⟩, schedule =>
      (localGame extractor schedule.1.1).IsBounded (fun _ => schedule.1.2) ∧
      ∀ move, IsLocallyBounded (extractor move).2.2 (roles move) (schedule.2 move)
  | .oracle _ _, _, extractor, roles, schedule =>
      ∀ message, IsLocallyBounded (extractor message).2.2 (roles.2 PUnit.unit) (schedule message)

end RoundExtractor

end Interaction.Oracle.Security

open Interaction.Oracle Interaction.TwoParty OracleComp OracleSpec
open Interaction.Oracle.TypeTree

namespace Interaction.Oracle.Security.StateRestoration

/-- One fixed round: a prover oracle message, its permitted interface, and a uniform challenge. -/
structure Round where
  Message : Type
  Challenge : Type
  interface : OracleInterface Message
  decEqMessage : DecidableEq Message
  finiteMessage : Finite Message
  finiteChallenge : Finite Challenge
  nonemptyChallenge : Nonempty Challenge
  sampleChallenge : SampleableType Challenge

attribute [instance] Round.decEqMessage Round.finiteMessage Round.finiteChallenge
  Round.nonemptyChallenge Round.sampleChallenge

/-- The fixed presentation uses oracle-message and public-receiver nodes. -/
def protocol : List Round → Protocol
  | [] => .done
  | round :: rounds => .oracleWith round.Message round.interface
      (.public .receiver round.Challenge (fun _ => protocol rounds))

/-- Every execution path of a fixed-round protocol visits `2 * rounds.length` authored nodes. -/
@[simp] theorem length_executionPath_protocol : (rounds : List Round) →
    (path : (protocol rounds).tree.ExecutionPath) → path.length = 2 * rounds.length
  | [], _ => rfl
  | _ :: rounds, path => by
      change TypeTree.ExecutionPath.length path.2.2 + 1 + 1 = 2 * (rounds.length + 1)
      rw [length_executionPath_protocol rounds path.2.2]
      omega

/-- Salted keys encode the round by their depth and retain each message and salt through that round.
No earlier verifier response is part of a key. -/
@[reducible] def Key (Input Salt : Type) : List Round → Type
  | [] => Empty
  | round :: rounds => (Input × round.Message × Salt) ⊕
      (round.Message × Salt × Key Input Salt rounds)

namespace Key

variable {Input Salt : Type}

/-- The first round key for this input, prover message, and salt. -/
@[match_pattern, reducible] def here {round : Round} {rounds : List Round}
    (z : Input) (message : round.Message) (salt : Salt) : Key Input Salt (round :: rounds) :=
  Sum.inl ⟨z, message, salt⟩

/-- A later round key, retaining this earlier prover message and salt. -/
@[match_pattern, reducible] def later {round : Round} {rounds : List Round}
    (message : round.Message) (salt : Salt) (key : Key Input Salt rounds) :
    Key Input Salt (round :: rounds) := Sum.inr ⟨message, salt, key⟩

instance instDecidableEq [DecidableEq Input] [DecidableEq Salt] :
    (rounds : List Round) → DecidableEq (Key Input Salt rounds)
  | [] => inferInstanceAs (DecidableEq Empty)
  | round :: rounds =>
      letI := instDecidableEq rounds
      inferInstanceAs (DecidableEq ((Input × round.Message × Salt) ⊕
        (round.Message × Salt × Key Input Salt rounds)))

/-- Recover the input selected in the complete salted key. -/
def input : {rounds : List Round} → Key Input Salt rounds → Input
  | [], key => nomatch key
  | _ :: _, .inl (z, _, _) => z
  | _ :: _, .inr (_, _, key) => key.input

/-- The answer type is the challenge alphabet of the key's round. -/
@[reducible] def Challenge : {rounds : List Round} → Key Input Salt rounds → Type
  | [], key => nomatch key
  | round :: _, .inl _ => round.Challenge
  | _ :: _, .inr (_, _, key) => key.Challenge

/-- Rounds following the challenge addressed by this key. -/
def remaining : {rounds : List Round} → Key Input Salt rounds → List Round
  | [], key => nomatch key
  | _ :: rounds, .inl _ => rounds
  | _ :: _, .inr (_, _, key) => key.remaining

instance {rounds : List Round} (key : Key Input Salt rounds) : Finite key.Challenge := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact round.finiteChallenge
      | inr data => exact ih data.2.2

instance {rounds : List Round} (key : Key Input Salt rounds) : Nonempty key.Challenge := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact round.nonemptyChallenge
      | inr data => exact ih data.2.2

instance {rounds : List Round} (key : Key Input Salt rounds) : SampleableType key.Challenge := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl _ => exact round.sampleChallenge
      | inr data => exact ih data.2.2

end Key

/-- A deterministic complete answer assignment, used to prove properties of cached execution. -/
abbrev Table (Input Salt : Type) (rounds : List Round) :=
  (key : Key Input Salt rounds) → key.Challenge

/-- Reconstruct the pre-challenge extractor using this key's strict ancestor responses. -/
def keyExtractor {Input Salt : Type} : {rounds : List Round} → {state : KnowledgeState.{w}} →
    RoundExtractor (protocol rounds).tree state → (key : Key Input Salt rounds) →
    Table Input Salt rounds →
    (before : KnowledgeState.{w}) ×
      RoundExtractor (.public key.Challenge (fun _ => (protocol key.remaining).tree)) before
  | [], _, _, key, _ => nomatch key
  | _ :: _, _, extractor, .inl (_, message, _), _ =>
      ⟨(extractor message).1, (extractor message).2.2⟩
  | _ :: _, _, extractor, .inr (message, salt, key), table =>
      let challenge := table (Key.here key.input message salt)
      let afterMessage := (extractor message).2.2
      keyExtractor (afterMessage challenge).2.2 key (fun q => table (Key.later message salt q))

/-- Resampling a target key leaves its reconstructed pre-challenge extractor unchanged. -/
theorem keyExtractor_update {Input Salt : Type} {rounds : List Round}
    [DecidableEq Input] [DecidableEq Salt] {state : KnowledgeState.{w}}
    (extractor : RoundExtractor (protocol rounds).tree state)
    (key : Key Input Salt rounds) (table : Table Input Salt rounds) (value : key.Challenge) :
    keyExtractor extractor key (Function.update table key value) =
      keyExtractor extractor key table := by
  classical
  induction rounds generalizing state with
  | nil => exact key.elim
  | cons round rounds ih =>
      cases key with
      | inl data => rfl
      | inr data =>
          rcases data with ⟨message, salt, key⟩
          simp only [keyExtractor]
          have hhere : Function.update table (Key.later message salt key) value
              (Key.here key.input message salt) = table (Key.here key.input message salt) := by
            apply Function.update_of_ne
            simp [Key.here, Key.later]
          rw [hhere]
          have htable : (fun q => Function.update table (Key.later message salt key) value
                (Key.later message salt q)) =
              Function.update (fun q => table (Key.later message salt q)) key value := by
            funext q
            by_cases hq : q = key
            · subst q
              simp
            · simp [Function.update_of_ne hq, Function.update_of_ne
                (show Key.later message salt q ≠ Key.later message salt key by
                  simpa [Key.later] using hq)]
          rw [htable]
          exact ih _ key _ value

/-- Every receiver uses its round's uniform challenge and the same stated local error. -/
def uniformSchedule (error : ENNReal) : (rounds : List Round) →
    RoundExtractor.ChallengeSchedule (protocol rounds).tree (protocol rounds).roles
  | [] => PUnit.unit
  | round :: rounds => fun _ => ⟨⟨$ᵗ round.Challenge, error⟩,
      fun _ => uniformSchedule error rounds⟩

/-- The complete prover-message and salt sequence returned by a restoration adversary. -/
def Messages (Salt : Type) : List Round → Type
  | [] => PUnit
  | round :: rounds => round.Message × Salt × Messages Salt rounds

/-- The restoration oracle answers each salted key with that round's challenge type. -/
abbrev oracleSpec (Input Salt : Type) (rounds : List Round) : OracleSpec (Key Input Salt rounds) :=
  OracleSpec.ofFn Key.Challenge

/-- Route a suffix key through the retained first prover message and salt. -/
def prependQuery {Input Salt : Type} {round : Round} {rounds : List Round}
    (message : round.Message) (salt : Salt) :
    QueryImpl (oracleSpec Input Salt rounds)
      (OracleComp (oracleSpec Input Salt (round :: rounds))) :=
  ⟨fun key => liftM ((oracleSpec Input Salt (round :: rounds)).query (Key.later message salt key))⟩

/-- Complete the selected transcript by reading all challenges from the same restoration oracle. -/
def complete {Input Salt : Type} : (rounds : List Round) → Input → Messages Salt rounds →
    OracleComp (oracleSpec Input Salt rounds) (protocol rounds).tree.ExecutionPath
  | [], _, _ => pure PUnit.unit
  | round :: rounds, z, (message, salt, messages) => do
      let challenge ← liftM ((oracleSpec Input Salt (round :: rounds)).query
        (Key.here z message salt))
      let path ← simulateQ (prependQuery message salt) (complete rounds z messages)
      pure ⟨message, ⟨challenge, path⟩⟩

/-- The existing execution path reconstructed from a deterministic challenge table. -/
def completedPath {Input Salt : Type} : (rounds : List Round) → Input →
    Messages Salt rounds → Table Input Salt rounds → (protocol rounds).tree.ExecutionPath
  | [], _, _, _ => PUnit.unit
  | _ :: rounds, z, (message, salt, messages), table =>
      ⟨message, ⟨table (Key.here z message salt),
        completedPath rounds z messages (fun q => table (Key.later message salt q))⟩⟩

/-- The actual challenge keys read when completing this selected message sequence. -/
def completionKeys {Input Salt : Type} : (rounds : List Round) → Input →
    Messages Salt rounds → List (Key Input Salt rounds)
  | [], _, _ => []
  | _ :: rounds, z, (message, salt, messages) =>
      Key.here z message salt ::
        (completionKeys rounds z messages).map (Key.later message salt)

/-- Deterministic execution of completion returns exactly the reconstructed path. -/
theorem complete_eval {Input Salt : Type} (rounds : List Round) (z : Input)
    (messages : Messages Salt rounds) (table : Table Input Salt rounds) :
    evalWithAnswerFn (QueryImpl.ofFn table) (complete rounds z messages) =
      completedPath rounds z messages table := by
  induction rounds with
  | nil => rfl
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query,
        QueryImpl.ofFn_apply, evalWithAnswerFn_simulateQ, prependQuery,
        completedPath]
      exact congrArg (fun path => (⟨message, ⟨table (Key.here z message salt), path⟩⟩ :
          (protocol (round :: rounds)).tree.ExecutionPath))
        (ih messages (fun q => table (Key.later message salt q)))

/-- The completion-key list is the projection of the actual oracle query log. -/
theorem complete_log_keys {Input Salt : Type} (rounds : List Round) (z : Input)
    (messages : Messages Salt rounds) (table : Table Input Salt rounds) :
    (tableQueryLog (complete rounds z messages) table).map Sigma.fst =
      completionKeys rounds z messages := by
  induction rounds with
  | nil => simp [complete, completionKeys, protocol, Protocol.done]
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      simp only [complete, protocol, Protocol.oracleWith, Protocol.public, tableQueryLog_bind,
        tableQueryLog_pure, List.append_nil, tableQueryLog_simulateQ, prependQuery,
        evalWithAnswerFn_liftM_query, QueryImpl.ofFn_apply, tableQueryLog_query,
        List.singleton_append, List.map_cons, ← List.map_eq_flatMap, List.map_map,
        Function.comp_def, completionKeys]
      congr 1
      simpa only [List.flatMap_singleton, List.map_map, Function.comp_def] using
        congrArg (List.map (Key.later message salt))
          (ih messages (fun q => table (Key.later message salt q)))

/-- Every completion access refers to the adversary's selected input. -/
theorem completionKeys_input {Input Salt : Type} (rounds : List Round) (z : Input)
    (messages : Messages Salt rounds) (key : Key Input Salt rounds)
    (hkey : key ∈ completionKeys rounds z messages) : key.input = z := by
  induction rounds with
  | nil => exact key.elim
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      rcases List.mem_cons.mp hkey with h | h
      · subst key; rfl
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
        exact ih messages q hq

/-- A bad challenge on the completed path is a bad key in its actual completion log. -/
theorem badChallengeOnPath_completion {Input Salt : Type} {rounds : List Round}
    {state : KnowledgeState.{w}} (extractor : RoundExtractor (protocol rounds).tree state)
    (z : Input) (messages : Messages Salt rounds) (table : Table Input Salt rounds)
    (witness : (extractor.terminalState (completedPath rounds z messages table)).Witness)
    (bad : extractor.BadChallengeOnPath (protocol rounds).roles
      (completedPath rounds z messages table) witness) :
    ∃ key ∈ completionKeys rounds z messages,
      RoundExtractor.badChallenge (keyExtractor extractor key table).2 (table key) := by
  induction rounds generalizing state with
  | nil => exact bad.elim
  | cons round rounds ih =>
      rcases messages with ⟨message, salt, messages⟩
      rcases bad with bad | bad
      · refine ⟨Key.here z message salt, List.mem_cons_self, ?_⟩
        exact ⟨_, bad.2.1, bad.2.2⟩
      · obtain ⟨key, hkey, hb⟩ := ih
          ((extractor message).2.2 (table (Key.here z message salt))).2.2
          messages (fun q => table (Key.later message salt q)) witness bad
        refine ⟨Key.later message salt key,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨key, hkey, rfl⟩), ?_⟩
        have hz := completionKeys_input rounds z messages key hkey
        simp only [keyExtractor]
        rw [hz]
        exact hb

instance Key.instFinite {Input Salt : Type} [Finite Input] [Finite Salt] :
    (rounds : List Round) → Finite (Key Input Salt rounds)
  | [] => inferInstanceAs (Finite Empty)
  | round :: rounds =>
      letI : Finite (Key Input Salt rounds) := Key.instFinite (Input := Input) (Salt := Salt) rounds
      inferInstanceAs (Finite ((Input × round.Message × Salt) ⊕
        (round.Message × Salt × Key Input Salt rounds)))

/-- A permitted-input key at which some later witness fails backward knowledge preservation. -/
def badKey {Input Salt : Type} {rounds : List Round}
    (state : Input → KnowledgeState.{w})
    (extractor : (z : Input) → RoundExtractor (protocol rounds).tree (state z))
    (Z : Set Input) (key : Key Input Salt rounds) (table : Table Input Salt rounds) : Prop :=
  key.input ∈ Z ∧
    RoundExtractor.badChallenge (keyExtractor (extractor key.input) key table).2 (table key)

end Interaction.Oracle.Security.StateRestoration
