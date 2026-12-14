/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Opening
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Interaction.Schedule
public import VCVio.OracleComp.Constructions.SampleableType.Basic

/-!
# Binius64 single-oracle opening in the interactive oracle model

A round sends two sumcheck coefficients, sends a folded oracle if the schedule calls for one,
and then samples the field challenge. The terminal oracle is fixed before the remaining field
challenges and all query indices. The verifier reads it in full at the end; reads of earlier
oracles are restricted to the queried fibers. The terminal word is not a second prover message.
The verifier samples the query indices as one tuple of independent uniform draws, with no
prover move between draws.

## References

* [Binius64 opening verifier][binius64-opening]
* [Binius64 FRI commitment schedule][binius64-schedule]

[binius64-opening]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/basefold/opening.rs
[binius64-schedule]: https://github.com/binius-zk/binius64/blob/487127b4af96f5d0c0bf2c960fcd0c706ef13b11/crates/iop/src/fri/fold.rs
-/

@[expose] public section

namespace Binius.Binius64.Interaction

open Interactive _root_.Interaction OracleComp OracleSpec

/-- The uniform sampler at a challenge node uses either the field or the bounded query index. -/
@[instance_reducible]
def sampleableChallenge {F : Type} [SampleableType F] : (moves : List Move) →
    (node : ChallengeNode oracleRoles (protocolOf F moves)) →
    SampleableType (challengeSpec oracleRoles (protocolOf F moves) node)
  | [], ⟨node, _⟩ => node.elim
  | .polynomial :: _, ⟨.inl _, h⟩ => nomatch h
  | .word _ :: _, ⟨.inl _, h⟩ => nomatch h
  | .fieldChallenge :: _, ⟨.inl _, _⟩ => inferInstanceAs (SampleableType F)
  | .queryChallenge n count :: _, ⟨.inl _, _⟩ =>
    inferInstanceAs (SampleableType (Fin count → Fin (2 ^ n)))
  | .polynomial :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .word _ :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .fieldChallenge :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩
  | .queryChallenge _ _ :: moves, ⟨.inr ⟨_, node⟩, h⟩ => sampleableChallenge moves ⟨node, h⟩

/-- Sample each verifier challenge independently and uniformly from its field or index space. -/
def uniformDraw (F : Type) [SampleableType F] (config : Fri.Config) :
    QueryImpl (challengeSpec oracleRoles (protocol F config)) ProbComp :=
  @challengeQueryImpl _ oracleRoles (protocol F config) (sampleableChallenge (schedule config))

/-- The input oracle is the interleaved Reed–Solomon word. -/
abbrev inputOracle (F : Type) (config : Fri.Config) : OracleBundle :=
  OracleBundle.ofInst (Word F config.logInputLength)

/-- Query index and decoder for one message oracle read in a view. -/
abbrev MessageQuery (F : Type) (moves : List Move)
    (view : ViewTranscript (protocolOf F moves)) :=
  (query : (oracleMessageBundle (protocolOf F moves) view.path).Query) ×
    ((oracleMessageBundle (protocolOf F moves) view.path).spec query → F)

/-- Route a zero-based index in the sent oracle sequence and a symbol index to a query of the
corresponding oracle on the view's path. -/
def messageQuery {F : Type} : (moves : List Move) →
    (view : ViewTranscript (protocolOf F moves)) → ℕ → ℕ → Option (MessageQuery F moves view)
  | [], _, _, _ => none
  | .polynomial :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .fieldChallenge :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .queryChallenge _ _ :: moves, ⟨_, view⟩, round, index => messageQuery moves view round index
  | .word n :: _, ⟨_, _⟩, 0, index =>
    if h : index < 2 ^ n then some ⟨.inl ⟨index, h⟩, id⟩ else none
  | .word _ :: moves, ⟨_, view⟩, round + 1, index =>
    (messageQuery moves view round index).map fun ⟨q, answer⟩ => ⟨.inr q, answer⟩

/-- Query a symbol in the zero-based sequence of folded oracle messages. The input
bundle is part of the query type but does not receive this query. -/
def readFoldedSymbol {F : Type} {moves : List Move} (input : OracleBundle)
    (view : ViewTranscript (protocolOf F moves)) (round index : ℕ) :
    OptionT (OracleComp (pathBundle input (protocolOf F moves) view.path).spec) F :=
  let bundle := pathBundle input (protocolOf F moves) view.path
  match messageQuery moves view round index with
  | none => failure
  | some ⟨q, answer⟩ => OptionT.lift (answer <$> bundle.spec.query (.inr q))

/-- Read a symbol from the input oracle (round zero) or a prover oracle (later rounds). -/
def readSymbol {F : Type} (config : Fri.Config) (view : ViewTranscript (protocol F config))
    (round index : ℕ) :
    OptionT (OracleComp (pathBundle (inputOracle F config) (protocol F config) view.path).spec)
      F := do
  let bundle := pathBundle (inputOracle F config) (protocol F config) view.path
  match round with
  | 0 =>
    if h : index < 2 ^ config.logInputLength then
      OptionT.lift (bundle.spec.query (.inl ⟨index, h⟩))
    else
      failure
  | r + 1 => readFoldedSymbol (inputOracle F config) view r index

variable {F : Type} [CommRing F]

/-- Check the full interactive view using only the prescribed oracle reads. The final word
is read in full from the last sent oracle, not from a new message. -/
def verifier [DecidableEq F] (config : Fri.Config) (twiddle : ℕ → ℕ → F) :
    OracleVerifier (protocol F config) (Opening.Statement F config.challengeCount) Unit
      (inputOracle F config) OracleBundle.empty where
  verify stmt view := do
    let data := viewData (schedule config) view
    let evaluate (challenges : Array F) :=
      stmt.evaluateMultiplier fun i => challenges[i.val]?.getD 0
    let _ ← Opening.verifyQueriesM config twiddle stmt.target evaluate (readSymbol config view)
      data.rounds.toArray data.challenges.toArray data.queries.toArray
    return ()
  outputMap _ _ := OracleMap.toEmpty _

/-- The field challenges and most recent commitment carried by the opening prover. -/
structure ProverState (F : Type) where
  /-- Field challenges received by the opening proper. -/
  challenges : Array F
  /-- The previous word, how many challenges it binds, and its log length. -/
  previous : Option (Array F × ℕ × ℕ)

/-- Compute the prover's next folded word from the challenge prefix and previous word. -/
def nextWord (config : Fri.Config) (twiddle : ℕ → ℕ → F) (input : Array F)
    (state : ProverState F) : Array F :=
  match state.previous with
  | none => Fri.foldInterleaved config.logLength input state.challenges
  | some (word, consumed, logLength) =>
    Fri.foldWord twiddle logLength word (state.challenges.extract consumed state.challenges.size)

/-- The compressed sumcheck message at the next opening index. -/
def sumcheckRoundMessage [BEq F] [LawfulBEq F] {n : ℕ}
    (multiplier witness : (Fin n → Fin 2) → F)
    (index : ℕ) (challenges : Array F) : Sumcheck.RoundMessage F :=
  if h : index < n then
    Sumcheck.honestMessage ⟨index, h⟩ multiplier witness (fun j => challenges[j.val]?.getD 0)
  else ⟨0, 0⟩

/-- Sumcheck round-message specialization for a single-oracle configuration. -/
abbrev roundMessage [BEq F] [LawfulBEq F] (config : Fri.Config)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  sumcheckRoundMessage multiplier witness

omit [CommRing F] in
/-- Run the shared prover schedule with the supplied sumcheck and word computations. -/
def honestStrategyWith (roundMessage : ℕ → Array F → Sumcheck.RoundMessage F)
    (nextWord : ProverState F → Array F) [Zero F] :
    (moves : List Move) → ProverState F →
      OracleProverStrategy unifSpec (protocolOf F moves)
        (fun _ => OracleVerifier.Output Unit OracleBundle.empty × Unit)
  | [], _ => pure (((), ()), ())
  | .polynomial :: moves, state =>
    let msg := roundMessage state.challenges.size state.challenges
    pure ⟨msg, honestStrategyWith roundMessage nextWord moves state⟩
  | .word n :: moves, state =>
    let word := nextWord state
    let next := { state with previous := some (word, state.challenges.size, n) }
    pure ⟨fun i => word[i.val]?.getD 0,
      honestStrategyWith roundMessage nextWord moves next⟩
  | .fieldChallenge :: moves, state =>
    pure fun challenge => honestStrategyWith roundMessage nextWord moves
      { state with challenges := state.challenges.push challenge }
  | .queryChallenge _ _ :: moves, state =>
    pure fun _ => honestStrategyWith roundMessage nextWord moves state

/-- The honest single-oracle prover strategy along the opening schedule. -/
def honestStrategy [BEq F] [LawfulBEq F] (config : Fri.Config)
    (twiddle : ℕ → ℕ → F) (input : Array F)
    (multiplier witness : (Fin config.challengeCount → Fin 2) → F) :=
  honestStrategyWith (roundMessage config multiplier witness) (nextWord config twiddle input)

/-- The Binius64 product-sumcheck opening as an interactive oracle proof. The honest prover
produces each message from the witness and the challenges already received. -/
def oracleProof [DecidableEq F] [BEq F] [LawfulBEq F] (config : Fri.Config)
    (twiddle : ℕ → ℕ → F) :
    OracleProof (protocol F config) (Opening.Statement F config.challengeCount)
      (inputOracle F config) ((Fin config.challengeCount → Fin 2) → F) where
  prover stmt input witness :=
    honestStrategy config twiddle (Array.ofFn input) stmt.multiplier witness
      (schedule config) ⟨#[], none⟩
  verifier := verifier config twiddle

/-- The opening proof uses the same verifier as the standalone interactive opening. -/
theorem oracleProof_verifier [DecidableEq F] [BEq F] [LawfulBEq F] (config : Fri.Config)
    (twiddle : ℕ → ℕ → F) : (oracleProof config twiddle).verifier = verifier config twiddle := by
  unfold oracleProof
  rfl

end Binius.Binius64.Interaction
