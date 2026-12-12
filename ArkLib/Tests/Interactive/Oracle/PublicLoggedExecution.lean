/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Mizar-107

Adapted from Verified-zkEVM/ArkLib PR #1697 (073989cad52c4e2258247c76d23bad5ffccef15d).
-/

import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.Oracle.PublicLoggedExecution
import ArkLib.Tests.Interactive.Oracle.LoggedExecution

/-! # Projection and replay of a logged oracle run -/

open PFunctor PFunctor.FreeM Interactive Interaction Interaction.TwoParty.Lens
  OracleComp OracleSpec

namespace Interactive.LoggedExecutionTests

open Interactive.HiddenBitFixture

/-- A prover over private coins that flips a Boolean coin before committing to `guess` and
keeping `secret`. -/
def coinFlipProver (guess : Bool) (secret : Nat) :
    OracleProverStrategy unifSpec bitCombined (fun _ => Nat) :=
  Generic.ProverStrategy.append (s₂ := fun _ => bitSecond)
    (do
      let _ ← ($ᵗ Bool : ProbComp Bool)
      pure fun _ => pure secret)
    (fun _ memory => pure (pure ⟨guess, pure fun _ => pure memory⟩))

/-- A persistent runtime whose imports are uniform coins: setup flips the hidden bit, prover
coin queries forward to the uniform import, and challenge queries use `bitChallenges`. -/
abbrev coinRuntimeUnif : StatefulOracle unifSpec coinFull where
  State := Bool
  init := ($ᵗ Bool : ProbComp Bool)
  impl := ⟨fun
    | .inl n => fun hidden => (·, hidden) <$> liftM (unifSpec.query n)
    | .inr c => fun hidden => pure (bitChallenges hidden c, hidden)⟩

/-- `runtimeRunWithLog` drops private coin draws from the surface trace while keeping the
decision log, runtime state, and public challenge trace intact. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.2.1, result.2.2, result.1.2.length)) <$>
      bitVerifier.runtimeRunWithLog coinRuntime () falseData (coinFlipProver guess secret) =
    (fun hidden => (hidden,
      ([⟨⟨.inl ⟨⟩, rfl⟩, ()⟩,
        ⟨⟨.inr ⟨(), .inr ⟨guess, .inl ⟨⟩⟩⟩, rfl⟩, hidden⟩] :
          QueryLog (challengeSpec oracleRoles bitCombined)), 2))
      <$> (coinSpec.query () : OracleComp coinSpec Bool) := by
  kernel_rfl

/-- `runtimeRunWithLog_eq_runState` relates `runtimeRunWithLog` to `runState` on `withQueryLog`
projected with `publicQueries`. -/
example (guess : Bool) (secret : Nat) :
    bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        (fun p => (p.1.1, p.2, p.1.2.publicQueries)) <$>
          coinRuntimeUnif.impl.runState state
            (bitVerifier.runWithLog () falseData (coinFlipProver guess secret)).withQueryLog :=
  OracleVerifier.runtimeRunWithLog_eq_runState bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- `runtimeRunWithLog_eraseTrace` forgets the public surface trace and keeps the decision log. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.1, result.2.1)) <$>
      bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        coinRuntimeUnif.impl.runState state
          (bitVerifier.runWithLog () falseData (coinFlipProver guess secret)) :=
  OracleVerifier.runtimeRunWithLog_eraseTrace bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- `runtimeRunWithLog_erase` forgets both the decision log and the public surface trace. -/
example (guess : Bool) (secret : Nat) :
    (fun result => (result.1.1, result.2.1)) <$>
      bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver guess secret) =
      coinRuntimeUnif.init >>= fun state =>
        coinRuntimeUnif.impl.runState state
          (bitVerifier.run () falseData (coinFlipProver guess secret)) :=
  OracleVerifier.runtimeRunWithLog_erase bitVerifier coinRuntimeUnif () falseData
    (coinFlipProver guess secret)

/-- Summarize each public challenge draw of `bitCombined` for executable trace comparison. -/
def describeBitChallenge :
    (e : (q : ChallengeNode oracleRoles bitCombined) ×
      challengeSpec oracleRoles bitCombined q) → Nat × Bool
  | ⟨⟨.inl ⟨⟩, _⟩, _⟩ => (0, true)
  | ⟨⟨.inr ⟨_, .inl _⟩, h⟩, _⟩ => nomatch h
  | ⟨⟨.inr ⟨_, .inr ⟨_, .inl ⟨⟩⟩⟩, _⟩, a⟩ => (1, show Bool from a)
  | ⟨⟨.inr ⟨_, .inr ⟨_, .inr ⟨_, n⟩⟩⟩, _⟩, _⟩ => n.elim

-- Executable samples of `runtimeRunWithLog`, including distinct private coin outcomes.
run_cmd do
  let (logged, state, publicTrace) := runImport ((twiceVerifier readBoth).runtimeRunWithLog
    (counter 0 twiceChallenges) () seven (counterProver [5]))
  unless logged.1.2.2.map (·.1) == some [2, 3] && logged.1.2.1.val == 0 &&
      describeTwice _ logged.2 == [("first", 2), ("second", 3)] &&
      (show Nat from state) == 3 && publicTrace.isEmpty do
    throwError "runtimeRunWithLog leaked prover coin queries or altered the counter output"
  let tapeHandler : QueryImpl unifSpec (StateM (List Nat)) := ⟨fun n => do
    match (← get) with
    | d :: rest =>
      set rest
      pure ⟨d % (n + 1), Nat.mod_lt d (Nat.succ_pos n)⟩
    | [] => pure ⟨0, Nat.succ_pos n⟩⟩
  for hiddenCoin in [0, 1] do
    let raw0 := (simulateQ tapeHandler
      (coinRuntimeUnif.run (bitVerifier.runWithLog () falseData (coinFlipProver true 42)))).run'
      [hiddenCoin, 0]
    let raw1 := (simulateQ tapeHandler
      (coinRuntimeUnif.run (bitVerifier.runWithLog () falseData (coinFlipProver true 42)))).run'
      [hiddenCoin, 1]
    unless raw0.trace.fst.map (fun e => (e.1, (e.2 : Fin (e.1 + 1)).val)) == [(1, 0)] &&
        raw1.trace.fst.map (fun e => (e.1, (e.2 : Fin (e.1 + 1)).val)) == [(1, 1)] do
      throwError "raw runtime.run did not record distinct private coin draws"
    let pub0 := (simulateQ tapeHandler
      (bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver true 42))).run'
      [hiddenCoin, 0]
    let pub1 := (simulateQ tapeHandler
      (bitVerifier.runtimeRunWithLog coinRuntimeUnif () falseData (coinFlipProver true 42))).run'
      [hiddenCoin, 1]
    let trace0 := pub0.2.2.map describeBitChallenge
    let trace1 := pub1.2.2.map describeBitChallenge
    unless pub0.1.1.2.1 == 42 && pub1.1.1.2.1 == 42 &&
        pub0.1.2.length == 2 && pub1.1.2.length == 2 &&
        pub0.2.1 == pub1.2.1 &&
        pub0.1.1.2.2.isSome == pub1.1.1.2.2.isSome &&
        trace0 == [(0, true), (1, pub0.2.1)] &&
        trace0 == trace1 do
      throwError "runtimeRunWithLog leaked or altered the trace across private coin outcomes"

end Interactive.LoggedExecutionTests

/-! Check the kernel dependencies of the exported statements. -/
run_cmd do
  for decl in [``Interactive.OracleVerifier.runtimeRunWithLog,
      ``Interactive.OracleVerifier.runtimeRunWithLog_eq_runState,
      ``Interactive.OracleVerifier.runtimeRunWithLog_eraseTrace,
      ``Interactive.OracleVerifier.runtimeRunWithLog_erase] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
