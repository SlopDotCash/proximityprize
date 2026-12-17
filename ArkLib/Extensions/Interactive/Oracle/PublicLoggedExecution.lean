/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Mizar-107

Adapted from Verified-zkEVM/ArkLib PR #1697 (073989cad52c4e2258247c76d23bad5ffccef15d).
-/
module

public import ArkLib.Interactive.Oracle.LoggedExecution

/-! # Persistent logged execution with projected public traces -/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec

namespace OracleVerifier

variable {StmtIn : Type} {protocol : OracleProtocolSpec}
  {StmtOut : Type} {inputOracles : OracleBundle}
  {outputOracles : OracleBundle}
  {ProverOut : OracleTranscript protocol → Type}

/-- Run `V.runWithLog` in a persistent runtime and return the logged output, the final runtime
state, and the public surface trace (`trace.publicQueries`). Private coin queries and answers are
excluded from the returned trace. -/
def runtimeRunWithLog {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    OracleComp Import
      (((obs : Outcome oracleRoles protocol ProverOut
          (OracleVerifier.Output StmtOut outputOracles))
        × QueryLog (pathBundle inputOracles protocol (toView protocol obs.1).path).spec) ×
        runtime.State ×
        QueryLog (challengeSpec oracleRoles protocol)) :=
  (fun result => (result.output, result.state, result.trace.publicQueries)) <$>
    runtime.run (V.runWithLog stmt data prover)

/-- `runtimeRunWithLog` initializes the runtime, runs `V.runWithLog` with query logging, and
projects the surface trace to its public queries. -/
theorem runtimeRunWithLog_eq_runState {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        (fun p => (p.1.1, p.2, p.1.2.publicQueries)) <$>
          runtime.impl.runState state (V.runWithLog stmt data prover).withQueryLog := by
  rw [runtimeRunWithLog, StatefulOracle.run_eq, _root_.map_bind]
  refine bind_congr fun state => ?_
  have observed := congrArg
    (fun program => (fun z => (z.1, z.2.1, z.2.2.publicQueries)) <$> program)
    (runtime.runFrom_observe state (V.runWithLog stmt data prover))
  simpa only [Functor.map_map] using observed

/-- Forgetting the public surface trace of `runtimeRunWithLog` gives the stateful run of
`V.runWithLog` with its decision log intact. -/
theorem runtimeRunWithLog_eraseTrace {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    (fun result => (result.1, result.2.1)) <$>
        V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.runWithLog stmt data prover) := by
  rw [runtimeRunWithLog, Functor.map_map, StatefulOracle.run_eq, _root_.map_bind]
  exact bind_congr fun state => runtime.runFrom_eraseTrace state (V.runWithLog stmt data prover)

/-- Forgetting the decision log and the public surface trace of `runtimeRunWithLog` gives the
ordinary stateful run: the runtime's setup, then `run` with the runtime's handler. -/
theorem runtimeRunWithLog_erase {κ : Type} {Import : OracleSpec.{0, 0} κ}
    (V : OracleVerifier protocol StmtIn StmtOut inputOracles outputOracles)
    (runtime : StatefulOracle Import (unifSpec + challengeSpec oracleRoles protocol))
    (stmt : StmtIn) (data : inputOracles.Data)
    (prover : OracleProverStrategy unifSpec protocol ProverOut) :
    (fun result => (result.1.1, result.2.1)) <$>
        V.runtimeRunWithLog runtime stmt data prover =
      runtime.init >>= fun state =>
        runtime.impl.runState state (V.run stmt data prover) := by
  simpa only [runtimeRunWithLog, Functor.map_map] using
    V.runtime_runWithLog_erase runtime stmt data prover

end OracleVerifier
end Interactive
