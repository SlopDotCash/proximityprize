/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Extensions.OracleReduction.FiatShamir.Basic

open OracleComp OracleSpec ProtocolSpec

/-!
# The transformed Fiat–Shamir run and the honest execution

Specialize the canonical compiler to deterministic unit salt. Both programs send the same
proof message, compute the same prover output and reconstruct the same verifier transcript.
The one-message protocol has no challenge queries.
-/

namespace Reduction
variable {n : ℕ} {ι : Type} {oSpec : OracleSpec ι} {StmtIn WitIn StmtOut WitOut : Type}
  {pSpec : ProtocolSpec n} [VCVCompatible StmtIn] [∀ i, SampleableType (pSpec.Challenge i)]
  [∀ i, VCVCompatible (pSpec.Challenge i)]

attribute [local instance] fiatShamirChallengeOracleInterface

/-- Lift a possibly failing verifier into a larger signature, preserving its rejection branch. -/
private theorem lift_run_getM_bind {ι τ : Type} {spec : OracleSpec ι}
    {superSpec : OracleSpec τ} [MonadLift (OracleQuery spec) (OracleQuery superSpec)]
    {α β : Type} (V : OptionT (OracleComp spec) α)
    (k : α → OptionT (OracleComp superSpec) β) :
    ((liftM V.run : OptionT (OracleComp superSpec) (Option α)) >>= fun o =>
      o.getM >>= k) = ((liftM V : OptionT (OracleComp superSpec) α) >>= k) := by
  apply OptionT.ext
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM]
  change (liftComp (V.run >>= fun o => pure (some o)) superSpec >>= _) =
    (liftComp V.run superSpec >>= _)
  rw [liftComp_bind, bind_assoc]
  apply bind_congr
  intro o
  cases o <;> simp [Option.getM]

set_option maxHeartbeats 1000000 in
theorem fiatShamir_run_eq_honestExecution_holds
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmtIn : StmtIn) (witIn : WitIn) :
    fiatShamir_run_eq_honestExecution R stmtIn witIn := by
  unfold fiatShamir_run_eq_honestExecution
  rw [fiatShamir_run_eq_oneMessage]
  unfold fiatShamirHonestExecution
  simp only [Reduction.fiatShamir_eq_components, Prover.fiatShamir,
    Prover.fiatShamirWithContext, Prover.compileFiatShamirWith, CanonicalFS.compileProof,
    ProtocolSpec.MessagesUpTo.toMessages, id_eq, Verifier.run, liftM_bind, liftM_pure,
    bind_assoc, pure_bind]
  apply bind_congr
  intro x
  apply bind_congr
  intro y
  exact lift_run_getM_bind (R.verifier.verifyFiatShamir stmtIn stmtIn x.1) _

/-- **The basic Fiat-Shamir challenge-collapse residual is DISCHARGED**: the syntactic
run-equality above feeds the named constructor. -/
theorem fiatShamir_runCollapseResidual_holds
    {σ : Type}
    (impl : QueryImpl (oSpec + fsChallengeOracle StmtIn pSpec) (StateT σ ProbComp))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmtIn : StmtIn) (witIn : WitIn) :
    fiatShamir_runCollapseResidual impl R stmtIn witIn :=
  fiatShamir_runCollapseResidual_of_run_eq_honestExecution impl R stmtIn witIn
    (fiatShamir_run_eq_honestExecution_holds R stmtIn witIn)

end Reduction

-- Axiom audit: must report only [propext, Classical.choice, Quot.sound] (no sorryAx).
#print axioms Reduction.fiatShamir_run_eq_honestExecution_holds
#print axioms Reduction.fiatShamir_runCollapseResidual_holds
