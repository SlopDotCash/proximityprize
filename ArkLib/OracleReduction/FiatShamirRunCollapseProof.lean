/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Master Cryptographer
-/
import ArkLib.Extensions.OracleReduction.FiatShamir.Basic
import ArkLib.OracleReduction.FiatShamir.BasicCompleteness

/-!
# Basic Fiat–Shamir execution equality

The transformed protocol sends one proof message. Its appended challenge oracle has no
possible queries. For any shared stateful handler, simulating the transformed run therefore
agrees exactly with simulating the explicit honest execution. This equality is independent of
collision estimates and the handler's probability distribution.
-/

namespace FiatShamirCollapse

open scoped NNReal ProbabilityTheory
open ProtocolSpec

/-- Reuse the execution equality under the legacy name from issue #116. -/
theorem fiat_shamir_collapse_breakthrough
    {ι : Type} {oSpec : OracleSpec ι}
    {StmtIn : Type} {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type} {WitIn : Type}
    {StmtOut : Type} {ιₛₒ : Type} {OStmtOut : ιₛₒ → Type} {WitOut : Type}
    {n : ℕ} {pSpec : ProtocolSpec n}
    [∀ i, OracleInterface (OStmtIn i)] [∀ i, OracleInterface (pSpec.Message i)]
    [∀ i, SampleableType (pSpec.Challenge i)] [∀ i, VCVCompatible (pSpec.Challenge i)]
    [VCVCompatible StmtIn]
    {σ : Type}
    (impl : QueryImpl (oSpec + ProtocolSpec.fsChallengeOracle StmtIn pSpec)
      (StateT σ ProbComp))
    (R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec)
    (stmtIn : StmtIn) (witIn : WitIn) :
    Reduction.fiatShamir_runCollapseResidual impl R stmtIn witIn :=
  Reduction.fiatShamir_runCollapse impl R stmtIn witIn

end FiatShamirCollapse
