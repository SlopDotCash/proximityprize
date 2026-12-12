/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.ProofSystem.Sumcheck.Spec.SimpleRoundCoherent
import ArkLib.ProofSystem.Sumcheck.Spec.SingleRoundFaithful
import ArkLib.ProofSystem.Sumcheck.Spec.SingleRoundBridge

/-! # Wiring the proven `CubeFiber` into the per-round bridge (#13)

`SingleRoundFaithful.coh_proven` supplies `hRoundFaithful` in `SimpleRoundCoherent.coh_of`.
This proves `LiftContextCoherent` in every round. The historical wrapper for
`(oracleReduction i).toReduction = reduction i` now needs only `hSimpleBridge`,
the simple-round equality `Simple.oracleReduction.toReduction = Simple.reduction`.

That remaining premise holds: it is canonical ArkLib's `Simple.oracleReduction_eq_reduction`, since
both `Simple.oracleVerifier` and `Simple.verifier` read the prover message. The per-round bridge
also holds directly, without this coherence, as
`SingleRound.oracleReduction_toReduction_eq_reduction`
(`Logup/Security/BridgeAndAppendResiduals.lean`);
the hypotheses of `singleRound_toReduction_eq_reduction_of` are no longer used by its proof. -/

open OracleComp OracleSpec ProtocolSpec
namespace Sumcheck.Spec.SingleRound
noncomputable section
variable {R : Type} [CommSemiring R] {n : ℕ} {deg : ℕ} {m : ℕ} {D : Fin m ↪ R}
  {ι : Type} {oSpec : OracleSpec ι} [DecidableEq R]

/-- Unconditional per-round coherence from `coh_proven`. -/
theorem coh_proven_inst (i : Fin n) :
    OracleVerifier.LiftContextCoherent (sumcheckOracleLens R n deg D oSpec i)
      (Simple.oracleReduction R deg D oSpec).verifier :=
  simpleRound_liftContextCoherent i (coh_proven i)

/-- **The per-round bridge, reduced to ONLY `hSimpleBridge`.** With `coh` discharged via the proven
`CubeFiber`, `(oracleReduction i).toReduction = reduction i` follows from the single remaining
premise `hSimpleBridge` (the Simple-level single-round verifier-fusion), which canonical ArkLib
proves as `Simple.oracleReduction_eq_reduction`. -/
theorem perRound_of_simpleBridge
    (hSimpleBridge :
      (Simple.oracleReduction R deg D oSpec).toReduction = Simple.reduction R deg D oSpec)
    (i : Fin n) :
    (oracleReduction R n deg D oSpec i).toReduction = reduction R n deg D oSpec i :=
  singleRound_toReduction_eq_reduction_of i (coh_proven_inst i) hSimpleBridge

end
end Sumcheck.Spec.SingleRound
