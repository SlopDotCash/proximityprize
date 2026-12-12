/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitchInteraction.Relations
import ArkLib.Data.Probability.Instances
import ArkLib.Extensions.ProofSystem.Binius.Binius64.RingSwitch.Collision
import VCVio.EvalDist.ProbabilityBounds

/-!
# The Binius64 ring-switching head's collision bound

A false source claim can reach the honest product-sum target only if the
transmitted columns collide with the honest columns under the uniform row draw.
-/

@[expose] public section

namespace Binius.Binius64.RingSwitchInteraction

open Encoding Interactive OracleComp Probability
open scoped BigOperators Binius.Binius64 NNReal ENNReal

attribute [local instance] sampleableGhash

private theorem headVerifier_target (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s)
    (input : (Interaction.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (row : Fin 7 → Ghash) (μ : Ghash) :
    ((headVerifier config s).verifyWith stmt ⟨columns, row, μ, ⟨⟩⟩ (input, ())).map
        Opening.Statement.target =
      if SingleOracle.compatible stmt config then
        RingSwitch.headVerify stmt.packingPoint stmt.value columns row
      else none := by
  rw [headVerifier_verifyWith]
  split <;> simp [Option.map_map, Function.comp_def, SingleOracle.Statement.productClaim]

/-- For a false source evaluation, the probability that the native head accepts with the
honest product-sum target is at most seven divided by the GHASH field cardinality.
The source, witness, prover columns and input oracle are fixed before drawing the row tuple.
The later relation-batching challenge does not affect this check. -/
theorem pr_head_target_collision_le (config : Fri.Config) {s : ℕ}
    (stmt : SingleOracle.Statement config.challengeCount s) (witness : PackedWitness config)
    (input : (Interaction.inputOracle Ghash config).Data)
    (columns : RingSwitch.BasisIndex → Ghash) (μ : (Fin 7 → Ghash) → Ghash)
    (hFalse : stmt.value ≠ sourceEvaluation config stmt witness) :
    Pr{let row ← $ᵗ (Fin 7 → Ghash)}[
      ((headVerifier config s).verifyWith stmt ⟨columns, row, μ row, ⟨⟩⟩ (input, ())).map
        Opening.Statement.target =
        some (∑ y, witness y * RingSwitch.multiplierTable stmt.packedLength stmt.packedPoint
          stmt.surplusPoint row y)] ≤ ((7 : ℝ≥0) / (2 ^ 128 : ℝ≥0) : ℝ≥0) := by
  by_cases hCompat : SingleOracle.compatible stmt config = true
  · by_cases hReadback : stmt.value = RingSwitch.reconstruct stmt.packingPoint columns
    · let honest := RingSwitch.honestColumns stmt.packedLength stmt.packedPoint
        stmt.surplusPoint witness
      have hNe : columns ≠ honest := by
        intro hEq
        apply hFalse
        rw [hEq, RingSwitch.reconstruct_honestColumns] at hReadback
        exact hReadback
      refine (prEvent_mono _ _ _ fun row hEvent => ?_).trans
        (RingSwitch.pr_batchColumns_collision_le hNe)
      rw [RingSwitch.batchColumns_honestColumns]
      change (Option.map Opening.Statement.target ((headVerifier config s).verifyWith stmt
        ⟨columns, row, μ row, ⟨⟩⟩ (input, ()))) = _ at hEvent
      rw [headVerifier_target] at hEvent
      simpa [hCompat, RingSwitch.headVerify, hReadback] using hEvent
    · apply le_of_eq_of_le _ bot_le
      apply prEvent_eq_zero_of_forall_not
      intro row
      rw [headVerifier_target]
      simp [hCompat, RingSwitch.headVerify, hReadback]
  · apply le_of_eq_of_le _ bot_le
    apply prEvent_eq_zero_of_forall_not
    intro row
    rw [headVerifier_target]
    simp [hCompat]

end Binius.Binius64.RingSwitchInteraction
