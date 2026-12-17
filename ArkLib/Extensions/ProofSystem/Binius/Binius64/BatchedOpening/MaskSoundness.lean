/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import ArkLib.Extensions.ProofSystem.Binius.Binius64.BatchedOpening.Correctness
import Mathlib.Tactic.LinearCombination

/-!
# Collision bound for the Binius64 mask challenge

Fix the witness tables, the original claim, and the prover's mask claim before the mask
challenge. If the original claim is false, the interpolated claim can equal the folded
witness's product sum at at most one challenge.
-/

@[expose] public section

namespace Binius.Binius64.BatchedOpening

open Fri.Batch (Config)
open OracleComp OracleSpec
open scoped BigOperators ENNReal

variable {F : Type} [CommRing F]

private theorem eq_of_evalBooleanPair_collisions [NoZeroDivisors F]
    {lo hi lo' hi' x y : F} (hFalse : lo ≠ lo')
    (hx : Fri.evalBooleanPair x lo hi = Fri.evalBooleanPair x lo' hi')
    (hy : Fri.evalBooleanPair y lo hi = Fri.evalBooleanPair y lo' hi') : x = y := by
  unfold Fri.evalBooleanPair at hx hy
  have hProduct : ((hi - lo) - (hi' - lo')) * (x - y) = 0 := by
    linear_combination hx - hy
  rcases mul_eq_zero.mp hProduct with hSlope | hxy
  · exfalso
    rw [sub_eq_zero.mp hSlope] at hx
    exact hFalse (add_right_cancel hx)
  · exact sub_eq_zero.mp hxy

private theorem prob_evalBooleanPair_collision_le [NoZeroDivisors F] [Fintype F]
    [SampleableType F] {lo hi lo' hi' : F} (hFalse : lo ≠ lo') :
    Pr{let gamma ← $ᵗ F}[
      Fri.evalBooleanPair gamma lo hi = Fri.evalBooleanPair gamma lo' hi'] ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  classical
  have hCount : (Finset.univ.filter (fun gamma : F =>
      Fri.evalBooleanPair gamma lo hi = Fri.evalBooleanPair gamma lo' hi')).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact eq_of_evalBooleanPair_collisions hFalse (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2
  simpa using (SampleableType.prEvent_uniformSample_le_div_iff
    (fun gamma : F => Fri.evalBooleanPair gamma lo hi = Fri.evalBooleanPair gamma lo' hi')
    (c := 1)).mpr hCount

/-- Without a mask draw, the target is the product sum exactly when the original claim holds. -/
theorem openingTarget_none_eq_witnessSum_iff (config : Config) (oracles : Array (RoundOracle F))
    (claim : F) (hProfile : hasOpeningProfile config = true)
    (hShape : inputsMatch config oracles = true) :
    openingTarget claim none none =
      some (∑ b, witnessTable config oracles none b *
        multiplierTable config (oracles.map (·.transparent)) b) ↔
      claim = honestClaim oracles := by
  rw [← sum_booleanTable_eq_openingTarget config oracles none hProfile hShape]
  simp [openingTarget]

/-- A false original claim matches the masked product sum with probability at most
`1 / |F|`. The mask claim is arbitrary but fixed before the uniform draw. -/
theorem prob_openingTarget_eq_witnessSum_le [NoZeroDivisors F] [Fintype F] [SampleableType F]
    (config : Config) (oracles : Array (RoundOracle F)) (claim maskClaim : F)
    (hProfile : hasOpeningProfile config = true) (hShape : inputsMatch config oracles = true)
    (hFalse : claim ≠ honestClaim oracles) :
    Pr{let gamma ← $ᵗ F}[openingTarget claim (some gamma) (some maskClaim) =
      some (∑ b, witnessTable config oracles (some gamma) b *
        multiplierTable config (oracles.map (·.transparent)) b)] ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  have hSum (gamma : F) :
      (∑ b, witnessTable config oracles (some gamma) b *
        multiplierTable config (oracles.map (·.transparent)) b) =
      Fri.evalBooleanPair gamma (honestClaim oracles) (honestMaskClaim oracles) := by
    have h := sum_booleanTable_eq_openingTarget config oracles (some gamma) hProfile hShape
    exact (Option.some.inj h).symm
  simp_rw [hSum, openingTarget, Option.some.injEq]
  exact prob_evalBooleanPair_collision_le (hi := maskClaim)
    (hi' := honestMaskClaim oracles) hFalse

end Binius.Binius64.BatchedOpening
