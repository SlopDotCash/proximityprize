/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaListProjection
import ArkLib.Research.ProximityGap.Frontier.HalfGradedMca
import ArkLib.Research.ProximityGap.Frontier.ClassCapColumnMca

/-!
# Exact equality of full list sizes on the large prime grids

At each rate, combine the MCA certificate at `mcaRadius` with
`McaListProjection.rs_lambda_eq`. This compares complete maximum list
sizes even for radii where their common value is unknown.
-/

namespace ProximityGap.McaProjectionProduction

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-- Certified MCA safety, in decreasing order of code rate. -/
def mcaRadius : Fin 4 → ℕ := ![334067928, 575795696, 738374265, 846719714]

/-- Maximum error counts obtained by halving the sum of distance and MCA radius. -/
def listRadius : Fin 4 → ℕ := ![435469420, 690551032, 838949181, 926676337]

private theorem dimensions (j : Fin 4) :
    let n := Fintype.card (Fin (2 ^ 30))
    let k := prizeDimension (ι := Fin (2 ^ 30)) j
    0 < k ∧ k ≤ n ∧ listRadius j < n - k + 1 ∧
      2 * listRadius j ≤ n - k + 1 + mcaRadius j := by
  simp only [prizeDimension, Fintype.card_fin]
  fin_cases j <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- A common strict MCA bound for the four rates on arbitrary injected grids. -/
theorem mca_lt_one (hlo : BlsScalarSubgroup.P ≤ p)
    (grid : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    epsMCA (F := ZMod p)
      (ReedSolomon.code grid (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) (gridPt (ι := Fin (2 ^ 30)) (mcaRadius j)) < 1 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_eq_mcaError]
  refine lt_of_le_of_lt (b := ((prizeThreshold : ℝ≥0) : ℝ≥0∞)) ?_ ?_
  · by_cases hj : j = 0
    · subst j
      have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = HalfGradedMca.k := by
        rw [prizeDimension, Fintype.card_fin]
        decide
      rw [hk, show mcaRadius 0 = HalfGradedMca.safe by decide]
      exact HalfGradedMca.safety hlo grid
    · have heq : mcaRadius j = ClassCapColumnMca.safe j := by
        fin_cases j <;> first | rfl | exact (hj rfl).elim
      rw [heq]
      exact ClassCapColumnMca.safety hlo grid j
  · norm_num [prizeThreshold]

/-- Full list equality on the four production grids through `listRadius` errors.
No smoothness, upper field bound, or hypothesis on the list size is needed. -/
theorem lambda_eq {κ : Type} [Finite κ] [Nonempty κ]
    (hlo : BlsScalarSubgroup.P ≤ p) (grid : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    {δ : ℝ} (hδ : δ * (2 ^ 30 : ℝ) < listRadius j + 1) :
    let C := (ReedSolomon.code grid (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → ZMod p))
    Lambda (interleavedCodeSet (κ := κ) C) δ = Lambda C δ := by
  obtain ⟨hk, hkn, hE, hL⟩ := dimensions j
  let _ := Fintype.ofFinite κ
  let _ : NeZero (prizeDimension (ι := Fin (2 ^ 30)) j) := ⟨hk.ne'⟩
  apply McaListProjection.rs_lambda_eq grid hkn hE hL (mca_lt_one hlo grid j)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hδ

end ProximityGap.McaProjectionProduction

#print axioms ProximityGap.McaProjectionProduction.mca_lt_one
#print axioms ProximityGap.McaProjectionProduction.lambda_eq
