/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondOrderSharpProduction

/-! # A budget obstruction for direct third-order MCA stage charging

This concerns the existing generic geometric upper bound, not the actual
exceptional set or the optimal MCA threshold. The fourth power already
exceeds every 128-bit tolerance budget below field size 2^256.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdMcaStageBarrier
open ReedSolomon ReedSolomon.HiddenDerivative

/-- Each dimension-sensitive incidence factor is at least one. -/
theorem incidence_ge_one {n A : ℕ} (hAn : A ≤ n) (k r : ℕ) :
    (1 : ℚ) ≤ dimensionSensitiveIncidenceProduct n A k 1 r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [dimensionSensitiveIncidenceProduct_succ]
    apply one_le_mul_of_one_le_of_one_le ih
    rw [one_le_div (by positivity : (0 : ℚ) < (A - k + r + 1 : ℕ))]
    exact_mod_cast (show A - k + r + 1 ≤ (n - k + r + 1) * 1 by omega)

/-- The mixed-degree term alone pays height times the fourth power of the
Taylor jet degree. This lower bound holds for every intermediate cut. -/
theorem initial_le_stage {n A L k v h : ℕ} (hAn : A ≤ n) (hLA : L ≤ A) :
    ((h * (1 + 2 * k * (v - 1)) ^ 4 : ℕ) : ℚ) ≤
      regularPowerBatchedAgreementSharpBound 3 n 1 k k L A v h := by
  have hi := incidence_ge_one hAn k 3
  have hl : (1 : ℚ) ≤ ((n - L + 1 : ℕ) : ℚ) / (A - L + 1 : ℕ) := by
    rw [one_le_div (by positivity : (0 : ℚ) < (A - L + 1 : ℕ))]
    exact_mod_cast (show A - L + 1 ≤ n - L + 1 by omega)
  have hp : ((h * (1 + 2 * k * (v - 1)) ^ 4 : ℕ) : ℚ) ≤
      regularPowerBatchedInitialMixedDegree 3 1 k v h := by
    exact_mod_cast (show h * (1 + 2 * k * (v - 1)) ^ 4 ≤
      regularPowerBatchedInitialMixedDegree 3 1 k v h by
        simp only [regularPowerBatchedInitialMixedDegree, regularPowerBatchedCutJetDegree,
          show 3 + 1 = 4 by decide]
        omega)
  unfold regularPowerBatchedAgreementSharpBound
  have hn := dimensionSensitiveIncidenceProduct_nonneg n L k 1 3
  have hzero : (0 : ℚ) ≤ (regularPowerBatchedInitialMixedDegree 3 1 k v h : ℚ) := by positivity
  calc
    _ ≤ (regularPowerBatchedInitialMixedDegree 3 1 k v h : ℚ) := hp
    _ ≤ (regularPowerBatchedInitialMixedDegree 3 1 k v h : ℚ) *
        (((n - L + 1 : ℕ) : ℚ) / (A - L + 1 : ℕ)) := le_mul_of_one_le_right hzero hl
    _ ≤ _ := by
      have hm : (0 : ℚ) ≤ (regularPowerBatchedInitialMixedDegree 3 1 k v h : ℚ) *
          (((n - L + 1 : ℕ) : ℚ) / (A - L + 1 : ℕ)) := by positivity
      exact (le_mul_of_one_le_right hm hi).trans (le_add_of_nonneg_right (by positivity))

/-- Once the simple fourth-power test crosses 2^128, no field below 2^256
can pay this stage from floor(p / 2^128). -/
theorem exceeds_budget {n A L k v h p : ℕ} (hAn : A ≤ n) (hLA : L ≤ A)
    (hcost : 2 ^ 128 ≤ h * (1 + 2 * k * (v - 1)) ^ 4) (hp : p < 2 ^ 256) :
    ((p / 2 ^ 128 : ℕ) : ℚ) <
      regularPowerBatchedAgreementSharpBound 3 n 1 k k L A v h := by
  have hb : p / 2 ^ 128 < 2 ^ 128 := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (by simpa only [show (2:ℕ) ^ 128 * 2 ^ 128 = 2 ^ 256 by decide] using hp)
  exact (Nat.cast_lt.mpr (hb.trans_le hcost)).trans_le (initial_le_stage hAn hLA)

/-- Sufficient obstructions at the four production dimensions. -/
theorem four_rates (i : Fin 4) {n A L v h p : ℕ} (hAn : A ≤ n) (hLA : L ≤ A)
    (hv : (![5, 9, 17, 33] : Fin 4 → ℕ) i ≤ v) (hh : 1 ≤ h) (hp : p < 2 ^ 256) :
    ((p / 2 ^ 128 : ℕ) : ℚ) < regularPowerBatchedAgreementSharpBound 3 n 1
      ((![536870912, 268435456, 134217728, 67108864] : Fin 4 → ℕ) i)
      ((![536870912, 268435456, 134217728, 67108864] : Fin 4 → ℕ) i) L A v h := by
  apply exceeds_budget hAn hLA _ hp
  have base : 4294967296 ≤ 1 + 2 * ((![536870912, 268435456, 134217728, 67108864] :
      Fin 4 → ℕ) i) * (v - 1) := by fin_cases i <;> norm_num at hv ⊢ <;> omega
  exact (show 2 ^ 128 ≤ (4294967296:ℕ) ^ 4 by decide).trans
    ((Nat.pow_le_pow_left base 4).trans (Nat.le_mul_of_pos_left _ hh))
#print axioms incidence_ge_one
#print axioms initial_le_stage
#print axioms exceeds_budget
#print axioms four_rates
end ProximityGap.ThirdMcaStageBarrier
