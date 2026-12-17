/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaChain
import ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaConstants

/-! # Kernel-checked constants for pinned MCA safety on the shaped cubic profiles

The `ShapedCubicMca` support profiles (same shapes, caps, covers and parents) are interpolated at
lower agreement thresholds `A` and larger heights `H`. Every regular stage is charged with the
pinned price of `_S16L27PinnedMcaStage` instead of the dimension-sensitive product, using the
integer price `Rc ≥ k n / A`. The interpolation count, the escape condition and the payment are
decided by the kernel.

This formalises the shortened-cut step of the written MCA chain on top of the Lean
interpolation profiles; it does not formalise any written floor.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedShapedProduction

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
open ShapedCubicMca (profile top shape cap cut parent topCut)
open private cap_antitone cap_le from ArkLib.Research.ProximityGap.Frontier.ShapedCubicMca
open private slots_eq from ArkLib.Research.ProximityGap.Frontier.CubicParentMca
open S16L27PinnedMcaProduction (length30)
open S16L27PinnedMca (price pcost)

/-- Agreement thresholds, in sponsor rate order. -/
def A : Fin 4 → ℕ := ![737967347, 495965872, 333407725, 224842693]

/-- Certificate heights. -/
def H : Fin 4 → ℕ := ![6876, 6719, 6453, 5912]

/-- Integer prices `⌈k n / A⌉`. -/
def Rc : Fin 4 → ℕ := ![781146693, 581149617, 432249098, 320480035]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
-- Evaluate the graded row count and the class-cap source count at the new thresholds.
theorem counts (i : Fin 4) : let c := profile i
    length30 * CubicParentCertificate.rowSlots c.m c.W
      (top i) (shape i) c.v (H i) (cut i) (parent i) <
      PositiveJetSlots.budget (c.k - 1) (c.m * A i) (top i) (H i) (shape i) (cap i) := by
  dsimp only
  unfold cut
  rw [CubicSupportBudget.rows_eq _ _ _ _ _ _ (topCut i) (parent i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide),
    slots_eq (by fin_cases i <;> decide) (by
      intro b _
      have := cap_le i b
      have : (profile i).v + 1 ≤ 2 ^ 8 := by fin_cases i <;> decide
      omega)]
  fin_cases i <;> decide +kernel

theorem price_le (i : Fin 4) : price length30 (A i) (profile i).k ≤ Rc i := by
  have hA : (0 : ℚ) < A i := by fin_cases i <;> norm_num [A]
  rw [price, div_le_iff₀ hA]
  have h : (profile i).k * length30 ≤ Rc i * A i := by fin_cases i <;> decide
  exact_mod_cast h

theorem escape (i : Fin 4) :
    (((length30 - (profile i).k) / max 1 (2 * H i) + 2 : ℕ) : ℚ) ≤
      price length30 (A i) (profile i).k := by
  have hA : (0 : ℚ) < A i := by fin_cases i <;> norm_num [A]
  rw [price, le_div_iff₀ hA]
  have h : ((length30 - (profile i).k) / max 1 (2 * H i) + 2) * A i ≤
      (profile i).k * length30 := by
    fin_cases i <;> decide
  exact_mod_cast h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem payment (i : Fin 4) :
    H i + pcost (Rc i) (H i) (profile i).v (top i) 0 (cap i) ≤
      BlsScalarSubgroup.P / 2 ^ 128 := by
  fin_cases i <;> decide +kernel

#print axioms counts
#print axioms price_le
#print axioms escape
#print axioms payment

theorem facts (i : Fin 4) : let c := profile i
    0 < c.k ∧ c.k ≤ A i ∧ A i ≤ length30 ∧ 2 ≤ c.k - 1 ∧ cap i 0 ≤ c.v ∧ 0 < c.m * A i ∧
      (∀ b ≤ top i, (c.k - 1) * cap i b ≤ c.m * A i) ∧ (∀ b ≤ top i, shape i b + 2 * b ≤ c.W) := by
  dsimp only
  refine ⟨by fin_cases i <;> decide, by fin_cases i <;> decide, by fin_cases i <;> decide,
    by fin_cases i <;> decide, by fin_cases i <;> decide, by fin_cases i <;> decide, ?_, ?_⟩
  · intro b _
    exact (Nat.mul_le_mul_left _ (cap_le i b)).trans (by fin_cases i <;> decide)
  · have hh : ∀ b : Fin (top i + 1), shape i b.val + 2 * b.val ≤ (profile i).W := by
      fin_cases i <;> decide
    intro b hb
    exact hh ⟨b, by omega⟩

end ProximityGap.S16L27PinnedShapedProduction
