/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderCappedLists

/-! # Stabilization of derivative-weight source counts

A triple of weight at most `W` has ordinary degree at most `W`. Consequently
clamping the ordinary degree to `W` preserves every capped source count.
This removes the degree-320 restriction on evaluation of the source budget.
-/
namespace ProximityGap.SaturatedCappedSource
open Finset ThirdOrderCappedLists ThirdOrderAllWidthLists

/-- Clamping is an equivalence, including empty and zero-weight slices. -/
def clampEquiv (t W c : ℕ) : CapSlice3 t 0 (W + 1) c ≃ CapSlice3 (min t W) 0 (W + 1) c where
  toFun q := ⟨q.val, by have := q.property; omega⟩
  invFun q := ⟨q.val, by have := q.property; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact stabilization, with no bound on either degree. -/
theorem clamp (t W c : ℕ) : capBelow3 t (W + 1) c = capBelow3 (min t W) (W + 1) c := by
  have h := Fintype.card_congr (clampEquiv t W c)
  simpa only [card_capSlice3, capBelow3_zero, Nat.sub_zero] using h

/-- The existing small-weight evaluator suffices at arbitrary total degree. -/
theorem fast_clamp (t W c : ℕ) (hW : W + 1 < 216) :
    capBelow3 t (W + 1) c = fastCap3 (min t W) (W + 1) c := by
  rw [clamp]
  exact capBelow3_eq_fast c (by have := Nat.min_le_right t W; omega) hW

/-- Kernel-evaluable source budget with no total-degree cutoff. -/
def source (D L W v c : ℕ) : ℕ :=
  sumTo (fun t => fastCap3 (min t W) (W + 1) c * (L - D * t)) (v + 1)

theorem source_eq {D L W v c : ℕ} (hW : W + 1 < 216) :
    source D L W v c = capSourceBudget D L W v c := by
  rw [source, sumTo_eq, capSourceBudget]
  apply sum_congr rfl
  intro t _
  rw [fast_clamp t W c hW]

#print axioms clamp
#print axioms source_eq
end ProximityGap.SaturatedCappedSource
