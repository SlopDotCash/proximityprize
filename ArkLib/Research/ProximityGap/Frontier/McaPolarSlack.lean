/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Distributing the unused budget after clipping regular MCA loads

The geometric clipping, compression and terminal estimates are inputs.
Only the counting implication and numerical tolerance transfer are proved here.
-/

set_option autoImplicit false

namespace ProximityGap.McaPolarSlack

variable {ι : Type*}

/-- A nonnegative reserve pays for at most m index units, even when m = 0. -/
theorem distribute (C : Finset ι) (w : ι → ℕ) (m : ℕ) (reserve : ℚ)
    (hr : 0 ≤ reserve) (hw : ∑ i ∈ C, w i ≤ m) :
    ∑ i ∈ C, (w i : ℚ) * (reserve / m) ≤ reserve := by
  rw [← Finset.sum_mul]
  by_cases hm : m = 0
  · simpa [hm] using hr
  have hp : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  calc
    _ ≤ (m : ℚ) * (reserve / m) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (div_nonneg hr hp.le)
    _ = reserve := mul_div_cancel₀ _ hp.ne'

/-- T counts all bad scalars. Other includes nonregular and lower-order
charges. Only regular loads above the rational clip consume the reserve. -/
theorem total_le (F : Finset ι) (load clip : ι → ℚ) (w : ι → ℕ)
    (T other B reserve : ℚ) (s : ℕ)
    (cover : T ≤ other + ∑ i ∈ F, load i)
    (clipped : other + ∑ i ∈ F, min (load i) (clip i) ≤ B - reserve)
    (hr : 0 ≤ reserve)
    (compressed : ∑ i ∈ F.filter (fun i => clip i < load i), w i ≤ min 12 s)
    (price : ∀ i ∈ F, clip i < load i →
      (w i : ℚ) * B / 31 ≤ clip i + w i * (reserve / (min 12 s : ℕ)))
    (terminal : ∀ i ∈ F, clip i < load i → load i ≤ (w i : ℚ) * B / 31) :
    T ≤ B := by
  let C := F.filter (fun i => clip i < load i)
  let excess := fun i => load i - min (load i) (clip i)
  have paid : ∑ i ∈ F, excess i ≤ reserve := by
    calc
      _ = ∑ i ∈ C, excess i := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hn
        have h : load i ≤ clip i :=
          le_of_not_gt fun hlt => hn (Finset.mem_filter.mpr ⟨hi, hlt⟩)
        simp [excess, min_eq_left h]
      _ ≤ ∑ i ∈ C, (w i : ℚ) * (reserve / (min 12 s : ℕ)) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hiF, hlt⟩ := Finset.mem_filter.mp hi
        dsimp [excess]
        rw [min_eq_right hlt.le, sub_le_iff_le_add']
        exact (terminal i hiF hlt).trans (price i hiF hlt)
      _ ≤ reserve := distribute C w _ reserve hr compressed
  unfold excess at paid
  rw [Finset.sum_sub_distrib] at paid
  linarith only [cover, clipped, paid]

/-- The integer tolerance budget at the BLS12-381 scalar prime. -/
def budget : ℕ := 154095187621958656428822154526901524485

/-- Lower endpoint for the field size. -/
def scalar : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem exact_budget : scalar / 2 ^ 128 = budget := by decide

/-- A count in budget meets the scaled tolerance over every larger field. -/
theorem tolerance {q T : ℕ} (hq : scalar ≤ q) (ht : (T : ℚ) ≤ budget) :
    T * 2 ^ 128 ≤ q := by
  have h : T ≤ budget := by exact_mod_cast ht
  exact (Nat.mul_le_mul_right _ h).trans (le_trans (by decide : budget * 2 ^ 128 ≤ scalar) hq)

/-- Conditional half-rate implication at length 2^30. A violation at error
count e must occur at or after the displayed first possible failure. -/
theorem half_floor {q e T : ℕ} (hq : scalar ≤ q)
    (bound : 727690000 ≤ 2 ^ 30 - e → (T : ℚ) ≤ budget)
    (failure : q < T * 2 ^ 128) : 346051825 ≤ e := by
  by_contra h
  exact (not_lt_of_ge (tolerance hq (bound (by omega)))) failure

/-- The conditional half-rate floor applied directly to finite sets of assigned
labels. The cover may overcount. No rounding of the clipped loads is required. -/
theorem assigned_floor {α : Type*} {q e : ℕ} (hq : scalar ≤ q)
    (bad : Finset α) (F : Finset ι) (assigned : ι → Finset α)
    (clip : ι → ℚ) (w : ι → ℕ) (other reserve : ℚ) (s : ℕ)
    (estimates : 727690000 ≤ 2 ^ 30 - e →
      (bad.card : ℚ) ≤ other + ∑ i ∈ F, ((assigned i).card : ℚ) ∧
      other + ∑ i ∈ F, min ((assigned i).card : ℚ) (clip i) ≤ budget - reserve ∧
      0 ≤ reserve ∧
      (∑ i ∈ F.filter (fun i => clip i < (assigned i).card), w i) ≤ min 12 s ∧
      (∀ i ∈ F, clip i < (assigned i).card →
        (w i : ℚ) * budget / 31 ≤ clip i + w i * (reserve / (min 12 s : ℕ))) ∧
      (∀ i ∈ F, clip i < (assigned i).card →
        ((assigned i).card : ℚ) ≤ (w i : ℚ) * budget / 31))
    (failure : q < bad.card * 2 ^ 128) : 346051825 ≤ e := by
  refine half_floor hq ?_ failure
  intro marks
  obtain ⟨cover, clipped, hr, compressed, price, terminal⟩ := estimates marks
  exact total_le F (fun i => (assigned i).card) clip w bad.card other budget reserve s
    cover clipped hr compressed price terminal

end ProximityGap.McaPolarSlack
