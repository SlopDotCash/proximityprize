/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdTaylorParentBand
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderAllWidthLists

/-! # Counting the columns under a joint high-jet cap

Group the exponents of the second and third jets by their sum `r`.
For fixed `r`, the allowed length of the first-jet interval decreases
linearly with the third exponent, with a flat part imposed by total degree.
Two differences of triangular numbers count a whole group.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointSourceCount
open Finset ThirdTaylorParentBand ThirdOrderAllWidthLists

/-- Sum of the first `n` positive integers. -/
def triangle (n : ℕ) : ℕ := (n + 1) * n / 2

private theorem step (n : ℕ) : triangle (n + 1) = triangle n + (n + 1) := by
  have h (m : ℕ) : triangle m = (m + 1).choose 2 := by
    rw [Nat.choose_two_right]
    simp [triangle]
  rw [h, h, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Sum of an initial segment of a descending sequence, truncated at zero. -/
def stairs (n b : ℕ) : ℕ := triangle n - triangle (n - b)

theorem stairs_eq (n b : ℕ) : stairs n b = ∑ l ∈ range b, (n - l) := by
  have aux : (∑ l ∈ range b, (n - l)) + triangle (n - b) = triangle n := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ, Nat.add_assoc, Nat.sub_succ]
      cases h : n - b with
      | zero => rw [h] at ih; simpa using ih
      | succ k =>
        rw [h, step] at ih
        rw [Nat.pred_succ, Nat.add_comm (k + 1)]
        exact ih
  unfold stairs
  omega

/-- Sum of the sequence with a second ceiling `height`. -/
def clipped (n b height : ℕ) : ℕ := stairs n b - stairs (n - height) b

theorem clipped_eq (n b height : ℕ) :
    clipped n b height = ∑ l ∈ range b, min height (n - l) := by
  have h : (∑ l ∈ range b, min height (n - l)) + stairs (n - height) b = stairs n b := by
    rw [stairs_eq, stairs_eq, ← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    omega
  unfold clipped
  omega

/-- The indices in order of joint degree, third exponent, then first exponent. -/
def rows (t W K : ℕ) : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
  (range (K + 1)).sigma fun r =>
    (range (r + 1)).sigma fun l => range (min (t + 1 - r) (W + 1 - 2 * r - l))

theorem triples_eq (t W K : ℕ) : (triples t 0 W K).card = (rows t W K).card := by
  refine card_bij'
    (fun q _ => ⟨q.2.1 + q.2.2, q.2.2, q.1⟩)
    (fun q _ => (q.2.2, q.1 - q.2.1, q.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j, l⟩ h
    simp only [triples, mem_filter, mem_product, mem_range] at h
    simp only [rows, mem_sigma, mem_range]
    omega
  · rintro ⟨r, l, i⟩ h
    simp only [rows, mem_sigma, mem_range] at h
    simp only [triples, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨i, j, l⟩ _
    simp
  · rintro ⟨r, l, i⟩ h
    simp only [rows, mem_sigma, mem_range] at h
    have hle : l ≤ r := by omega
    simp [Nat.sub_add_cancel hle]

/-- One loop over joint degree, with all other counts in closed form. -/
def columns (t W K : ℕ) : ℕ :=
  sumTo (fun r => clipped (W + 1 - 2 * r) (r + 1) (t + 1 - r)) (K + 1)

theorem columns_eq (t W K : ℕ) : columns t W K = (band t 0 W K).card := by
  rw [band_card, triples_eq, rows, card_sigma, columns, sumTo_eq]
  apply sum_congr rfl
  intro r _
  rw [clipped_eq, card_sigma]
  simp only [card_range]

/-- Count all interpolation columns on a varying pair of ceilings. -/
def source (D L V : ℕ) (W K : ℕ → ℕ) : ℕ :=
  sumTo (fun t => columns t (W t) (K t) * (L - D * t)) (V + 1)

theorem source_eq (D L V : ℕ) (W K : ℕ → ℕ) :
    source D L V W K =
      ∑ t ∈ range (V + 1), (band t 0 (W t) (K t)).card * (L - D * t) := by
  simp only [source, sumTo_eq, columns_eq]

#print axioms columns_eq
#print axioms source_eq

end ProximityGap.ThirdJointSourceCount
