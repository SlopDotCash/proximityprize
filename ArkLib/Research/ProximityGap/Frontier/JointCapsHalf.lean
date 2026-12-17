/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Joint degree caps and alternative moment certificates

These lemmas check the finer grade inventory, alternative-certificate step,
height columns and exact excess boundary used in `joint-caps-half.md`.
They do not formalize chart ranks, Newton-state extraction, or the full LIST proof.
-/
set_option autoImplicit false
namespace ProximityGap.JointCapsHalf

/-- Simultaneous gradings must satisfy these inequalities even when different
monomials attain the three maxima. Empty supports are harmless. -/
theorem joint_grades {ι : Type*} (s : Finset ι) (t x : ι → ℕ) :
    2 * s.sup t ≤ s.sup (fun i => 2 * t i + x i) ∧
    2 * s.sup (fun i => t i + x i) ≤ s.sup (fun i => 2 * t i + x i) + s.sup x ∧
    s.sup (fun i => 2 * t i + x i) ≤ s.sup t + s.sup (fun i => t i + x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sup_insert]
    obtain ⟨h₁, h₂, h₃⟩ := ih
    omega

/-- A weight bound on positive-slot degree gives the complete finer inventory. -/
theorem grade_interval {ι : Type*} (s : Finset ι)
    (t x : ι → ℕ) (w : ℕ) (hx : s.sup x ≤ w) :
    max (2 * s.sup t) (2 * s.sup (fun i => t i + x i) - w) ≤
        s.sup (fun i => 2 * t i + x i) ∧
    s.sup (fun i => 2 * t i + x i) ≤ s.sup t + s.sup (fun i => t i + x i) := by
  obtain ⟨h₁, h₂, h₃⟩ := joint_grades s t x
  omega

/-- Different valid certificates for the same population may be selected at
successive variance cutoffs. Each can have its own price. -/
theorem alternative_deficit (deficit variance n B₀ B₁ Q₀ Q₁ cutoff bound : ℚ)
    (hn : 0 ≤ n) (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁)
    (hvar : variance ≤ cutoff)
    (h₀ : B₀ - n * Q₀ * variance ≤ deficit)
    (h₁ : B₁ - n * Q₁ * variance ≤ deficit)
    (hcover : bound < max (B₀ - n * Q₀ * cutoff) (B₁ - n * Q₁ * cutoff)) :
    bound < deficit := by
  have hz₀ : 0 ≤ n * Q₀ := mul_nonneg hn hQ₀
  have hz₁ : 0 ≤ n * Q₁ := mul_nonneg hn hQ₁
  have hc₀ := mul_le_mul_of_nonneg_left hvar hz₀
  have hc₁ := mul_le_mul_of_nonneg_left hvar hz₁
  rcases lt_max_iff.mp hcover with h | h <;> linarith

/-- Both exact local certificates satisfy the two rate-independent coefficient
height columns for eleven simple and three double factors. -/
theorem moment_height_columns :
    20 * 42648611 + 3 * 14197283 + 77542909 ≤ (1000000000 : ℕ) ∧
    11 * 14197283 + 4 * 294885997 + 124643083 ≤ (2000000000 : ℕ) ∧
    20 * 38161398 + 3 * 52065777 + 72296565 ≤ (1000000000 : ℕ) ∧
    11 * 52065777 + 4 * 244260271 + 85110252 ≤ (2000000000 : ℕ) := by
  norm_num

/-- The degree-22 marked comparison is strict for precisely these integral
excesses at the new marking. This is an arithmetic certificate, not a list theorem. -/
theorem exact_excess_cutoff (e : ℤ) :
    0 < -9572747694876951229620234427 + 18492940220357499220 * e ↔
      517643360 ≤ e := by omega

/-- Arithmetic endpoint of the limiting two-cap table. The coefficient
identification with chart ranks is checked in the separate exact replay. -/
theorem exact_marking (A : ℤ) :
    (∀ e : ℤ, 0 ≤ e →
      0 < 12220335032744660866570720837 +
        (A - 722292558) * 13003910743541863008498219200 +
        e * 571155645617511945255489) ↔ 722292558 ≤ A := by
  constructor
  · intro h
    have hz := h 0 (by omega)
    omega
  · intro h e he
    omega

/-- Inclusive safety and first-failure conventions differ by one. -/
theorem endpoint_arithmetic :
    2 ^ 30 - 722292558 = (351449266 : ℕ) ∧
    2 ^ 30 - 722292558 + 1 = (351449267 : ℕ) ∧
    351449266 - 351445311 = (3955 : ℕ) := by norm_num

#print axioms joint_grades
#print axioms grade_interval
#print axioms alternative_deficit
#print axioms moment_height_columns
#print axioms exact_excess_cutoff
#print axioms exact_marking
#print axioms endpoint_arithmetic
end ProximityGap.JointCapsHalf
