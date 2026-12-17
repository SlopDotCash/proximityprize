/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Nat.Choose.Vandermonde

/-! # Binomial witnesses on smooth quotient domains

A fixed-size kernel calculation can be repeated in disjoint blocks.
Only the exponents in the final field cutoff need arithmetic.
-/
namespace ProximityGap.SmoothWidthBlocks

open Finset

/-- Independent choices in disjoint blocks give distinct subsets of the union. -/
theorem block_pow (a b m : ℕ) :
    (a.choose b) ^ m ≤ (a * m).choose (b * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.mul_succ, Nat.mul_succ, Nat.add_choose_eq]
    refine (Nat.mul_le_mul_right (a.choose b) ih).trans ?_
    exact single_le_sum (f := fun ij : ℕ × ℕ ↦
      (a * m).choose ij.1 * a.choose ij.2) (fun _ _ ↦ Nat.zero_le _)
      (show (b * m, b) ∈ antidiagonal (b * m + b) from mem_antidiagonal.mpr rfl)

private theorem interior {n i j : ℕ} (hl : i ≤ j) (hr : i + j ≤ n) :
    n.choose i ≤ n.choose j := by
  have inc {a d : ℕ} (h1 : a ≤ d) (h2 : d ≤ n / 2) : n.choose a ≤ n.choose d := by
    induction d, h1 using Nat.le_induction with
    | base => rfl
    | succ d _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : j ≤ n / 2
  · exact inc hl h
  rw [← Nat.choose_symm (by omega : j ≤ n)]
  exact inc (by omega) (by omega)

/-- Uniform numerical test using a single block of size `a` repeated `m` times. -/
theorem block_test {a b m q Q h j x y r : ℕ}
    (hQ : h ≤ 2 ^ r * Q) (hsize : a * m ≤ h - 1)
    (hl : b * m ≤ j + 1) (hr : b * m + (j + 1) ≤ h - 1)
    (hb : 2 ^ y ≤ a.choose b) (hq : q ≤ 2 ^ x) (hxy : r + x < y * m) :
    h * (q / Q) < (h - 1).choose (j + 1) := by
  calc
    _ ≤ 2 ^ r * Q * (q / Q) := Nat.mul_le_mul_right _ hQ
    _ ≤ 2 ^ r * q := by
      rw [Nat.mul_assoc, Nat.mul_comm Q]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ 2 ^ r * 2 ^ x := Nat.mul_le_mul_left _ hq
    _ = 2 ^ (r + x) := (pow_add _ _ _).symm
    _ < 2 ^ (y * m) := Nat.pow_lt_pow_right (by decide) hxy
    _ = (2 ^ y) ^ m := pow_mul _ _ _
    _ ≤ (a.choose b) ^ m := Nat.pow_le_pow_left hb _
    _ ≤ (a * m).choose (b * m) := block_pow _ _ _
    _ ≤ (h - 1).choose (b * m) := Nat.choose_le_choose _ hsize
    _ ≤ _ := interior hl hr

set_option maxRecDepth 8192 in
private theorem sixteenth_block : 2 ^ 341 ≤ (1024 : ℕ).choose 64 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 64 ≤ 1024)]
  decide +kernel

/-- The same field bound works for every interior quotient dimension
between 1/16 and 1/2. -/
theorem four_rates {q j x : ℕ} (hq : q ≤ 2 ^ x) (hx : x ≤ 340 * 2 ^ 120)
    (hl : 2 ^ 126 ≤ j) (hr : j ≤ 2 ^ 129) :
    2 ^ 130 * (q / 2 ^ 128) < (2 ^ 130 - 1 : ℕ).choose (j + 1) := by
  apply block_test (r := 2) (m := 2 ^ 120 - 1) _ _ _ _ sixteenth_block hq
  all_goals omega

end ProximityGap.SmoothWidthBlocks

#print axioms ProximityGap.SmoothWidthBlocks.four_rates
