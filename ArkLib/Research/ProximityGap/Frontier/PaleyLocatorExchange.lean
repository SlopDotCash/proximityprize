/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Prescribed-product locator exchanges

A collision estimate for four slots bounds every atom in the eight-slot
extension. Reversible support exchanges also dominate the original label
law after multiplying by an independent draw. The incidence input is external.
-/

namespace ProximityGap.PaleyLocatorExchange

open Finset

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Pair two blocks by their required joint product. Apply with the group
of pairs of a grid product and a nonzero locator value. -/
theorem paired_slots (f : G → ℝ) (d : G) :
    ∑ x, f x * f (d / x) ≤ ∑ x, (f x)^2 := by
  have h : ∑ x, (f (d / x))^2 = ∑ x, (f x)^2 :=
    (Equiv.divLeft d).sum_comp (fun x => (f x)^2)
  have e : 2 * ∑ x, f x * f (d / x) ≤ ∑ x, ((f x)^2 + (f (d / x))^2) := by
    rw [mul_sum]
    exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x - f (d / x))]
  rw [sum_add_distrib, h] at e
  linarith

/-- With a common denominator for the exchange law, summing incoming
valid mass bounds each label fiber, even when the locator is many-to-one. -/
theorem incoming {S : Type*} [Fintype S] [DecidableEq G]
    (label : S → G) (w : G → ℝ) (T : S → S → ℝ) (ρ : ℝ)
    (hs : ∀ i j, T i j = T j i)
    (hr : ∀ i, ρ ≤ ∑ j, T i j)
    (hc : ∀ i y, ∑ j ∈ univ.filter (fun j => label j = y), T i j ≤ w (y / label i))
    (y : G) :
    (univ.filter (fun i => label i = y)).card * ρ ≤ ∑ i, w (y / label i) := by
  let L := univ.filter (fun i => label i = y)
  calc
    _ = ∑ _i ∈ L, ρ := by simp [L]
    _ ≤ ∑ i ∈ L, ∑ j, T i j := sum_le_sum fun i _ => hr i
    _ = ∑ j, ∑ i ∈ L, T j i := by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => hs i j
    _ ≤ ∑ i, w (y / label i) := sum_le_sum fun i _ => hc i y

/-- A valid move out of a single representative suffices for distinct labels. -/
theorem distinct_labels (A : Finset G) (w : G → ℝ) (ρ : ℝ)
    (hi : ∀ g, w g⁻¹ = w g)
    (h : ∀ y ∈ A, ρ ≤ ∑ x ∈ A, w (x / y)) (y : G) (hy : y ∈ A) :
    ρ ≤ ∑ x ∈ A, w (y / x) := by
  refine (h y hy).trans_eq (sum_congr rfl fun x _ => ?_)
  simpa only [inv_div] using (hi (x / y)).symm

/-- Lower bound on the number of labels given a cap on the mass per label. -/
theorem support_size {ι : Type*} (A : Finset ι) (w : ι → ℝ)
    (h : ∑ x ∈ A, w x = 1) (B C : ℕ) (hw : ∀ x ∈ A, w x * B ≤ (C : ℝ)) :
    B ≤ A.card * C := by
  have e : (B : ℝ) ≤ (A.card : ℝ) * C := by
    calc
      _ = ∑ x ∈ A, w x * B := by rw [← sum_mul, h, one_mul]
      _ ≤ ∑ _x ∈ A, (C : ℝ) := sum_le_sum hw
      _ = _ := by simp
  exact_mod_cast e

/-- Separate the two types of incident point before summing cubes. -/
theorem line_cost (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    27 * (8*i*j^2) ≤ 32 * (i+j)^3 := by
  have h : 0 ≤ (j-2*i)^2 * (4*j+i) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) hj) hi)
  linarith

/-- The losses in the finite incidence count and its normalization. -/
theorem line_budget :
    (27*48 + 32*64*(1+3*19)) * 2^30 ≤ (27:ℕ)*67^2*(2^30-2) := by
  decide

/-- The eighth moment pays for the characters very close to constant. -/
theorem near_constant :
    100 * 1024^8 ≤ (101 : ℕ) * 1023^8 := by
  decide

/-- The slack covers both the small Fourier tail and conditioning on the product. -/
theorem atom_budget :
    (101 * 68^2 + 100) * 2^30 ≤ (100:ℕ)*4700*(2^30-2) := by
  decide

/-- Integer comparison after the eight-slot distinctness loss. -/
theorem benchmark (n : ℕ)
    (h : 2^30 * (2^30-2) ≤ n * (256 * 68^2)) :
    973961855317 ≤ n ∧ 2^31 < n := by
  omega

/-- Sharper comparison after bounding the Fourier tail. -/
theorem benchmark_fourier (n : ℕ) (h : 2^60 ≤ n * 4700) :
    245302447788691 ≤ n := by
  omega

#print axioms line_cost
#print axioms line_budget
#print axioms near_constant
#print axioms atom_budget
#print axioms benchmark_fourier
#print axioms paired_slots
#print axioms incoming
#print axioms distinct_labels
#print axioms support_size
#print axioms benchmark

end ProximityGap.PaleyLocatorExchange
