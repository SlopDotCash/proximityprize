/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Locator collisions away from the grid

Two monic locators with the same constant term already agree at zero.
For distinct locators this saves one more root in the shift average.
The second part counts exceptional shifts given a moment budget.
-/

namespace ProximityGap.PaleyLocatorShifts

open Finset Polynomial

variable {F : Type*} [Field F] [DecidableEq F]

theorem off_zero {k : ℕ} (P Q : F[X]) (Z : Finset F) (hz : 0 ∉ Z)
    (hp : P.IsMonicOfDegree (k+2)) (hq : Q.IsMonicOfDegree (k+2))
    (h0 : P.eval 0 = Q.eval 0) (hne : P ≠ Q) :
    (Z.filter fun z => P.eval z = Q.eval z).card ≤ k := by
  let S := Z.filter fun z => P.eval z = Q.eval z
  have hdeg := IsMonicOfDegree.natDegree_sub_lt (by omega : k+2 ≠ 0) hp hq
  have he : 0 ∉ S := fun h => hz (mem_filter.mp h).1
  have hc : (insert 0 S).card ≤ (P-Q).natDegree := by
    apply card_le_degree_of_subset_roots
    intro z h
    refine (mem_roots (sub_ne_zero.mpr hne)).mpr ?_
    change (P-Q).eval z = 0
    rw [eval_sub, sub_eq_zero]
    rcases mem_insert.mp (show z ∈ insert 0 S from h) with rfl | hs
    · exact h0
    · exact (mem_filter.mp hs).2
  rw [card_insert_of_notMem he] at hc
  change S.card ≤ k
  omega

/-- Sum over all ordered pairs with the prescribed common product.
The index can carry multiplicities even for identical polynomials. -/
theorem collision_count {ι : Type*} {k : ℕ} (D : Finset ι) (P Q : ι → F[X])
    (Z : Finset F) (hz : 0 ∉ Z)
    (hp : ∀ i ∈ D, (P i).IsMonicOfDegree (k+2))
    (hq : ∀ i ∈ D, (Q i).IsMonicOfDegree (k+2))
    (h0 : ∀ i ∈ D, (P i).eval 0 = (Q i).eval 0) :
    ∑ i ∈ D, (Z.filter fun z => (P i).eval z = (Q i).eval z).card ≤
      D.card * k + (D.filter fun i => P i = Q i).card * Z.card := by
  calc
    _ ≤ ∑ i ∈ D, (k + if P i = Q i then Z.card else 0) := by
      refine sum_le_sum fun i hi => ?_
      by_cases e : P i = Q i
      · rw [if_pos e]
        exact (card_filter_le _ _).trans (Nat.le_add_left _ _)
      · rw [if_neg e, add_zero]
        exact off_zero _ _ Z hz (hp i hi) (hq i hi) (h0 i hi) e
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp

/-- Discard shifts with excessive moment before controlling the small orders. -/
theorem exceptional {ι : Type*} (Z : Finset ι) (E : ι → ℝ) (B M : ℝ)
    (h : ∀ z ∈ Z, 0 ≤ E z) (hb : ∑ z ∈ Z, E z ≤ Z.card * B) :
    ((Z.filter fun z => M ≤ E z).card : ℝ) * M ≤ Z.card * B := by
  calc
    _ = ∑ _z ∈ Z.filter (fun z => M ≤ E z), M := by simp
    _ ≤ ∑ z ∈ Z.filter (fun z => M ≤ E z), E z :=
      sum_le_sum fun _ hz => (mem_filter.mp hz).2
    _ ≤ ∑ z ∈ Z, E z := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun z hz _ => h z hz)
    _ ≤ _ := hb

/-- The two exceptional proportions after adding the small-order term. -/
theorem proportions :
    (4.005:ℝ)/475 + 0.000005 < 0.01 ∧ (8.00001:ℝ)/425 + 0.000005 < 0.02 := by
  norm_num

theorem all_points (n : ℕ) (h : 2^60 ≤ n * 30) : 38430716820228233 ≤ n := by
  omega

#print axioms off_zero
#print axioms collision_count
#print axioms exceptional
#print axioms proportions
#print axioms all_points

end ProximityGap.PaleyLocatorShifts
