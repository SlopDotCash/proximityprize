/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TelescopingQuotient
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quotient comparison with a nonempty final support

The dimension inequality can use the exact local ranks at the last step.
A quadratic certificate per site, the contact sum bound and a variance
bound suffice. The construction of the local spaces, their ranks and
the numerical certificates are separate inputs.
-/

namespace ProximityGap.StoppedQuotient

open Finset TelescopingQuotient

/-- A clipped minimizer of a convex quadratic on the unit interval. -/
theorem vertex (a b s c x y : ℝ) (hb : 0 ≤ b) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hx : (x = 0 ∧ 0 ≤ a + 2 * b * (x - s)) ∨ a + 2 * b * (x - s) = 0 ∨
      (x = 1 ∧ a + 2 * b * (x - s) ≤ 0))
    (test : 0 < c + a * x + b * (x - s) ^ 2) :
    0 < c + a * y + b * (y - s) ^ 2 := by
  have h : 0 ≤ (a + 2 * b * (x - s)) * (y - x) := by
    rcases hx with ⟨rfl, ha⟩ | ha | ⟨rfl, ha⟩
    · exact mul_nonneg ha (by simpa using hy)
    · rw [ha, zero_mul]
    · exact mul_nonneg_of_nonpos_of_nonpos ha (sub_nonpos.mpr hy')
  linarith only [test, h, mul_nonneg hb (sq_nonneg (y - x))]

/-- After the local rank vanishes the unbounded contact tail requires
just the test at its left endpoint. -/
theorem tail (a p c t g : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (ht : t ≤ g)
    (test : 0 < c + a * p * t) :
    0 < c + a * p * g :=
  lt_of_lt_of_le test (add_le_add_right (mul_le_mul_of_nonneg_left ht (mul_nonneg ha hp)) _)

/-- If the per-site tests hold and the loss from the terminal source
has the stated slope, one quotient stage has a strict dimension gain.
The contact error e is paid just once. The per-site constants are
in units of rank, so no division by the size of the grid is required. -/
theorem exists_cut {ι : Type*} (sites : Finset ι) (hne : sites.Nonempty)
    (S B R Z : ℕ → ℕ) (gap J : ℕ) (r : ι → ℕ) (p g : ι → ℝ)
    (a b s V H e C F : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cost : ∀ i < J, B (i + 1) ≤ S (i + 1) + gap * Z (i + 1))
    (localRank : ∑ i ∈ sites, r i ≤ R J)
    (initial : (sites.card : ℝ) * C + R 0 + (↑(gap * total Z J) : ℝ) + F ≤ S 0)
    (terminal : (S J : ℝ) + a * e ≤ F)
    (contact : ∑ i ∈ sites, p i * (g i - H) ≤ e)
    (variance : ∑ i ∈ sites, ((p i - s) ^ 2 - V) ≤ 0)
    (test : ∀ i ∈ sites, 0 < (r i : ℝ) + C + a * (p i * (g i - H)) +
        b * ((p i - s) ^ 2 - V)) :
    ∃ i < J, R i + B (i + 1) < S i + R (i + 1) := by
  by_contra hn
  have fail : ∀ i < J, S i + R (i + 1) ≤ R i + B (i + 1) :=
    fun i hi => le_of_not_gt (fun h => hn ⟨i, hi, h⟩)
  have hbad : (S 0 : ℝ) + R J ≤ R 0 + (S J : ℝ) + ↑(gap * total Z J) := by
    exact_mod_cast telescope S B R Z gap J cost fail
  have hr : ∑ i ∈ sites, (r i : ℝ) ≤ (R J : ℝ) := by exact_mod_cast localRank
  have hs := Finset.sum_pos test hne
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  linarith only [hs, hbad, hr, terminal, initial, mul_le_mul_of_nonneg_left contact ha,
    mul_le_mul_of_nonneg_left variance hb]

#print axioms vertex
#print axioms tail
#print axioms exists_cut

end ProximityGap.StoppedQuotient
