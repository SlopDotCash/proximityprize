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

/-- A whole interval of excess heights can be checked at two endpoints.
The summands are the positive parts of the remaining coefficient widths.
The offset can include an affine upper bound for the quotient losses. -/
theorem envelope {ι : Type*} (jets : Finset ι) (width slope : ι → ℝ)
    (lo hi e d a cap : ℝ) (hlt : lo < hi) (hl : lo ≤ e) (hr : e ≤ hi)
    (left : (∑ i ∈ jets, max (width i - slope i * lo) 0) + d + a * lo ≤ cap)
    (right : (∑ i ∈ jets, max (width i - slope i * hi) 0) + d + a * hi ≤ cap) :
    (∑ i ∈ jets, max (width i - slope i * e) 0) + d + a * e ≤ cap := by
  have h₀ : 0 ≤ hi - e := sub_nonneg.mpr hr
  have h₁ : 0 ≤ e - lo := sub_nonneg.mpr hl
  have h₂ : 0 < hi - lo := sub_pos.mpr hlt
  have h := Finset.sum_le_sum (s := jets) (f := fun i =>
      (hi - lo) * max (width i - slope i * e) 0) (g := fun i =>
      (hi - e) * max (width i - slope i * lo) 0 +
      (e - lo) * max (width i - slope i * hi) 0) (by
    intro i _
    rcases le_total (width i - slope i * e) 0 with hn | hp
    · rw [max_eq_right hn, mul_zero]
      exact add_nonneg (mul_nonneg h₀ (le_max_right _ _)) (mul_nonneg h₁ (le_max_right _ _))
    · rw [max_eq_left hp]
      calc
        _ = (hi - e) * (width i - slope i * lo) + (e - lo) * (width i - slope i * hi) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h₀)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) h₁))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ h₂
  linarith only [h, mul_le_mul_of_nonneg_left left h₀, mul_le_mul_of_nonneg_left right h₁]

/-- Converting a bounded list of tests into a site inequality for arbitrary
natural contacts. The rank is zero from the endpoint onward. -/
theorem finite_tests (r : ℕ → ℕ) (last : ℕ) (a b s H C V : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : ∀ g, last ≤ g → r g = 0)
    (test : ∀ g ≤ last, ∃ x : ℝ,
      ((x = 0 ∧ 0 ≤ a * (g - H) + 2 * b * (x - s)) ∨
       a * (g - H) + 2 * b * (x - s) = 0 ∨
       (x = 1 ∧ a * (g - H) + 2 * b * (x - s) ≤ 0)) ∧
       0 < (r g : ℝ) + C + a * (x * (g - H)) + b * ((x - s) ^ 2 - V))
    (g : ℕ) (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 < (r g : ℝ) + C + a * (p * (g - H)) + b * ((p - s) ^ 2 - V) := by
  let j := min g last
  obtain ⟨x, hx, pos⟩ := test j (min_le_right _ _)
  have h := vertex (a * (j - H)) b s ((r j : ℝ) + C - b * V) x p hb hp hp' hx
    (by linarith only [pos])
  have hr : r j = r g := by
    rcases le_total g last with hgl | hlg
    · simp [j, min_eq_left hgl]
    · simp [j, min_eq_right hlg, hz g hlg, hz last le_rfl]
  rw [hr] at h
  have hj : (j : ℝ) ≤ g := by exact_mod_cast min_le_left g last
  linarith only [h, mul_le_mul_of_nonneg_left hj (mul_nonneg ha hp)]

#print axioms envelope
#print axioms finite_tests
#print axioms vertex
#print axioms tail
#print axioms exists_cut

end ProximityGap.StoppedQuotient
