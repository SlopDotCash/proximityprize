/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Coupling the error partitions at two messages

A shared cell of the two partitions forces equality of normalized errors.
The cell weights below give a lower bound on their number of pairs. A
symmetric transition on messages turns this into a bound on the sum of
their direction scores. These are local steps in the proof in
`list-coupled-directions.md`. The line count and pencil enumeration
are separate mathematical inputs.
-/

set_option autoImplicit false

namespace ProximityGap.ListCoupledDirections
open Finset

section Neighbours
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- After dividing by the vanisher of the common 31 hits, the two
residuals change by the same vector. Two proportionalities off the
line of that vector force the normalized residuals to coincide. -/
theorem cell_equal (x y d : V) (a b : K) (h : y = a • x)
    (h' : y - d = b • (x - d))
    (ind : ∀ c e : K, c • x = e • d → c = 0 ∧ e = 0) : y = x := by
  have eq : (a - b) • x = (1 - b) • d := by
    rw [sub_smul, sub_smul, one_smul, ← h]
    rw [smul_sub] at h'
    rw [sub_eq_iff_eq_add.mp h']
    abel
  obtain ⟨ab, ob⟩ := ind _ _ eq
  rw [h, sub_eq_zero.mp ab, ← sub_eq_zero.mp ob, one_smul]

/-- If two deletions from the same selector have one shared root,
their locator ratios at a fixed pair of exterior sites distinguish them. -/
theorem unique_partner {x y u v w : K} (hne : x ≠ y) (hx : x ≠ u) (hy : y ≠ u)
    (eq : (x - u) * (x - v) * ((y - u) * (y - w)) =
      (x - u) * (x - w) * ((y - u) * (y - v))) : v = w := by
  have h : (x-u)*(y-u)*((x-y)*(v-w)) = 0 := by linear_combination eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)))).resolve_left
      (sub_ne_zero.mpr hne))

end Neighbours

/-- A cell with z labels and row and column weights a and b. The
linear term in ab matters even for cells containing a single site. -/
theorem cell_cost (z : ℕ) (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 1) (hb' : b ≤ 1) :
    3 * z * (a + b - 1) - 3*(a*b) - 3*(a*b)^2 ≤ (z : ℚ) * (z - 1) / 2 := by
  have hz : (0 : ℚ) ≤ z := by positivity
  have hab : a*b ≤ 1 := (mul_le_mul_of_nonneg_right ha' hb).trans (by simpa using hb')
  have hp := mul_nonneg ha hb
  have hh := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have step := mul_le_mul_of_nonneg_left
    (show a + b - 1 ≤ a*b by linarith) hz
  suffices key : 3 * z * (a*b) - 3*(a*b) - 3*(a*b)^2 ≤
      (z : ℚ) * (z - 1) / 2 by linarith
  generalize a*b = u at hab hp ⊢
  rcases le_or_gt z 3 with h|h
  · interval_cases z <;> norm_num <;> nlinarith [sq_nonneg (u-1), sq_nonneg (2*u-1)]
  · have hz4 : (4 : ℚ) ≤ z := by exact_mod_cast (show 4 ≤ z by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr hz4) (sub_nonneg.mpr hab), sq_nonneg (u-1)]

/-- The 5 by 37 grid makes the earlier proposed ceiling 280 false. -/
theorem grid_counterexample :
    (2*38^2 + 5*37^2 + 37*5^2 : ℚ)/38 = 280 + 9/19 := by norm_num

/-- The sum of the squares of the row (or column) weights is at most
one thirty-eighth of the score outside the shared direction. -/
theorem row_square (s : ℚ) (hs : 0 ≤ s) :
    38 * min 1 (s / 38) ^ 2 ≤ s * min 1 (s / 38) := by
  have h : 0 ≤ min 1 (s / 38) := le_min (by norm_num) (by positivity)
  have h' : 38 * min 1 (s / 38) ≤ s := by
    linarith [min_le_right (1 : ℚ) (s / 38)]
  nlinarith [mul_le_mul_of_nonneg_right h' h]

/-- Multiply the two bounds on squared weights. -/
theorem cross_cost (r c u v : ℚ) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hu : 38 * r ≤ u) (hv : 38 * c ≤ v) :
    5776 * (r*c) ≤ (u+v)^2 := by
  have := mul_le_mul hu hv (by linarith : 0 ≤ 38*c) (by linarith : 0 ≤ u)
  nlinarith [sq_nonneg (u-v)]

/-- b is the combined score off the common direction plus its
excess over 38. The common direction has capped size y. -/
theorem coupled (b y p : ℚ) (hy0 : 0 ≤ y) (hy : y ≤ 38) (size : b ≤ 446)
    (hp : 0 ≤ p)
    (cells : 3 * (b - 223 + y) - 3 * (223 - y) ^ 2 / 1444 - 3 * b ^ 2 / 5776 ≤ p) :
    b + 2*y ≤ 293 + 2*p/5 := by
  rcases le_or_gt (b + 2*y) 293 with h|h
  · linarith
  have low : 217 ≤ b := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr size),
    mul_nonneg hy0 (sub_nonneg.mpr hy)]

/-- A symmetric transition preserves every total, also for selectors
which have no different extension and are sent to themselves. -/
theorem stationary {ι : Type*} (s : Finset ι) (w : ι → ι → ℚ) (f : ι → ℚ)
    (symm : ∀ i j, w i j = w j i) (mass : ∀ i ∈ s, ∑ j ∈ s, w i j = 1) :
    ∑ i ∈ s, ∑ j ∈ s, w i j * (f i + f j) = 2 * ∑ i ∈ s, f i := by
  have h : ∑ i ∈ s, ∑ j ∈ s, w i j * f i = ∑ i ∈ s, f i := by
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_mul, mass i hi, one_mul]
  simp only [mul_add, sum_add_distrib]
  rw [h, sum_comm (s := s) (t := s) (f := fun i j => w i j * f j)]
  have e : ∑ j ∈ s, ∑ i ∈ s, w i j * f j = ∑ j ∈ s, f j := by
    refine Eq.trans ?_ h
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [symm i j]
  rw [e, two_mul]

/-- The two weighted counts and the diagonal correction bound the
combined direction score. V and E pay for classes exceeding 38. -/
theorem score (m t a p v e q budget : ℚ)
    (lower : 2 * a ≤ 293 * m + 2 * p / 5 + v + (2 * t - 293) * q)
    (upper : 528 * p ≤ 38 * a + e - t * m + 21120 * budget) :
    2602*a ≤ (386760-t)*m + e + 1320*v + 21120*budget + 1320*(2*t-293)*q := by
  linarith

/-- Tangent estimate on the loss per site, with equality at s = 28. -/
theorem tangent (s t : ℚ) (hs : 0 ≤ s) :
    s*(s-1)*(2*t-s-2) ≤ s*((2*t-57)*s + 786-2*t) := by
  nlinarith [mul_nonneg hs (sq_nonneg (s-28))]

#print axioms cell_equal
#print axioms unique_partner
#print axioms cell_cost
#print axioms grid_counterexample
#print axioms row_square
#print axioms cross_cost
#print axioms coupled
#print axioms stationary
#print axioms score
#print axioms tangent

end ProximityGap.ListCoupledDirections
