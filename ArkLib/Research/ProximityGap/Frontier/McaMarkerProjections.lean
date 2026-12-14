/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Disjoint defects in projections of a family of agreement masks

Each individual evaluation can leave the dual row undetermined on its
own fiber. A single relation between the evaluations removes all these
defects when their union is too small to support a codeword.
-/
set_option autoImplicit false
namespace ProximityGap.McaMarkerProjections
open Finset

variable {K I X : Type*} [Field K]

/-- A line through two points of the graph determines its coefficients. -/
theorem recover {a b u v t s : K} (h : t ≠ s)
    (ht : a + t * b = u + t * v) (hs : a + s * b = u + s * v) :
    a = u ∧ b = v := by
  have hz : (t - s) * (b - v) = 0 := by linear_combination ht - hs
  have hb := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h))
  rw [hb] at ht
  exact ⟨add_right_cancel ht, hb⟩

/-- Three distinct challenges in the same group force the coefficient
of the extra copy of the rational center in the direction row to be zero. -/
theorem calibrate {a b c d u v r s t : K} (hv : v ≠ 0)
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : a + r * b = (c + r * d) * (u + r * v))
    (hs : a + s * b = (c + s * d) * (u + s * v))
    (ht : a + t * b = (c + t * d) * (u + t * v)) :
    d = 0 ∧ a = c * u ∧ b = c * v := by
  have hz : ((r - s) * (r - t) * (s - t) * v) * d = 0 := by
    linear_combination (t - s) * hr + (r - t) * hs + (s - r) * ht
  have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hrs)
    (sub_ne_zero.mpr hrt)) (sub_ne_zero.mpr hst)) hv
  have hd := (mul_eq_zero.mp hz).resolve_left hn
  subst d
  refine ⟨rfl, recover hrs ?_ ?_⟩
  · rw [hr]
    ring
  · rw [hs]
    ring

/-- Two neighbors with distinct weights resolve the unknown value
on the negative fiber of a marker. -/
theorem negativeFiber {a b w z y : K} (h : z ≠ y)
    (hz : a + z * b = z * w) (hy : a + y * b = y * w) :
    a = 0 ∧ b = w := by
  apply recover h
  · simpa using hz
  · simpa using hy

/-- An identity on the complement of the marked fibers extends to
the entire grid for sums of codewords. For disjoint fibers, such an
extension determines every summand separately. -/
theorem disjointDefects [Fintype I] (fiber : I → Set X)
    (separate : ∀ i j x, x ∈ fiber i → x ∈ fiber j → j = i)
    (row code : I → X → K)
    (off : ∀ i x, x ∉ fiber i → row i x = code i x)
    (relation : ∀ x, ∑ i, row i x = 0)
    (unique : (∀ x, (∀ i, x ∉ fiber i) → ∑ i, code i x = 0) →
      ∀ x, ∑ i, code i x = 0) :
    ∀ i, row i = code i := by
  classical
  have global : ∀ x, ∑ i, code i x = 0 := by
    apply unique
    intro x hx
    simpa only [fun i => off i x (hx i)] using relation x
  intro i
  funext x
  by_cases hx : x ∈ fiber i
  · have h : ∑ j, (row j x - code j x) = 0 := by
      rw [sum_sub_distrib, relation, global, sub_self]
    rw [sum_eq_single i] at h
    · exact sub_eq_zero.mp h
    · intro j _ hji
      exact sub_eq_zero.mpr (off j x fun hj => hji (separate i j x hx hj))
    · simp
  · exact off i x hx

/-- A shortening retaining two repeated cores cannot put them in
the same group. Here uniqueness on the overlap and on each core
has already identified the common pair of explanations. -/
theorem groupAgreement {u v p q : X → K} (core group : Set X)
    {t s : K} (distinct : t ≠ s)
    (base : ∀ x ∈ core, u x = p x ∧ v x = q x)
    (left : ∀ x ∈ group, u x + t * v x = p x + t * q x)
    (right : ∀ x ∈ group, u x + s * v x = p x + s * q x) :
    ∀ x ∈ core ∪ group, u x = p x ∧ v x = q x := by
  rintro x (h | h)
  · exact base x h
  · exact recover distinct (left x h) (right x h)

/-- Even excluding one marker from the shared ordinary sites,
the two pole fibers give enough points for interpolation. -/
theorem overlap (m : ℕ) (hm : 0 < m) :
    128 * m ≤ (131 - 4 - 1) * m + (m - 1) + 2 * m ∧
    128 * m ≤ (256 - 91) * m := by
  omega

end ProximityGap.McaMarkerProjections

#print axioms ProximityGap.McaMarkerProjections.recover
#print axioms ProximityGap.McaMarkerProjections.calibrate
#print axioms ProximityGap.McaMarkerProjections.negativeFiber
#print axioms ProximityGap.McaMarkerProjections.disjointDefects
#print axioms ProximityGap.McaMarkerProjections.groupAgreement
#print axioms ProximityGap.McaMarkerProjections.overlap
