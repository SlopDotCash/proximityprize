/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A loss at every uncovered agreement of a tangent in the head line

The moments refer to cropped cores. Coverage refers to the entire affine line,
including sites outside those cores. All graph and incidence inputs are explicit.
-/

set_option autoImplicit false

namespace ProximityGap.McaCoveredHits
open Finset

/-- At a retained regular hit, evaluating the determinant of the tangent
against the primitive direction also tests the received pair. -/
theorem regular_covered {F : Type*} [CommRing F] (p z u v w a b h k : F)
    (hit : p = u + z * v) (regular : w = v)
    (tangent : (p - z * w - a) * k = (w - b) * h) :
    (u - a) * k = (v - b) * h := by
  rw [hit, regular, add_sub_cancel_right] at tangent
  exact tangent

private theorem consecutive (w a : ℤ) : 0 ≤ (w - a) * (w - a - 1) := by
  rcases le_or_gt w a with hw | hw
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- Apply the adjacent-integer inequality on covered sites, using the lower
pair of roots precisely at the selected hits. This version is integral. -/
theorem covered_moment {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (w : ι → ℤ) (u v : ℤ) :
    (v - u) * (u + v + 1) * ((S ∩ T).card : ℤ) ≤
      2 * (v - u) * (∑ x ∈ S ∩ T, w x) +
      (∑ x ∈ S, w x * (w x - 1)) -
      2 * v * (∑ x ∈ S, w x) + v * (v + 1) * (S.card : ℤ) := by
  have aux : ∀ x ∈ S,
      (if x ∈ T then (v - u) * (u + v + 1) else 0) ≤
      (if x ∈ T then 2 * (v - u) * w x else 0) +
      w x * (w x - 1) - 2 * v * w x + v * (v + 1) := by
    intro x _
    by_cases hx : x ∈ T
    · simp only [if_pos hx]
      nlinarith only [consecutive (w x) u]
    · simp only [if_neg hx]
      nlinarith only [consecutive (w x) v]
  have he : S.filter (· ∈ T) = S ∩ T := by ext; simp
  have h := Finset.sum_le_sum aux
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_filter, he, ← mul_sum,
    sum_const, nsmul_eq_mul] at h
  linarith only [h]

/-- Each head can have at most d hits on the selected set of a non-head.
The pair and first moments of the cropped marks give the two other inputs. -/
theorem covered_bound {ι : Type*} [DecidableEq ι] (S T : Finset ι)
    (w : ι → ℤ) (u v j C d l n : ℤ)
    (hu : 0 ≤ u) (huv : u < v)
    (slots : (S.card : ℤ) ≤ n)
    (marks : (∑ x ∈ S, w x) = j * C)
    (pairs : (∑ x ∈ S, w x * (w x - 1)) ≤ j * (j - 1) * (d - l))
    (roots : (∑ x ∈ S ∩ T, w x) ≤ j * d) :
    (v - u) * (u + v + 1) * ((S ∩ T).card : ℤ) ≤
      2 * (v - u) * j * d + j * (j - 1) * (d - l) -
      2 * v * j * C + v * (v + 1) * n := by
  have h := covered_moment S T w u v
  rw [marks] at h
  have hs := mul_le_mul_of_nonneg_left slots
    (show 0 ≤ v * (v + 1) from mul_nonneg (by omega) (by omega))
  have hd := mul_le_mul_of_nonneg_left roots (show 0 ≤ 2 * (v - u) by omega)
  linarith only [h, hs, hd, pairs]

/-- The section must lose all selected hits outside the covered set.
The strict integer test supplies a rounded bound without division. -/
theorem forced_losses {ι : Type*} [DecidableEq ι] (S T lost : Finset ι)
    (cap denom price : ℤ) (pos : 0 < denom)
    (regular : ∀ x ∈ T, x ∉ lost → x ∈ S)
    (moment : denom * ((S ∩ T).card : ℤ) ≤ price)
    (rounding : price < denom * (cap + 1)) :
    (T.card : ℤ) - cap ≤ (lost.card : ℤ) := by
  have ht : T ⊆ (S ∩ T) ∪ lost := by
    intro x hx
    by_cases he : x ∈ lost
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_inter.mpr ⟨regular x hx he, hx⟩)
  have hc := (card_le_card ht).trans (card_union_le _ _)
  have bound : ((S ∩ T).card : ℤ) < cap + 1 := by
    by_contra! h
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left h pos.le).trans moment)) rounding
  omega

/-- Only the unpaid part of the on-line population needs the polar bound.
The separate small-degree exclusions do not enter this calculation. -/
theorem graph_price (off on budget auxiliary charge polar credit offCost onCost : ℤ)
    (hon : on ≤ polar) (paid : offCost + onCost ≤ budget)
    (outside : charge * off ≤ offCost + auxiliary)
    (inside : credit * on ≤ onCost) (clip : credit ≤ charge) :
    charge * (off + on) ≤ budget + auxiliary + (charge - credit) * polar := by
  have h := mul_le_mul_of_nonneg_left hon (sub_nonneg.mpr clip)
  linarith only [h, paid, outside, inside]

/-- A site without any marks contributes at least u(u+1), after scaling
the fractional weight by its common denominator. -/
theorem zero_site_credit (w u v y U : ℤ) (hu : 0 ≤ u) (huv : u < v)
    (hy : 0 ≤ y) (hyU : y ≤ U) :
    (if w = 0 then U * u * (u + 1) else 0) ≤
      U * ((w - v) * (w - v - 1)) + (v - u) * (2 * w - u - v - 1) * y := by
  have hc := mul_nonneg (sub_nonneg.mpr hyU) (consecutive w v)
  have hd := mul_nonneg hy (consecutive w u)
  by_cases h : w = 0
  · subst w
    rw [if_pos rfl]
    have hm := mul_nonneg (sub_nonneg.mpr hyU)
      (mul_nonneg (show 0 ≤ v - u by omega) (show 0 ≤ u + v + 1 by omega))
    nlinarith only [hm]
  · rw [if_neg h]
    nlinarith only [hc, hd]

/-- The integer occupancy sum with an explicit rebate for zero sites.
The weight y is the intersection multiplicity and U the base degree. -/
theorem trimmed_moment {ι : Type*} (S : Finset ι) (w y : ι → ℤ)
    (u v U : ℤ) (hu : 0 ≤ u) (huv : u < v)
    (hy : ∀ x ∈ S, 0 ≤ y x) (hyU : ∀ x ∈ S, y x ≤ U) :
    (v - u) * (u + v + 1) * (∑ x ∈ S, y x) ≤
      2 * (v - u) * (∑ x ∈ S, w x * y x) +
      U * ((∑ x ∈ S, w x * (w x - 1)) - 2 * v * (∑ x ∈ S, w x) +
        v * (v + 1) * (S.card : ℤ) - u * (u + 1) * ((S.filter (w · = 0)).card : ℤ)) := by
  have h := sum_le_sum (fun x hx => zero_site_credit (w x) u v (y x) U hu huv
    (hy x hx) (hyU x hx))
  have eq : (∑ x ∈ S, (U * ((w x - v) * (w x - v - 1)) +
        (v - u) * (2 * w x - u - v - 1) * y x)) =
      ∑ x ∈ S, (U * (w x * (w x - 1)) - (2 * v * U) * w x +
        U * v * (v + 1) + 2 * (v - u) * (w x * y x) -
        (v - u) * (u + v + 1) * y x) := by
    apply sum_congr rfl
    intro x _
    ring
  rw [eq] at h
  simp only [← sum_filter, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    sum_const, nsmul_eq_mul] at h
  linarith only [h]

/-- Clear the denominator of the correction f / scale. A negative curve
cannot satisfy the trimmed bound if r rich heads all miss its generic point.
Here mass and degree are unnormalized. -/
theorem correction_exclusion (scale f mass degree U d M R A : ℤ)
    (hf : 0 < f) (hs : 0 < scale) (hU : 0 ≤ U)
    (hR : 0 < R) (margin : 0 < scale * M - R * f)
    (size : d * U ≤ degree)
    (negative : scale * degree < f * mass)
    (moment : M * mass ≤ R * degree + U * A)
    (certificate : f * A ≤ (scale * M - R * f) * d) : False := by
  have h1 := mul_lt_mul_of_pos_left negative hR
  have h2 := mul_le_mul_of_nonneg_left moment hs.le
  have h3 := mul_le_mul_of_nonneg_left certificate hU
  have h4 := mul_le_mul_of_nonneg_left size margin.le
  have hh : (scale * M - R * f) * mass < scale * U * A := by
    linarith only [h1, h2]
  have h5 := mul_lt_mul_of_pos_left hh hf
  have h6 := mul_lt_mul_of_pos_left negative margin
  have h7 := mul_le_mul_of_nonneg_left h3 hs.le
  have h8 := mul_le_mul_of_nonneg_left h4 hs.le
  linarith only [h5, h6, h7, h8]

#print axioms zero_site_credit
#print axioms trimmed_moment
#print axioms correction_exclusion
#print axioms regular_covered
#print axioms covered_moment
#print axioms covered_bound
#print axioms forced_losses
#print axioms graph_price
end ProximityGap.McaCoveredHits
