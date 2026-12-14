/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Legendre family and the fourth Paley moment

Inversion accounts for the term at infinity even when the input vanishes.
The last estimate accepts a bound on the number of parameters near either
Hasse endpoint and a bound on collisions among the parameter labels.
-/

namespace ProximityGap.PaleyTraceEndpoints

open Finset

variable {F : Type*} [Field F] [Fintype F] (χ : F → ℝ)

noncomputable def quartic (a b c d : F) : ℝ :=
  ∑ t, χ ((t - a) * (t - b) * (t - c) * (t - d))

noncomputable def legendre (l : F) : ℝ := ∑ t, χ (t * (t - 1) * (t - l))

noncomputable def moved (a b c d t : F) : F :=
  (1 + (d - a) * t) * (1 + (d - b) * t) * (1 + (d - c) * t)

variable (hm : ∀ u v, χ (u * v) = χ u * χ v)
  (hs : ∀ u : F, u ≠ 0 → χ (u ^ 2) = 1) (hz : χ 0 = 0)

include hm hs hz in
theorem invert (a b c d : F) :
    quartic χ a b c d + 1 = ∑ t, χ (moved a b c d t) := by
  classical
  have ho : χ 1 = 1 := by simpa using hs 1 one_ne_zero
  have h : (∑ t : F, if t = d then (1 : ℝ) else 0) = 1 := by simp
  unfold quartic
  rw [← h, ← sum_add_distrib]
  refine Fintype.sum_equiv ((Equiv.subRight d).trans (Equiv.inv F)) _ _ fun t => ?_
  change χ _ + (if t = d then 1 else 0) = χ (moved a b c d (t - d)⁻¹)
  by_cases ht : t = d
  · simp [ht, moved, hz, ho]
  have hd := sub_ne_zero.mpr ht
  have he : (t - a) * (t - b) * (t - c) * (t - d) =
      moved a b c d (t - d)⁻¹ * ((t - d) ^ 2) ^ 2 := by
    unfold moved
    field_simp
    ring
  rw [ite_eq_right ht, add_zero, he, hm, hs _ (pow_ne_zero 2 hd), mul_one]

omit [Fintype F] in
private theorem factor (a d : F) (ha : a ≠ d) (u : F) :
    1 + (d - a) * u = (d - a) * (u - (a - d)⁻¹) := by
  have h := sub_ne_zero.mpr ha
  field_simp
  ring

include hm hs hz in
theorem normalize (a b c d : F) (ha : a ≠ d) (hb : b ≠ d) (hc : c ≠ d)
    (hslope : (b - d)⁻¹ - (a - d)⁻¹ ≠ 0) :
    let s := (b - d)⁻¹ - (a - d)⁻¹
    let l := ((c - d)⁻¹ - (a - d)⁻¹) / s
    quartic χ a b c d + 1 =
      χ ((d - a) * (d - b) * (d - c) * s ^ 3) * legendre χ l := by
  intro s l
  have hs' : s ≠ 0 := hslope
  let e : F ≃ F :=
    { toFun := fun t => (a - d)⁻¹ + s * t
      invFun := fun u => (u - (a - d)⁻¹) / s
      left_inv := by intro t; field_simp; ring
      right_inv := by intro u; field_simp; ring }
  rw [invert χ hm hs hz]
  unfold legendre
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun t => ?_
  rw [← hm]
  congr 1
  unfold moved
  rw [factor _ _ ha, factor _ _ hb, factor _ _ hc]
  change _ = (d - a) * ((a - d)⁻¹ + s * t - (a - d)⁻¹) *
    ((d - b) * ((a - d)⁻¹ + s * t - (b - d)⁻¹)) *
    ((d - c) * ((a - d)⁻¹ + s * t - (c - d)⁻¹))
  have he : (b - d)⁻¹ = s + (a - d)⁻¹ := by unfold s; ring
  have hl : (c - d)⁻¹ = l * s + (a - d)⁻¹ := by
    unfold l
    rw [div_mul_cancel₀ _ hs', sub_add_cancel]
  rw [he, hl]
  ring

omit [Fintype F] in
include hm hs in
theorem abs_unit (x : F) (hx : x ≠ 0) : |χ x| = 1 := by
  have he := hs x hx
  rw [sq, hm] at he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show χ x ^ 2 = (1 : ℝ) ^ 2 by simpa [sq] using he)
    with h | h <;> simp [h]

variable {ι : Type*} [Fintype ι]

/-- If the exceptional count times collision energy costs at most one
quarter of the squared mass, half the mass must miss the exception. -/
theorem half (r : ι → ℝ) (H : Finset ι) (hr : ∀ i, 0 ≤ r i)
    (h : 4 * H.card * (∑ i, r i ^ 2) ≤ (∑ i, r i) ^ 2) :
    2 * (∑ i ∈ H, r i) ≤ ∑ i, r i := by
  have he : (∑ i ∈ H, r i ^ 2) ≤ ∑ i, r i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ H) (fun i _ _ => sq_nonneg _)
  have hc := (sq_sum_le_card_mul_sum_sq (s := H) (f := r)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  have ht : 0 ≤ ∑ i, r i := sum_nonneg fun i _ => hr i
  nlinarith

theorem endpoint (r t : ι → ℝ) (H : Finset ι) (hr : ∀ i, 0 ≤ r i)
    (h : 4 * H.card * (∑ i, r i ^ 2) ≤ (∑ i, r i) ^ 2)
    (M e : ℝ) (he : 0 ≤ e) (ht : ∀ i, t i ≤ M)
    (hout : ∀ i ∉ H, t i ≤ M - e) :
    (∑ i, r i * t i) ≤ (M - e / 2) * ∑ i, r i := by
  classical
  calc
    _ ≤ ∑ i, ((M - e) * r i + e * (if i ∈ H then r i else 0)) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ H
      · rw [ite_eq_left hi]
        nlinarith [mul_le_mul_of_nonneg_left (ht i) (hr i)]
      · rw [ite_eq_right hi]
        nlinarith [mul_le_mul_of_nonneg_left (hout i hi) (hr i)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_mem, univ_inter]
      linarith [mul_le_mul_of_nonneg_left (half r H hr h) he]

/-- Transfer a nonnegative expansion in even symmetric powers to a bound
on a set of large traces. The constant coefficient is kept separate. -/
theorem tail {κ : Type*} [Fintype κ] (S : Finset ι)
    (v : ι → ℝ) (b d : κ → ℝ) (u : κ → ι → ℝ) (a C D t : ℝ)
    (hv : ∀ i, 0 ≤ v i) (ht : ∀ i ∈ S, t ≤ v i) (hb : ∀ j, 0 ≤ b j)
    (hc : 0 ≤ C) (hd : (∑ j, b j * d j) ≤ D)
    (hu : ∀ j, (∑ i, u j i) ≤ d j * C)
    (hexp : ∀ i, v i = a + ∑ j, b j * u j i) :
    S.card * t ≤ Fintype.card ι * a + D * C := by
  calc
    _ = ∑ _i ∈ S, t := by simp
    _ ≤ ∑ i ∈ S, v i := sum_le_sum ht
    _ ≤ ∑ i, v i := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hv i)
    _ = Fintype.card ι * a + ∑ j, b j * ∑ i, u j i := by
      simp_rw [hexp]
      rw [sum_add_distrib, sum_comm]
      simp [mul_sum]
    _ ≤ Fintype.card ι * a + (∑ j, b j * d j) * C := by
      rw [sum_mul]
      refine add_le_add le_rfl (sum_le_sum fun j _ => ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hu j) (hb j)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hc)

#print axioms tail
#print axioms invert
#print axioms normalize
#print axioms abs_unit
#print axioms half
#print axioms endpoint

end ProximityGap.PaleyTraceEndpoints
