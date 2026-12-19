/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Field.Subfield.Defs

/-!
# The split cubic obstruction for a union of cosets

Work over an extension K of a field of constants F, with indeterminate T.
If the ratio of three differences is nonconstant then the cubic equation
coming from the three other error locators has no polynomial root.
-/

namespace ProximityGap.ShiftedCosetCubic

open Polynomial

variable {F K : Type*} [Field F] [Field K]

private theorem constant_root (i : F →+* K) (W : F[X]) (hw : W ≠ 0) (hs : W.Splits)
    {k : K} (hk : k ≠ 0) {P : K[X]} (hd : P ∣ C k * W.map i)
    {s : K} (h : P.eval s = 0) : s ∈ i.fieldRange ∧ (W.map i).eval s = 0 := by
  obtain ⟨Q, hQ⟩ := hd
  have he : (W.map i).eval s = 0 := by
    have ht := congrArg (eval s) hQ
    rw [eval_mul, eval_mul, h, zero_mul, eval_C] at ht
    exact (mul_eq_zero.mp ht).resolve_left hk
  have hmem := (mem_roots (map_ne_zero hw : W.map i ≠ 0)).mpr he
  rw [hs.roots_map] at hmem
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hmem
  exact ⟨RingHom.mem_fieldRange.mpr ⟨a, ha⟩, he⟩

private theorem eval_ratio (i : F →+* K) (W : F[X]) (hw : W ≠ 0) (hs : W.Splits)
    {k : K} (hk : k ≠ 0) {P : K[X]} (hp : P ≠ 0) (hd : P ∣ C k * W.map i)
    {s t : K} (h₁ : s ∈ i.fieldRange) (h₂ : t ∈ i.fieldRange) :
    P.eval s / P.eval t ∈ i.fieldRange := by
  have split := ((Splits.C k).mul (hs.map i)).of_dvd
    (mul_ne_zero (C_ne_zero.mpr hk) (map_ne_zero hw)) hd
  rw [split.eval_eq_prod_roots s, split.eval_eq_prod_roots t,
      mul_div_mul_left _ _ (leadingCoeff_ne_zero.mpr hp)]
  have prod (x : K) (hx : x ∈ i.fieldRange) :
      (P.roots.map (fun a ↦ x - a)).prod ∈ i.fieldRange := by
    apply i.fieldRange.multiset_prod_mem
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    exact i.fieldRange.sub_mem hx (constant_root i W hw hs hk hd ((mem_roots hp).mp hb)).1
  exact i.fieldRange.div_mem (prod _ h₁) (prod _ h₂)

/-- Let H have degree m and at least one root in F. Let W split over F,
have degree 3m, and have no common root with H. Three factors of the form
A+uH cannot have product proportional to W when the indicated ratio of
differences of the three shifts lies outside the field of constants. -/
theorem no_polynomial_root (i : F →+* K) {m : ℕ} (hm : 0 < m)
    (H W : F[X]) (hH : H.natDegree = m) (hW : W.natDegree = 3*m)
    (hs : W.Splits) (t : F) (ht : H.eval t = 0)
    (hd : ∀ s : F, W.eval s = 0 → H.eval s ≠ 0)
    (u v w k : K) (hk : k ≠ 0) (hn : (u-w)/(v-w) ∉ i.fieldRange)
    (A : K[X]) :
    (A+C u*H.map i)*(A+C v*H.map i)*(A+C w*H.map i) ≠ C k*W.map i := by
  intro eq
  let B (x : K) := A + C x * H.map i
  change B u * B v * B w = C k * W.map i at eq
  have hw : W ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have prod : B u * B v * B w ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (C_ne_zero.mpr hk) (map_ne_zero hw)
  have h₁ : B u ≠ 0 := fun h ↦ prod (by rw [h, zero_mul, zero_mul])
  have h₂ : B v ≠ 0 := fun h ↦ prod (by rw [h, mul_zero, zero_mul])
  have h₃ : B w ≠ 0 := fun h ↦ prod (by rw [h, mul_zero])
  have deg := congrArg natDegree eq
  rw [natDegree_mul (mul_ne_zero h₁ h₂) h₃, natDegree_mul h₁ h₂,
    natDegree_C_mul hk, natDegree_map, hW] at deg
  have left (x : K) : (C x * H.map i).natDegree ≤ m := by
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_map, hH]
  have ha : A.natDegree ≤ m := by
    by_contra! ht'
    have large (x : K) : (B x).natDegree = A.natDegree :=
      natDegree_add_eq_left_of_natDegree_lt ((left x).trans_lt ht')
    rw [large u, large v, large w] at deg
    omega
  have small (x : K) : (B x).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le ha (left x))
  have pos : 0 < (B w).natDegree := by
    have := small u
    have := small v
    omega
  have du : B u ∣ C k * W.map i := ⟨B v * B w, by rw [← eq, mul_assoc]⟩
  have dv : B v ∣ C k * W.map i := ⟨B u * B w, by rw [← eq, mul_comm (B u), mul_assoc]⟩
  have dw : B w ∣ C k * W.map i := ⟨B u * B v, by rw [← eq, mul_comm (B w)]⟩
  have split := ((Splits.C k).mul (hs.map i)).of_dvd
    (mul_ne_zero (C_ne_zero.mpr hk) (map_ne_zero hw)) dw
  obtain ⟨s, hzero⟩ := split.exists_eval_eq_zero (natDegree_pos_iff_degree_pos.mp pos).ne'
  obtain ⟨hsc, hsw⟩ := constant_root i W hw hs hk dw hzero
  have sn : (H.map i).eval s ≠ 0 := by
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hsc
    rw [eval_map_apply] at hsw ⊢
    exact (map_ne_zero_iff i i.injective).mpr (hd x ((map_eq_zero_iff i i.injective).mp hsw))
  have htc : i t ∈ i.fieldRange := RingHom.mem_fieldRange.mpr ⟨t, rfl⟩
  have bt (a : K) : (B a).eval (i t) = A.eval (i t) := by
    simp [B, eval_map_apply, ht]
  have tn : A.eval (i t) ≠ 0 := by
    intro ht'
    have h := (constant_root i W hw hs hk du ((bt u).trans ht')).2
    rw [eval_map_apply] at h
    exact hd t ((map_eq_zero_iff i i.injective).mp h) ht
  have bu := eval_ratio i W hw hs hk h₁ du hsc htc
  have bv := eval_ratio i W hw hs hk h₂ dv hsc htc
  rw [bt] at bu bv
  have bs (a : K) : (B a).eval s = (a-w) * (H.map i).eval s := by
    have h : A.eval s = -(w * (H.map i).eval s) := by
      simp only [B, eval_add, eval_mul, eval_C] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    rw [show B a = A+C a*H.map i from rfl, eval_add, eval_mul, eval_C, h,
      sub_mul, sub_eq_add_neg, add_comm]
  have ratio := i.fieldRange.div_mem bu bv
  rw [div_div_div_cancel_right₀ tn, bs, bs, mul_div_mul_right _ _ sn] at ratio
  exact hn ratio

#print axioms no_polynomial_root
end ProximityGap.ShiftedCosetCubic
