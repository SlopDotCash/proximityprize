/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MinimumNormHits
import Mathlib.Tactic.NormNum

/-! # Quadratic covariance from two mark budgets

The production bands at 723145000 agreements admit a direct rational
square certificate. There is no optimization or variance division in
the proof. Its inputs are pointwise constraints on the marks, two
unweighted budgets and one inequality per hit set.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.GradedCurvature
open MinimumNormHits

noncomputable def mean : ℝ := 723145000 / 1073741824

private theorem square {p w v h t : ℝ}
    (hw : 0 ≤ w) (hu : w ≤ 23) (hv : 0 ≤ v) (hc : w ≤ 5*h/8+5*v/4) :
    2*t*(p-mean)*w + (2*mean - 2*t*(5*h/16))*p +
        (2*t*(5*h/16)*mean-mean^2-t^2*(5*h/16)^2) ≤
      p^2 + t^2*(115/4)*v := by
  have h₁ : w^2 ≤ 5*h/8*w+115/4*v := by
    linarith only [mul_le_mul_of_nonneg_right hc hw,mul_le_mul_of_nonneg_right hu hv]
  linarith only [sq_nonneg ((p-mean)-t*(w-5*h/16)),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem expectation {F : Finset (Finset ι)} {p : ι → ℝ}
    (hp : p ∈ marginals ℝ F) (w : ι → ℝ) {B : ℝ}
    (hh : ∀ J ∈ F, B ≤ ∑ i ∈ J, w i) :
    B ≤ ∑ i, p i * w i := by
  obtain ⟨q,hq,hs,he⟩ := distribution hp
  have hit_sum (J : Finset ι) : ∑ i, hit ℝ J i * w i = ∑ i ∈ J, w i := by
    simp [hit,ite_mul]
  calc
    B = ∑ J ∈ F, q J * B := by rw [← sum_mul,hs,one_mul]
    _ ≤ ∑ J ∈ F, q J * ∑ i ∈ J, w i :=
      sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (hh J hJ) (hq J hJ)
    _ = _ := by
      simp_rw [← hit_sum, mul_sum, he, sum_mul, mul_assoc]
      rw [sum_comm]

/-- A band certificate for the signed schedule. The price t is a
rational lower-bound witness for the projection onto the marks. -/
def Band (h T V t : ℝ) : Prop :=
  0 < t ∧ 0 ≤ 2*t*(1-5*mean/4)-t^2*(115/4) ∧
  1073741824*(V+t^2*(5*h/16)^2) <
    2*t*(175298407 + 265691536*h + 536870912 - T -
      mean*(3*1073741824*h/8+3*1073741824/4))

theorem bands :
    Band 11 17800000 (61/100000) (7147/1000000) ∧
    Band 12 14000000 (47/100000) (5610/1000000) ∧
    Band 13 11000000 (38/100000) (4665/1000000) ∧
    Band 14 8000000 (31/100000) (3917/1000000) := by
  norm_num [Band, mean]

theorem population {F : Finset (Finset ι)} (hn : Fintype.card ι = 1073741824)
    (hsize : ∀ J ∈ F, J.card = 723145000)
    {h T V t U E : ℝ} (hb : Band h T V t) (hU : U ≤ h)
    (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 23 ∧ 0 ≤ v i ∧ w i ≤ 5*h/8+5*v i/4)
    (h₁ : ∑ i, w i ≤ 3*1073741824*U/8 + 3*E/2 + 5*(∑ i, v i)/4)
    (h₂ : ∑ i, w i ≤ 3*1073741824*U/8 + 4*E/3 + 1073741824/12 + 5*(∑ i, v i)/4)
    (hh : ∀ J ∈ F, 175298407 + 265691536*U + E + (∑ i, v i) - T ≤ ∑ i ∈ J, w i)
    {p : ι → ℝ} (hp : p ∈ marginals ℝ F) :
    Fintype.card ι * (V+mean^2) < ∑ i, (p i)^2 := by
  obtain ⟨ht,hv,hbase⟩ := hb
  have hmark : 175298407 + 265691536*h + 536870912 - T -
      mean*(3*1073741824*h/8+3*1073741824/4) + (1-5*mean/4)*(∑ i, v i) ≤
      ∑ i, (p i-mean)*w i := by
    have he := expectation hp w hh
    simp only [sub_mul,sum_sub_distrib,← mul_sum,mean]
    linarith only [he,h₁,h₂,hU]
  have hsq := sum_le_sum (s := univ) fun i _ =>
    square (p := p i) (t := t) (hw i).1 (hw i).2.1 (hw i).2.2.1 (hw i).2.2.2
  have rearr (i : ι) : 2*t*(p i-mean)*w i = 2*t*((p i-mean)*w i) := mul_assoc _ _ _
  simp only [rearr,sum_add_distrib,← mul_sum,sum_const,
    nsmul_eq_mul, card_univ,hn,(mass hsize hp).2] at hsq
  have hsum : 0 ≤ ∑ i, v i := sum_nonneg fun i _ => (hw i).2.2.1
  have hmul := mul_le_mul_of_nonneg_left hmark (show 0 ≤ 2*t by positivity)
  have hprod := mul_nonneg hv hsum
  rw [hn]
  norm_num only [Nat.cast_ofNat,mean] at hsq hbase hmul hprod ⊢
  linarith only [hbase,hsq,hmul,hprod]

#print axioms bands
#print axioms population

end ProximityGap.GradedCurvature
