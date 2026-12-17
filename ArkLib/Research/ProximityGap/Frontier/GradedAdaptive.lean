/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedMatrix
import ArkLib.Research.ProximityGap.Frontier.GradedWeighted
import ArkLib.Research.ProximityGap.Frontier.GradedCovariance

/-! # Production Adaptive comparison, from marks to actual local ranks

The four quadratic bands share a single interpolation support.
For the same choice of site orders, this supplies a common hit
cutoff and bounds the sum of ranks of the actual local matrices.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative MvPolynomial PolynomialDifferential
namespace ProximityGap.GradedCurvature

open MinimumNormHits TriangularContact

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem adaptive {K J : Type} [Field K] [Fintype J]
    {F : Finset (Finset ι)} (hn : Fintype.card ι = 1073741824) (hne : F.Nonempty)
    (hsize : ∀ H ∈ F, H.card = 723145000)
    {h T V t U E : ℝ} (hb : Band h T V t) (hU : U ≤ h) (hv : 0 < V) (hv' : V ≤ 1/1000)
    (w v : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 23 ∧ 0 ≤ v i ∧ w i ≤ 5*h/8+5*v i/4)
    (h₁ : ∑ i, w i ≤ 3*1073741824*U/8 + 3*E/2 + 5*(∑ i, v i)/4)
    (h₂ : ∑ i, w i ≤ 3*1073741824*U/8 + 4*E/3 + 1073741824/12 + 5*(∑ i, v i)/4)
    (hh : ∀ H ∈ F, 175298407 + 265691536*U + E + (∑ i, v i) - T ≤ ∑ i ∈ H, w i)
    (B : Finset Tuple) (hB : ∀ b : Tuple, b.wt ≤ 69216 → b.r ≤ 9216 → b ∈ B)
    (x y : ι → K) (es : J → JetVariable 4 →₀ ℕ)
    (he : ∀ j, Fits (caps 69216 129408 9216 453024) (extract (es j))) :
    ∃ m : ι → ℕ,
      (∀ H ∈ F, 95999*723145000 + 76698*(1073741824*V) ≤ (↑(∑ i ∈ H, m i) : ℝ)) ∧
      (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (y i)
          (monomial (es j) (1:K)) k).rank : ℝ)) ≤
        1073741824 * rank B (rows 69216 129408 9216 453024) 96000 +
          B.card * 1073741824 * (9*(76698^2*V)/14 + 3*(1/2)*(76698/30) + 15*(1/8)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hbound (q : Finset ι → ℝ) (hq : ∀ H ∈ F, 0 ≤ q H) (hq' : ∑ H ∈ F, q H = 1) :
      Fintype.card ι * (V+mean^2) ≤ ∑ i, (∑ H ∈ F, q H * hit ℝ H i)^2 := by
    have hp : (∑ H ∈ F, q H • hit ℝ H) ∈ marginals ℝ F := by
      apply (convex_convexHull ℝ _).sum_mem hq hq'
      intro H hH
      exact subset_convexHull ℝ _ ⟨H,hH,rfl⟩
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
      (population hn hsize hb hU w v hw h₁ h₂ hh hp).le
  obtain ⟨m,hcut,hprice⟩ := integer_orders B (rows 69216 129408 9216 453024)
    hne hsize (m := 96000) (l := 76698) (s := mean) (by norm_num [mean,hn])
    (by norm_num [mean]) (by norm_num) (by norm_num [mean]) hv hv' hbound
    (1/2) (1/8) le_rfl (by norm_num) (by intro u _; nlinarith only [sq_nonneg (u-1/2)])
  refine ⟨m,?_,?_⟩
  · intro H hH
    have hcut' := hcut H hH
    norm_num only [hn,Nat.cast_ofNat,show (96000:ℝ)-1=95999 by norm_num] at hcut'
    linarith only [hcut']
  · rw [hn, Nat.cast_ofNat] at hprice
    exact (sum_le_sum (s := univ) fun i _ => matrix_rank (by decide : 3*129408 ≤ 453024)
      B hB (m i) (x i) (y i) es he).trans hprice

#print axioms adaptive
end ProximityGap.GradedCurvature
