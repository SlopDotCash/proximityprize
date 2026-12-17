/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CoordinateChartAndHeightSum
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineDiscriminantDiscount

/-! # A received-line discriminant saving in actual tangent heights

This adapts `CoordinateChartAndHeightSum.total_denominator_height_le`.
Its two logarithmic derivations and specialization argument are unchanged.
The squarefree discriminant factor loses every forced vertical copy after
the first, reducing the coordinate degree in the second resultant.
-/
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ArkLib.ProximityGap.NormalizedSectionSpecialization
open ArkLib.ProximityGap.HeightOneNormalization
open ArkLib.ProximityGap.RepeatedSectionSpecialization
open ArkLib.ProximityGap.Frontier.DiscriminantFactorSplit
open ArkLib.ProximityGap.Frontier.PlaneBranchRegularity
open ArkLib.ProximityGap.Frontier.LogarithmicSectionHeights
open ArkLib.ProximityGap.Frontier.SecondPrimeCoordinateWeight
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.CoordinateChartAndHeightSum
namespace ArkLib.ProximityGap.Frontier.ReceivedLineHeightDiscount
variable {K : Type} [Field K]
open private coeff_swap_coeff swap_map_evalRingHom swap_coeff_natDegree_le
  eval_map_C from ArkLib.Research.ProximityGap.Frontier.CoordinateChartAndHeightSum

/-- A fully algebraic height bound for actual retained polynomial sections.
The supplied vertical divisibilities will be discharged by Newton orders. -/
theorem total_denominator_height_le_of_vertical_orders [Infinite K]
    (F : K[X][X][X]) {d W m : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (T : Finset K) (e : K → ℕ)
    (he : ∀ x ∈ T, (Polynomial.X - C (C x)) ^ (e x) ∣ Bivariate.swap F.discr)
    (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let L := FractionRing K[X]
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    ∑ z ∈ S, ((tangentPair (L := L) F z (q z)).2).natDegree
        ≤ 2 * (A - ∑ x ∈ T, (e x - 1)) * G + 2 * W * m := by
  classical
  let L := FractionRing K[X]
  set b := F.natDegree
  set A₀ := (2 * b - 2) * W - b * (b - 1) * d
  set A := A₀ - ∑ x ∈ T, (e x - 1)
  set G := (2 * b - 2) * m - b * (b - 1)
  have hchar_b : ∀ r : ℕ, 0 < r → r ≤ b → (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_right _ _))
  have hchar_A : ∀ r : ℕ, 0 < r → r ≤ A → (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr ((hle.trans (Nat.sub_le _ _)).trans (le_max_left _ _))
  have hdiscr_ne : F.discr ≠ 0 := discr_ne_zero F hFirr hb (hchar_b b (by omega) le_rfl)
  have hdiscr_Z : F.discr.natDegree ≤ G := discr_natDegree_le F hb hTot
  have hdiscr_X : Bivariate.degreeX F.discr ≤ A₀ := discr_degreeX_le F hb hWt
  obtain ⟨V, U, H, hV0, hU0, hH0, hsq_all, hdvd_all, hsplit, hVZ_le, hUX_le,
      hHprim, _, hHz_all⟩ := factor_split F.discr hdiscr_ne
  -- Keep only one vertical copy in the squarefree factor; all other
  -- forced copies are removed from the coordinate-degree budget.
  have hCUHsq : Squarefree (C U * H) := by
    rw [mul_assoc] at hsq_all
    exact hsq_all.of_mul_right
  have hCUHdvd : C U * H ∣ F.discr := by
    apply dvd_trans (dvd_mul_left (C U * H) (V.map C))
    simpa [mul_assoc] using hdvd_all
  have hswapSq : Squarefree (Bivariate.swap (C U * H)) := by
    intro q hq
    have hd : Bivariate.swap.symm q * Bivariate.swap.symm q ∣ C U * H := by
      simpa [map_mul, Bivariate.swap_swap_apply] using map_dvd Bivariate.swap.symm.toRingHom hq
    have hu := hCUHsq _ hd
    simpa using hu.map Bivariate.swap.toRingHom
  have hDswap : Bivariate.swap F.discr ≠ 0 := by
    intro h
    exact hdiscr_ne (Bivariate.swap.injective (h.trans (map_zero _).symm))
  have hmaps : Bivariate.swap (C U * H) ∣ Bivariate.swap F.discr :=
    map_dvd Bivariate.swap.toRingHom hCUHdvd
  have hsep : ∀ (x y : T), x ≠ y → IsUnit ((C (x : K) : K[X]) - C (y : K)) := by
    intro x y hxy
    have hn : (x : K) ≠ (y : K) := fun h => hxy (Subtype.ext h)
    have hu : IsUnit ((x : K) - (y : K)) := (sub_ne_zero.mpr hn).isUnit
    simpa only [map_sub] using hu.map (C : K →+* K[X])
  have horders : ∀ x : T, (Polynomial.X - C (C (x : K))) ^ (e x) ∣ Bivariate.swap F.discr :=
    fun x => he x x.property
  have hdiscount : (Bivariate.swap (C U * H)).natDegree +
      ∑ x : T, (e x - 1) ≤ (Bivariate.swap F.discr).natDegree := by
    generalize hDD : Bivariate.swap F.discr = DD at hDswap hmaps horders ⊢
    exact ReceivedLineDiscriminantDiscount.squarefree_divisor_degree
      (A := K[X]) (ι := T) (D := DD) (Q := Bivariate.swap (C U * H))
      hDswap hswapSq hmaps (fun x : T => C (x : K)) hsep (fun x : T => e x) horders
  have hdQ : (Bivariate.swap (C U * H)).natDegree = U.natDegree + Bivariate.degreeX H := by
    rw [map_mul, Bivariate.swap_C,
      natDegree_mul ((Polynomial.map_ne_zero_iff C_injective).mpr hU0)
        ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hH0),
      Polynomial.natDegree_map_eq_of_injective C_injective]
    exact congrArg (U.natDegree + ·) (Bivariate.natDegreeY_swap H)
  rw [hdQ, show (Bivariate.swap F.discr).natDegree = Bivariate.degreeX F.discr from
    Bivariate.natDegreeY_swap F.discr,
    T.sum_coe_sort (fun x : K => e x - 1)] at hdiscount
  have hUX_new : U.natDegree + Bivariate.degreeX H ≤ A := by
    dsimp only [A]
    omega
  have hHsq : Squarefree H := hsq_all.of_mul_right
  have hVdvd : V.map C ∣ F.discr := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd_all)
  have hHdvd : H ∣ F.discr := (dvd_mul_left _ _).trans hdvd_all
  have : Fact (Irreducible (F.map (genericCoeffs (R := K[X]) (L := L)))) :=
    ⟨irreducible_map_genericCoeffs F hFirr (by omega)⟩
  obtain ⟨D₁, hδ₁, hD₁⟩ := exists_regular_logDerivZ (L := L) F hFirr hb hchar_b hU0 hsplit
  obtain ⟨D₂, hδ₂, hD₂⟩ := exists_regular_logDerivJac (L := L) F hFirr hb hchar_b hsplit
  have hFlead : ∀ z ∈ S, F.leadingCoeff.eval (C z) ≠ 0 := fun z hz h0 =>
    hFgood z hz (by rw [eval_mul, h0, zero_mul])
  have hFdiscr_z : ∀ z ∈ S, F.discr.eval (C z) ≠ 0 := fun z hz h0 =>
    hFgood z hz (by rw [eval_mul, h0, mul_zero])
  have hFder : ∀ z ∈ S, (F.derivative.map (evalRingHom (C z))).eval (q z) ≠ 0 :=
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F hb z (q z) (hF0 z hz) (hFgood z hz)
  obtain ⟨a, a', ha_ne, ha'_ne, ha_S, ha'_S, hrel_aa'⟩ :=
    exists_coprime_anchors F hFirr hb S hFlead
  have hroot_ne : ∀ c : K, F.eval (C (C c)) ≠ 0 →
      AdjoinRoot.root (F.map (genericCoeffs (R := K[X]) (L := L))) ≠
        planeBase (L := L) F (C (C c)) := by
    intro c hc heq
    have hY0 : F.eval₂ (planeBase (L := L) F)
        (AdjoinRoot.root (F.map (genericCoeffs (R := K[X]) (L := L)))) = 0 := by
      change F.eval₂ ((AdjoinRoot.of _).comp _) _ = 0
      rw [← eval₂_map]
      exact AdjoinRoot.eval₂_root _
    rw [heq, eval₂_at_apply] at hY0
    have hinj : Function.Injective (planeBase (L := L) F) := by
      change Function.Injective ((algebraMap (FractionRing L[X]) (Curve (L := L) F)).comp
        (genericCoeffs (R := K[X]) (L := L)))
      refine (algebraMap (FractionRing L[X]) (Curve (L := L) F)).injective.comp ?_
      change Function.Injective ((algebraMap L[X] (FractionRing L[X])).comp
        (Polynomial.mapRingHom (algebraMap K[X] L)))
      exact (IsFractionRing.injective L[X] (FractionRing L[X])).comp
        (Polynomial.map_injective _ (IsFractionRing.injective K[X] L))
    exact hc (hinj (hY0.trans (map_zero _).symm))
  let Aa : K[X][X] := F.eval (C (C a))
  let Aa' : K[X][X] := F.eval (C (C a'))
  let P : K[X][X] := Bivariate.swap Aa
  let Q : K[X][X] := Bivariate.swap Aa'
  have hPne : P ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr ha_ne
  have hQne : Q ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr ha'_ne
  have hPQ_rel : IsRelPrime P Q := by
    intro r hr1 hr2
    have h1 : Bivariate.swap.symm r ∣ Aa := by
      simpa [P, Bivariate.swap_swap_apply] using map_dvd Bivariate.swap.symm.toRingHom hr1
    have h2 : Bivariate.swap.symm r ∣ Aa' := by
      simpa [Q, Bivariate.swap_swap_apply] using map_dvd Bivariate.swap.symm.toRingHom hr2
    have hu : IsUnit (Bivariate.swap.symm r) := hrel_aa' h1 h2
    simpa using hu.map Bivariate.swap.toRingHom
  have hPQ_res : resultant P Q P.natDegree Q.natDegree ≠ 0 :=
    resultant_ne_zero_of_isRelPrime hPne hQne hPQ_rel
  -- Degree bounds for `Aa` and `Aa'` (hence `P` and `Q`)
  have hEval_bounds : ∀ c : K,
      Bivariate.degreeX (F.eval (C (C c))) ≤ W ∧ (F.eval (C (C c))).natDegree ≤ m := by
    intro c
    have hcoeff_X : ∀ i k, ((F.eval (C (C c))).coeff i).coeff k ≠ 0 → k ≤ W ∧ i ≤ m := by
      intro i k hne
      rw [eval_eq_sum_range, finsetSum_coeff, finsetSum_coeff] at hne
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [← C_pow, ← C_pow, coeff_mul_C, coeff_mul_C] at hj
      have h0 : ((F.coeff j).coeff i).coeff k ≠ 0 := left_ne_zero_of_mul hj
      have h1 := hWt j i k h0
      have h2 := hTot j i k h0
      omega
    refine ⟨?_, ?_⟩
    · by_cases hz : F.eval (C (C c)) = 0
      · simp [hz, Bivariate.degreeX]
      · obtain ⟨i, hi, heq, _⟩ := Bivariate.exists_max_index_degreeX _ hz
        rw [← heq]
        exact (hcoeff_X i _ (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi))).1
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      by_contra hne
      exact absurd (hcoeff_X i _ (leadingCoeff_ne_zero.mpr hne)).2 (by omega)
  have hP_deg : P.natDegree ≤ W := by
    rw [show P.natDegree = Bivariate.degreeX Aa from Bivariate.natDegreeY_swap Aa]
    exact (hEval_bounds a).1
  have hQ_deg : Q.natDegree ≤ W := by
    rw [show Q.natDegree = Bivariate.degreeX Aa' from Bivariate.natDegreeY_swap Aa']
    exact (hEval_bounds a').1
  have hP_coeff : ∀ j, (P.coeff j).natDegree ≤ m :=
    fun j => (swap_coeff_natDegree_le Aa j).trans (hEval_bounds a).2
  have hQ_coeff : ∀ j, (Q.coeff j).natDegree ≤ m :=
    fun j => (swap_coeff_natDegree_le Aa' j).trans (hEval_bounds a').2
  -- Cancel `V(z) ≠ 0` on every `z ∈ S`
  have hVz : ∀ z ∈ S, V.eval z ≠ 0 := by
    intro z hz hvz
    obtain ⟨qV, hqV⟩ := hVdvd
    have h0 := congrArg (fun p : K[X][X] => p.eval (C z)) hqV
    rw [eval_mul, eval_map_C, hvz, C_0, zero_mul] at h0
    exact hFdiscr_z z hz h0
  have hHz_ne : ∀ z ∈ S, H.eval (C z) ≠ 0 := by
    intro z hz hhz
    obtain ⟨qH, hqH⟩ := hHdvd
    have h0 := congrArg (fun p : K[X][X] => p.eval (C z)) hqH
    rw [eval_mul, hhz, zero_mul] at h0
    exact hFdiscr_z z hz h0
  let den : K → K[X] := fun z => (tangentPair (L := L) F z (q z)).2
  have hdvd_H : ∀ z ∈ S, ∀ c : K, F.eval (C (C c)) ≠ 0 →
      den z ∣ (F.eval (C (C c))).eval (C z) * H.eval (C z) := by
    intro z hz c hc
    have h1 := tangentPair_den_dvd_of_logDerivZ (L := L) F (V.map C * H) D₁ hD₁ hδ₁ z (q z)
      (hFlead z hz) (hF0 z hz) (hFder z hz) (C (C c)) (hroot_ne c hc)
    rw [eval_mul, eval_map_C] at h1
    have hu : IsUnit (C (V.eval z) : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hVz z hz))
    have h2 : den z ∣ C (V.eval z) * ((F.eval (C (C c))).eval (C z) * H.eval (C z)) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h1
    exact (hu.dvd_mul_left).mp h2
  have hdvd_J : ∀ z ∈ S, ∀ c : K, F.eval (C (C c)) ≠ 0 →
      den z ∣ (F.eval (C (C c))).eval (C z) * (U * (partialX K H).eval (C z)) := by
    intro z hz c hc
    have h1 := tangentPair_den_dvd_of_logDerivJac (L := L) F U (V.map C * H) D₂ hD₂ hδ₂ z (q z)
      (hFlead z hz) (hF0 z hz) (hFder z hz) (C (C c)) (hroot_ne c hc)
    have hpx : partialX K (V.map C * H) = V.map C * partialX K H := by
      rw [(partialX K).leibniz, partialX_map_C]
      simp [smul_eq_mul]
    rw [hpx, eval_mul, eval_map_C] at h1
    have hu : IsUnit (C (V.eval z) : K[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (hVz z hz))
    have h2 : den z ∣ C (V.eval z) * ((F.eval (C (C c))).eval
        (C z) * (U * (partialX K H).eval (C z))) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h1
    exact (hu.dvd_mul_left).mp h2
  -- Case split on `Bivariate.degreeX H = 0` vs `0 < Bivariate.degreeX H`
  by_cases hHdeg0 : Bivariate.degreeX H = 0
  · -- `H` is a nonzero constant in `K`, so `H.eval (C z)` is a unit in `K[X]`!
    have hH_const_unit : ∀ z ∈ S, IsUnit (H.eval (C z)) := by
      intro z hz
      have hdeg0 : (H.eval (C z)).natDegree = 0 := by
        rw [← swap_map_evalRingHom]
        refine Nat.eq_zero_of_le_zero (natDegree_map_le.trans ?_)
        rw [show (Bivariate.swap H).natDegree = Bivariate.degreeX H
            from Bivariate.natDegreeY_swap H,
          hHdeg0]
      rw [eq_C_of_natDegree_eq_zero hdeg0]
      exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 =>
        hHz_ne z hz (by rw [eq_C_of_natDegree_eq_zero hdeg0, h0, C_0]))
    have hdiv_PQ : ∀ z ∈ S, den z ∣ P.map (evalRingHom z) ∧ den z ∣ Q.map (evalRingHom z) := by
      intro z hz
      rw [swap_map_evalRingHom, swap_map_evalRingHom]
      exact ⟨((hH_const_unit z hz).dvd_mul_right).mp (hdvd_H z hz a ha_ne),
        ((hH_const_unit z hz).dvd_mul_right).mp (hdvd_H z hz a' ha'_ne)⟩
    have hP_S : ∀ z ∈ S, P.map (evalRingHom z) ≠ 0 := by
      intro z hz; rw [swap_map_evalRingHom]; exact ha_S z hz
    have hsum := total_common_factor_degree P Q hPQ_res S den hP_S hdiv_PQ
    have hres_deg := natDegree_resultant_le_of_coeff_natDegree_le P Q P.natDegree Q.natDegree m m
      hP_coeff hQ_coeff
    have hle : Q.natDegree * m + P.natDegree * m ≤ 2 * W * m := by
      have h1 := Nat.mul_le_mul_right m hP_deg
      have h2 := Nat.mul_le_mul_right m hQ_deg
      have h2Wm : 2 * W * m = W * m + W * m := by ring
      omega
    exact (hsum.trans (hres_deg.trans hle)).trans (Nat.le_add_left _ _)
  · -- Main case: `0 < Bivariate.degreeX H`, apply `two_resultant_height_budget`
    have hHpos : 0 < Bivariate.degreeX H := Nat.pos_of_ne_zero hHdeg0
    let Hsw : K[X][X] := Bivariate.swap H
    let Ksw : K[X][X] := Bivariate.swap (C U * partialX K H)
    have hHsw_deg : Hsw.natDegree = Bivariate.degreeX H := Bivariate.natDegreeY_swap H
    have hHsw_le : Hsw.natDegree ≤ A := hHsw_deg ▸ (Nat.le_add_left _ _).trans hUX_new
    have hKsw_eq : Ksw = U.map C * Hsw.derivative := by
      dsimp [Ksw, Hsw]
      rw [map_mul, Bivariate.swap_C, swap_partialX]
    have hHsw_sq : Squarefree Hsw := by
      intro x hx
      have h' : Bivariate.swap.symm x * Bivariate.swap.symm x ∣ H := by
        simpa [Hsw, map_mul, Bivariate.swap_swap_apply]
            using map_dvd Bivariate.swap.symm.toRingHom hx
      have hu := hHsq (Bivariate.swap.symm x) h'
      simpa using hu.map Bivariate.swap.toRingHom
    have hHsw_der_res :
        resultant Hsw Hsw.derivative Hsw.natDegree (Hsw.natDegree - 1) ≠ 0 :=
      ProximityGap.SquarefreeCoordinateResultant.squarefree_resultant_ne_zero Hsw hHsw_sq
        (hHsw_deg ▸ hHpos) (fun i hi hle => hchar_A i hi (hle.trans hHsw_le))
    -- `Hsw` and `Ksw = U.map C * Hsw.derivative` are coprime over `FractionRing K[Z]`
    have hHsw_U_rel : IsRelPrime Hsw (U.map C) := by
      intro r hr1 hr2
      have h1 : Bivariate.swap.symm r ∣ H := by
        simpa [Hsw, Bivariate.swap_swap_apply] using map_dvd Bivariate.swap.symm.toRingHom hr1
      have h2 : Bivariate.swap.symm r ∣ C U := by
        have hswapU : Bivariate.swap (C U) = U.map C := Bivariate.swap_C U
        simpa [← hswapU, Bivariate.swap_swap_apply] using map_dvd Bivariate.swap.symm.toRingHom hr2
      by_contra hru
      have hru' : ¬ IsUnit (Bivariate.swap.symm r) := fun hu =>
        hru (by simpa using hu.map Bivariate.swap.toRingHom)
      obtain ⟨p, hpirr, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hru'
        (ne_zero_of_dvd_ne_zero hH0 h1)
      have hpC : p ∣ C U := hpd.trans h2
      have hpH : p ∣ H := hpd.trans h1
      have hpdeg : p.natDegree = 0 := by
        have := natDegree_le_of_dvd hpC (C_ne_zero.mpr hU0)
        rw [natDegree_C] at this
        omega
      exact (hHprim p (UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr) hpH).1 hpdeg
    have hHsw_ne : Hsw ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).mpr hH0
    have hUmap_ne : U.map (C : K →+* K[X]) ≠ 0 := (Polynomial.map_ne_zero_iff C_injective).mpr hU0
    have hHsw_der_ne : Hsw.derivative ≠ 0 := by
      intro hz
      have hlead : Hsw.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hHsw_ne
      have hcoeff := congrArg (fun g : K[X][X] => g.coeff (Hsw.natDegree - 1)) hz
      rw [coeff_derivative, coeff_zero,
          show Hsw.natDegree - 1 + 1 = Hsw.natDegree by omega] at hcoeff
      have hcast : ((Hsw.natDegree - 1 : ℕ) + 1 : K[X]) = C (Hsw.natDegree : K) := by
        rw [← Nat.cast_add_one, show Hsw.natDegree - 1 + 1 = Hsw.natDegree by omega]; simp
      rw [hcast] at hcoeff
      exact mul_ne_zero hlead (C_ne_zero.mpr (hchar_A Hsw.natDegree (by omega) hHsw_le)) hcoeff
    have hKsw_res : resultant Hsw Ksw Hsw.natDegree Ksw.natDegree ≠ 0 := by
      let φ := algebraMap K[X] L
      have hinj : Function.Injective φ := IsFractionRing.injective K[X] L
      have hcop1 : IsCoprime (Hsw.map φ) ((U.map C).map φ) :=
        isCoprime_map_fractionRing_of_isRelPrime hHsw_ne hUmap_ne hHsw_U_rel
      have hcop2 : IsCoprime (Hsw.map φ) (Hsw.derivative.map φ) := by
        have hresL : resultant (Hsw.map φ) (Hsw.derivative.map φ)
            (Hsw.map φ).natDegree (Hsw.derivative.map φ).natDegree ≠ 0 := by
          have hder_deg : Hsw.derivative.natDegree = Hsw.natDegree - 1 := by
            apply le_antisymm (natDegree_derivative_le Hsw)
            apply le_natDegree_of_ne_zero
            rw [coeff_derivative, show Hsw.natDegree - 1 + 1 = Hsw.natDegree by omega]
            have hcast : ((Hsw.natDegree - 1 : ℕ) + 1 : K[X]) = C (Hsw.natDegree : K) := by
              rw [← Nat.cast_add_one, show Hsw.natDegree - 1 + 1 = Hsw.natDegree by omega]; simp
            rw [hcast]
            exact mul_ne_zero (leadingCoeff_ne_zero.mpr hHsw_ne)
              (C_ne_zero.mpr (hchar_A Hsw.natDegree (by omega) hHsw_le))
          rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj, hder_deg,
            resultant_map_map]
          exact (map_ne_zero_iff φ hinj).mpr hHsw_der_res
        by_contra hnot
        exact hresL (Polynomial.resultant_eq_zero_iff.mpr
          ⟨Or.inl ((Polynomial.map_ne_zero_iff hinj).mpr hHsw_ne), hnot⟩)
      have hcop : IsCoprime (Hsw.map φ) (Ksw.map φ) := by
        rw [hKsw_eq, Polynomial.map_mul]
        exact hcop1.mul_right hcop2
      have hr := Polynomial.resultant_ne_zero _ _ hcop
      rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
        resultant_map_map] at hr
      exact fun hz => hr (by rw [hz, map_zero])
    have hKsw_le : Ksw.natDegree ≤ A := by
      rw [hKsw_eq]
      refine natDegree_mul_le.trans ?_
      have h1 : (U.map (C : K →+* K[X])).natDegree = U.natDegree :=
        natDegree_map_eq_of_injective C_injective U
      have h2 : Hsw.derivative.natDegree ≤ Hsw.natDegree :=
        (natDegree_derivative_le Hsw).trans (Nat.sub_le _ _)
      rw [hHsw_deg] at h2
      rw [h1]
      have := hUX_new
      omega
    have hHsw_coeff : ∀ j, (Hsw.coeff j).natDegree ≤ G :=
      fun j => (swap_coeff_natDegree_le H j).trans
          ((Nat.le_add_left _ _).trans (hVZ_le.trans hdiscr_Z))
    have hKsw_coeff : ∀ j, (Ksw.coeff j).natDegree ≤ G := by
      intro j
      refine (swap_coeff_natDegree_le (C U * partialX K H) j).trans ?_
      have h1 : (C U * partialX K H).natDegree ≤ H.natDegree := by
        refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]
        rw [natDegree_le_iff_coeff_eq_zero]
        intro i hi
        rw [coeff_partialX, coeff_eq_zero_of_natDegree_lt hi, derivative_zero]
      exact h1.trans ((Nat.le_add_left _ _).trans (hVZ_le.trans hdiscr_Z))
    let a_gcd : K → K[X] := fun z => EuclideanDomain.gcd (Aa.eval (C z)) (Aa'.eval (C z))
    let b_gcd : K → K[X] := fun z => EuclideanDomain.gcd (H.eval
        (C z)) (U * (partialX K H).eval (C z))
    have hbudget := two_resultant_height_budget P Q Hsw Ksw S a_gcd b_gcd den W m A G
      hPQ_res hKsw_res
      (fun z hz => by rw [swap_map_evalRingHom]; exact ha_S z hz)
      (fun z hz => by rw [swap_map_evalRingHom]; exact hHz_ne z hz)
      (fun z hz => by
        rw [swap_map_evalRingHom, swap_map_evalRingHom]
        exact ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩)
      (fun z hz => by
        rw [swap_map_evalRingHom, swap_map_evalRingHom, eval_mul, eval_C]
        exact ⟨EuclideanDomain.gcd_dvd_left _ _, EuclideanDomain.gcd_dvd_right _ _⟩)
      (fun z hz => dvd_gcd_mul_gcd (hdvd_H z hz a ha_ne) (hdvd_H z hz a' ha'_ne)
        (hdvd_J z hz a ha_ne) (hdvd_J z hz a' ha'_ne))
      ⟨hP_deg, hQ_deg, hHsw_le, hKsw_le⟩
      (fun j => ⟨hP_coeff j, hQ_coeff j, hHsw_coeff j, hKsw_coeff j⟩)
    linarith [hbudget]

#print axioms total_denominator_height_le_of_vertical_orders

/-- Actual order along the received line at coordinate `x`, keeping `Z`
as a coefficient variable. Both polynomial axes are specified explicitly. -/
def receivedOrder (F : K[X][X][X]) (x u v : K) : ℕ :=
  ReceivedLineNewtonLoss.order (F.map Bivariate.swap.toRingHom)
    (C x) (C u + Polynomial.X * C v)

/-- The vertical multiplicities are supplied by the actual Newton order;
no height, vanishing-order, or discriminant-degree saving is assumed. -/
theorem total_denominator_height_le_of_received_lines [Infinite K]
    (F : K[X][X][X]) {d W m : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0)
    (T : Finset K) (u v : K → K) (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    let E := ∑ x ∈ T,
      (PrimeHDQuadraticDiscriminant.discOrdQuad F.natDegree (receivedOrder F x (u x) (v x)) - 1)
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      2 * (A - E) * G + 2 * W * m := by
  classical
  let P := F.map Bivariate.swap.toRingHom
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hFirr.ne_zero
  have hdeg : P.natDegree = F.natDegree := natDegree_map_eq_of_injective Bivariate.swap.injective F
  have hdiscr : P.discr = Bivariate.swap F.discr := by
    dsimp only [P]
    exact DiscriminantFactorSplit.discr_map_of_natDegree_eq
      (R := K[X][X]) (S := K[X][X]) Bivariate.swap.toRingHom F hdeg
  apply total_denominator_height_le_of_vertical_orders F hFirr hb hTot hWt hchar T
    (fun x => PrimeHDQuadraticDiscriminant.discOrdQuad F.natDegree (receivedOrder F x (u x) (v x)))
    _ S q hF0 hFgood
  intro x _
  have hh := PrimeHDQuadraticDiscriminant.X_sub_C_pow_dvd_discr_of_biMultGE
    (C x) (C (u x) + Polynomial.X * C (v x)) P (hdeg ▸ hb) (receivedOrder F x (u x) (v x))
    ((ReceivedLineNewtonLoss.order_ge_iff P hP _ _ _).mp le_rfl)
  rwa [hdeg, hdiscr] at hh

#print axioms total_denominator_height_le_of_received_lines

end ArkLib.ProximityGap.Frontier.ReceivedLineHeightDiscount
