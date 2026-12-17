/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPolar
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSurfaceChart
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineFactorHeight

/-! # The common polar chart with received-line height savings

The construction follows `SecondPrimeAnchoredPolar`; the total denominator
height now uses actual received-line orders transported through that chart.
-/
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open scoped BigOperators
open ArkLib.ProximityGap.NormalizedSectionSpecialization
open ArkLib.ProximityGap.RepeatedSectionSpecialization
open ArkLib.ProximityGap.Frontier.DiscriminantFactorSplit
open ArkLib.ProximityGap.Frontier.PlaneBranchRegularity
open ArkLib.ProximityGap.Frontier.SecondPrimeMobiusSections
open ArkLib.ProximityGap.Frontier.SecondPrimeMobiusIrreducible
open ArkLib.ProximityGap.Frontier.SecondPrimeCoordinateWeight
open ArkLib.ProximityGap.Frontier.WeightedSylvesterDegree
open ArkLib.ProximityGap.Frontier.CoordinateChartAndHeightSum
open ArkLib.ProximityGap.Frontier.LogarithmicComponentCap
open ArkLib.ProximityGap.Frontier.GeometricIrreducibilitySmoothPoint
open ArkLib.ProximityGap.Frontier.PlaneCurveReflexivity
open ArkLib.ProximityGap.Frontier.PlanePolarCap
open ArkLib.ProximityGap.Frontier.VeroneseCheapRowPolarCap
open ArkLib.ProximityGap.Frontier.PolarNonlinearComponentCap

namespace ArkLib.ProximityGap.Frontier.ReceivedLinePolarChart
open ReceivedLineHeightDiscount ReceivedLineFactorHeight ReceivedLineSurfaceChart
open private eval_pderiv_zero_mv2EquivBiv eval_pderiv_one_mv2EquivBiv
  mapBiv_eval_comm mapBiv_deriv_comm mapBiv_coeffDeriv_comm polar_pointwise_loss_package
  from ArkLib.Research.ProximityGap.Frontier.SecondPrimeAnchoredPolar
variable {K : Type} [Field K]

lemma height_of_mass_indexed [Infinite K] {I : Type} [Fintype I]
    (dom : I ↪ K) (u v : I → K) (F : K[X][X][X]) {d W m : ℕ}
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree
          → (r : K) ≠ 0)
    (a R : ℕ) (ha : a < F.natDegree)
    (hR : R ≤ ∑ x, receivedOrder F (dom x) (u x) (v x))
    (S : Finset K) (q : K → K[X])
    (hF0 : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hFgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let A := (2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d
    let G := (2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1)
    let E := 2 * a * R - Fintype.card I * (a * (a + 1) + 1)
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      2 * (A - E) * G + 2 * W * m := by
  classical
  let T := Finset.univ.map dom
  let U := Function.extend dom u (fun _ => 0)
  let V := Function.extend dom v (fun _ => 0)
  have hc : T.card = Fintype.card I := by simp [T]
  have hs : (∑ x ∈ T, receivedOrder F x (U x) (V x)) =
      ∑ x, receivedOrder F (dom x) (u x) (v x) := by
    simp only [T, Finset.sum_map, U, V,
      dom.injective.extend_apply]
  have hh := height_of_mass F hFirr hb hTot hWt hchar T U V a R ha
    (hs.symm ▸ hR) S q hF0 hFgood
  simpa only [hc] using hh

set_option maxHeartbeats 800000 in
-- Translate the polar chart and compare its weighted degree and local orders.
theorem coordinate_chart_discount
    {I : Type} [Infinite K] [DecidableEq K] [Fintype I]
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (a Δ : ℕ) (ha : a < F.natDegree)
    (hcontact : (Fintype.card I - d) * F.natDegree + weight d F - Δ ≤
      ∑ x, receivedOrder F (dom x) (u₀ x) (u₁ x))
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x =>
        (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    let L := FractionRing K[X]
    let ι := algebraMap K[X] L
    let b := F.natDegree
    let A := (2 * b - 2) * W - b * (b - 1) * d
    let G := (2 * b - 2) * m - b * (b - 1)
    let E := 2 * a * ((Fintype.card I - d) * b + W - Δ) - Fintype.card I * (a * (a + 1) + 1)
    ∃ (r : K) (S_ret : Finset K) (dom' : I ↪ K) (u₀' u₁' : I → K)
      (F' : K[X][X][X]) (q' H R V : K → K[X]) (c loss : K → ℕ) (J' : K → Finset I),
      let f : L[X][X] := mapBiv ι F'
      let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
      (∀ x, dom x ≠ r) ∧ (∀ x, dom' x = (dom x - r)⁻¹) ∧
      (∀ x, u₀' x = ((dom x - r)⁻¹) ^ d * u₀ x) ∧ (∀ x, u₁' x = ((dom x - r)⁻¹) ^ d * u₁ x) ∧
      S_ret ⊆ S ∧
      (S \ S_ret).card ≤ G + 2 * b * m ∧
      Irreducible f ∧
      f.natDegree = b ∧
      b ≤ m₀ ∧ m₀ ≤ m ∧
      (∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m₀) ∧
      (∀ z ∈ S_ret, (f.map (evalRingHom (ι (C z)))).eval (ι (q' z)) = 0) ∧
      (∀ z ∈ S_ret, (f.derivative.map (evalRingHom (ι (C z)))).eval (ι (q' z)) ≠ 0) ∧
      (∀ z ∈ S_ret, H z ≠ 0) ∧
      (∀ z ∈ S_ret, (H z).natDegree ≤ c z ∧ (R z).natDegree ≤ d + c z ∧ (V z).natDegree ≤ d + c z) ∧
      (∀ z ∈ S_ret, ∀ x ∈ J' z,
        (R z).eval (dom' x) = u₀' x * (H z).eval (dom' x) ∧
        (V z).eval (dom' x) = u₁' x * (H z).eval (dom' x)) ∧
      (∀ z ∈ S_ret, t ≤ (J' z).card + loss z) ∧
      (∀ z ∈ S_ret,
        ι (H z) * MvPolynomial.eval ![ι (C z), ι (q' z)]
            (MvPolynomial.pderiv 0 (mv2EquivBiv.symm f)) +
        ι (V z) * MvPolynomial.eval ![ι (C z), ι (q' z)]
            (MvPolynomial.pderiv 1 (mv2EquivBiv.symm f)) = 0) ∧
      (∀ z ∈ S_ret, ι (R z) = ι (q' z) * ι (H z) - ι (C z) * ι (V z)) ∧
      (∑ z ∈ S_ret, c z ≤ 2 * (A - E) * G + 2 * W * m) ∧
      (∑ z ∈ S_ret, loss z ≤ (G + m) * Fintype.card I) := by
  classical
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  set b := F.natDegree
  set A := (2 * b - 2) * W - b * (b - 1) * d
  set G := (2 * b - 2) * m - b * (b - 1)
  have hchar_b : ∀ r : ℕ, 0 < r → r ≤ b → (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_right _ _))
  have hTotF : TotalDegreeLe F m := by
    intro j hj
    have hlc := leadingCoeff_ne_zero.mpr hj
    have hlc2 := leadingCoeff_ne_zero.mpr hlc
    have h := hTot j _ _ hlc2
    omega
  set W₀ := SecondPrimeCoordinateWeight.weight d F
  have hW₀_le : W₀ ≤ W := SecondPrimeCoordinateWeight.weight_le_of_coeff d F hWt
  have hbd_le : b * d ≤ W₀ := by
    have hlc : F.coeff b ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
    have hlc2 := leadingCoeff_ne_zero.mpr hlc
    have hlc3 := leadingCoeff_ne_zero.mpr hlc2
    have hw := SecondPrimeCoordinateWeight.coeff_weight_le d F hlc3
    omega
  have hd_le_W₀ : d ≤ W₀ := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ b * d := Nat.mul_le_mul_right d (by omega)
      _ ≤ W₀ := hbd_le
  have hdiscr_ne : F.discr ≠ 0 := discr_ne_zero F hFirr hb (hchar_b b (by omega) le_rfl)
  have hlead_ne : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hFirr.ne_zero
  let S₁ : Finset K := S.filter fun z => (F.leadingCoeff * F.discr).eval (C z) ≠ 0
  have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
  have hS₁_disc : (S \ S₁).card ≤ G + m := by
    have hEq : S \ S₁ = S.filter fun z => (F.leadingCoeff * F.discr).eval (C z) = 0 := by
      ext z
      simp only [S₁, Finset.mem_sdiff, Finset.mem_filter, not_and, not_not]
      tauto
    rw [hEq]
    have h1 := card_eval_C_eq_zero_le (F.leadingCoeff * F.discr) (mul_ne_zero hlead_ne hdiscr_ne) S
    have h2 : (F.leadingCoeff * F.discr).natDegree ≤ F.leadingCoeff.natDegree + F.discr.natDegree :=
      natDegree_mul_le
    have h3 : F.leadingCoeff.natDegree ≤ m := by
      have := hTotF F.natDegree hlead_ne
      rw [leadingCoeff]
      omega
    have h4 : F.discr.natDegree ≤ G := discr_natDegree_le F hb hTot
    omega
  have hF0_map : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0 := by
    intro z hz; simpa [eval_map] using hF0 z hz
  have hFder_S₁ : ∀ z ∈ S₁, (F.derivative.map (evalRingHom (C z))).eval (q z) ≠ 0 :=
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F hb z (q z) (hF0_map z (hS₁_sub hz))
      (Finset.mem_filter.mp hz).2
  obtain ⟨r, hr_dom, hr_der⟩ := SecondPrimeMobiusSections.common_center S₁
    (Finset.univ.image dom) (fun z => (F.derivative.map (evalRingHom (C z))).eval (q z)) hFder_S₁
  have hr_ne : ∀ x : I, dom x ≠ r := fun x hx =>
    hr_dom (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
  let F' : K[X][X][X] := surfaceChart r W₀ d F
  have hF'irr : Irreducible F' := irreducible_surfaceChart r d F hFirr (by omega)
  have hF'deg : F'.natDegree = b := surface_value_degree r W₀ d F
  have hF'Tot : TotalDegreeLe F' m := surface_triangle r W₀ d F m hTotF
  have hF'Wt_le : SecondPrimeCoordinateWeight.weight d F' ≤ W₀ := surface_weight_le r d F
  have hF'Tot_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m := by
    intro j i a hne
    have hi : (F'.coeff j).coeff i ≠ 0 := fun hz => hne (by simp [hz])
    have hj : F'.coeff j ≠ 0 := fun hz => hi (by simp [hz])
    have h1 := le_natDegree_of_ne_zero hi
    have h2 := hF'Tot j hj
    omega
  have hF'Wt_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W₀ := by
    intro j i a hne
    exact (SecondPrimeCoordinateWeight.coeff_weight_le d F' hne).trans hF'Wt_le
  have hF'Wt_W : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W :=
    fun j i a hne => (hF'Wt_c j i a hne).trans hW₀_le
  let f : L[X][X] := mapBiv ι F'
  let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
  have hf_irr : Irreducible f := irreducible_mapBiv_fractionRing F' hF'irr (by omega)
  have hf_deg : f.natDegree = b := by
    rw [show f.natDegree = F'.natDegree from
      natDegree_map_eq_of_injective (Polynomial.map_injective _ hι) F', hF'deg]
  have hm₀_ge : b ≤ m₀ := by
    have hlc : f.coeff b ≠ 0 := by
      rw [← hf_deg]; exact leadingCoeff_ne_zero.mpr hf_irr.ne_zero
    have hlc2 : (f.coeff b).coeff (f.coeff b).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hlc
    have hsupp : Finsupp.single (0 : Fin 2) (f.coeff b).natDegree + Finsupp.single 1 b ∈
        (mv2EquivBiv.symm f).support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_mv2EquivBiv, RingEquiv.apply_symm_apply]
      exact hlc2
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp
    have hsum : (Finsupp.single (0 : Fin 2) (f.coeff b).natDegree + Finsupp.single 1 b).sum
        (fun _ e => e) = (f.coeff b).natDegree + b := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rw [hsum] at hle
    exact (Nat.le_add_left b _).trans hle
  have hm₀_le : m₀ ≤ m := by
    rw [show m₀ = (mv2EquivBiv.symm f).totalDegree from rfl, ← totalDegreeLe_mv2EquivBiv_iff,
      RingEquiv.apply_symm_apply]
    intro j hj
    have hj' : F'.coeff j ≠ 0 := fun h0 => hj (by simp [f, mapBiv, h0])
    have hdeg_eq : (f.coeff j).natDegree = (F'.coeff j).natDegree := by
      rw [show f.coeff j = (F'.coeff j).map ι from coeff_map _ _]
      exact natDegree_map_eq_of_injective hι _
    rw [hdeg_eq]
    exact hF'Tot j hj'
  have hF_tot_m₀ : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m₀ := by
    intro j i a hne
    have h1 : (F.coeff j).coeff i ≠ 0 := fun hz => hne (by simp [hz])
    have h2 : (F'.coeff j).coeff i ≠ 0 := (scalar_value_support r W₀ d F j i).mpr h1
    have h3 : (f.coeff j).coeff i ≠ 0 := by
      rw [coeff_coeff_mapBiv]
      exact (map_ne_zero_iff ι hι).mpr h2
    have hsupp : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j
        ∈ (mv2EquivBiv.symm f).support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_mv2EquivBiv, RingEquiv.apply_symm_apply]
      exact h3
    have hle := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsupp
    have hsum : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j).sum (fun _ e => e) = i + j := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    rwa [hsum] at hle
  let dom' : I ↪ K :=
    ⟨fun x => (dom x - r)⁻¹, fun x y hxy => dom.injective (sub_left_inj.mp (inv_injective hxy))⟩
  let u₀' : I → K := fun x => ((dom x - r)⁻¹) ^ d * u₀ x
  let u₁' : I → K := fun x => ((dom x - r)⁻¹) ^ d * u₁ x
  let q' : K → K[X] := fun z => SecondPrimeMobiusSections.chart r d (q z)
  have hF'discr_ne : F'.discr ≠ 0 :=
    discr_ne_zero F' hF'irr (by omega) (hF'deg ▸ hchar_b b (by omega) le_rfl)
  let S_ret : Finset K := S₁.filter fun z => (F'.discr).eval (C z) ≠ 0
  have hS_ret_S₁ : S_ret ⊆ S₁ := Finset.filter_subset _ _
  have hS_ret_S : S_ret ⊆ S := hS_ret_S₁.trans hS₁_sub
  have hS_disc : (S \ S_ret).card ≤ G + 2 * b * m := by
    have hsub : S \ S_ret ⊆ (S \ S₁) ∪ (S₁.filter fun z => (F'.discr).eval (C z) = 0) := by
      intro z hz
      obtain ⟨hzS, hzNot⟩ := Finset.mem_sdiff.mp hz
      by_cases hz1 : z ∈ S₁
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz1, ?_⟩)
        by_contra hne
        exact hzNot (Finset.mem_filter.mpr ⟨hz1, hne⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzS, hz1⟩)
    have h2 : (S₁.filter fun z => (F'.discr).eval (C z) = 0).card ≤ G := by
      have h := card_eval_C_eq_zero_le F'.discr hF'discr_ne S₁
      have hd := discr_natDegree_le F' (by omega) hF'Tot_c
      rw [hF'deg] at hd
      exact h.trans hd
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hG_le : G ≤ (2 * b - 2) * m := Nat.sub_le _ _
    have hmul : (2 * b - 2) * m + m ≤ 2 * b * m := by
      have hle : 2 * b - 2 + 1 ≤ 2 * b := by omega
      calc (2 * b - 2) * m + m = (2 * b - 2 + 1) * m := by ring
        _ ≤ 2 * b * m := Nat.mul_le_mul_right m hle
    omega
  have hq'_deg : ∀ z ∈ S_ret, (q' z).natDegree ≤ d :=
    fun z hz => chart_degree_le r d (q z) (hq z (hS_ret_S hz))
  have hF'0 : ∀ z ∈ S_ret, (F'.map (evalRingHom (C z))).eval (q' z) = 0 := by
    intro z hz
    rw [surface_fiber, plane_graph r W₀ d _ (q z) (hq z (hS_ret_S hz)) (section_weight d F z),
      hF0_map z (hS_ret_S hz), map_zero]
  have hF'lead : ∀ z ∈ S_ret, F'.leadingCoeff.eval (C z) ≠ 0 := by
    intro z hz
    have hfl : F.leadingCoeff.eval (C z) ≠ 0 := fun h0 =>
      (Finset.mem_filter.mp (hS_ret_S₁ hz)).2 (by rw [eval_mul, h0, zero_mul])
    have hcoeff : F'.leadingCoeff.eval (C z) = ((F'.map (evalRingHom (C z))).coeff b) := by
      rw [coeff_map, leadingCoeff, hF'deg]; rfl
    rw [hcoeff, surface_fiber, plane_coeff, coeff_map]
    change ((F.leadingCoeff.eval (C z)).taylor r).reflect (W₀ - b * d) ≠ 0
    exact fun h => hfl ((taylorEquiv r).injective (by simpa using reflect_eq_zero_iff.mp h))
  have hF'good : ∀ z ∈ S_ret, (F'.leadingCoeff * F'.discr).eval (C z) ≠ 0 := fun z hz => by
    rw [eval_mul]; exact mul_ne_zero (hF'lead z hz) (Finset.mem_filter.mp hz).2
  have hF'der_deg : ∀ z ∈ S_ret,
      ((F'.derivative.map (evalRingHom (C z))).eval (q' z)).natDegree = W₀ - d := by
    intro z hz
    rw [← derivative_map, surface_fiber]
    exact derivative_graph_degree r W₀ d (F.map (evalRingHom (C z))) (q z)
      (hq z (hS_ret_S hz)) (section_weight d F z) (by
        simpa [derivative_map] using hr_der z (hS_ret_S₁ hz))
  have hF'der_ne : ∀ z ∈ S_ret, (F'.derivative.map (evalRingHom (C z))).eval (q' z) ≠ 0 :=
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F'
        (by omega) z (q' z) (hF'0 z hz) (hF'good z hz)
  let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
  let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
  let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
  let c_tan : K → ℕ := fun z => (H_tan z).natDegree
  have hH_ne : ∀ z ∈ S_ret, H_tan z ≠ 0 := fun z _ =>
    nonZeroDivisors.ne_zero (IsFractionRing.den K[X] _).property
  have hrel_tan : ∀ z ∈ S_ret,
      (F'.derivative.map (evalRingHom (C z))).eval (q' z) * V_tan z =
        -(((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom
            (C z))).eval (q' z)) *
          H_tan z := by
    intro z hz
    let t_z := (F'.derivative.map (evalRingHom (C z))).eval (q' z)
    let w_z := ((coefficientDerivative
        (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
    let v := -ι w_z / ι t_z
    apply hι
    change ι (t_z * IsFractionRing.num K[X] v) = ι (-w_z * (IsFractionRing.den K[X] v : K[X]))
    have h := (IsFractionRing.num_mul_den_eq_num_iff_eq (A := K[X]) (x := v) (y := v)).mpr rfl
    have htL : ι t_z ≠ 0 := (map_ne_zero_iff ι hι).mpr (hF'der_ne z hz)
    rw [map_mul, map_mul, map_neg, ← h]
    dsimp only [v]
    rw [← mul_assoc, mul_div_cancel₀ _ htL]
  have hV_deg : ∀ z ∈ S_ret, (V_tan z).natDegree ≤ d + c_tan z := by
    intro z hz
    by_cases h0 : V_tan z = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · let t_z := (F'.derivative.map (evalRingHom (C z))).eval (q' z)
      let w_z := ((coefficientDerivative
          (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
      have hrel : t_z * V_tan z = -w_z * H_tan z := hrel_tan z hz
      have hw_deg : w_z.natDegree ≤ W₀ := by
        dsimp [w_z]
        rw [eval_eq_sum, sum_def]
        apply natDegree_sum_le_of_forall_le
        intro j hj
        rw [mem_support_iff, coeff_map] at hj
        rw [coeff_map]
        have hcj : (F'.coeff j).derivative ≠ 0 := fun h0 => hj (by
          change ((F'.coeff j).derivative).eval (C z) = 0
          rw [h0, eval_zero])
        have hj' : F'.coeff j ≠ 0 := fun h0 => hcj (by simp [h0])
        have hdeg_coeff : ((F'.coeff j).derivative.eval (C z)).natDegree + j * d ≤ W₀ := by
          have h1 : ((F'.coeff j).derivative.eval (C z)).natDegree ≤
              Bivariate.degreeX (F'.coeff j).derivative := by
            have hsw : (Bivariate.swap (F'.coeff j).derivative).map (evalRingHom z) =
                (F'.coeff j).derivative.eval (C z) := by
              simpa only [Bivariate.evalY, Bivariate.evalX_eq_map] using
                (Bivariate.evalY_eq_evalX_swap z (F'.coeff j).derivative).symm
            rw [← hsw, ← Bivariate.natDegreeY_swap]
            exact natDegree_map_le
          have h2 : Bivariate.degreeX (F'.coeff j).derivative ≤ Bivariate.degreeX (F'.coeff j) := by
            obtain ⟨i, hi, heq, _⟩ := Bivariate.exists_max_index_degreeX _ hcj
            rw [← heq]
            have h3 : ((F'.coeff j).derivative.coeff i).natDegree ≤
                ((F'.coeff j).coeff (i + 1)).natDegree := by
              rw [coeff_derivative, show (↑i + 1 : K[X]) = C ((i : K) + 1) from by simp, mul_comm]
              exact natDegree_C_mul_le _ _
            exact h3.trans (Bivariate.coeff_natDegree_le_degreeX (F'.coeff j) (i + 1))
          obtain ⟨i₀, hi₀, heq₀, _⟩ := Bivariate.exists_max_index_degreeX (F'.coeff j) hj'
          have h3 := hF'Wt_c j i₀ _ (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi₀))
          rw [heq₀] at h3
          omega
        have hqpow := (natDegree_pow_le (p := q' z) (n := j)).trans
          (Nat.mul_le_mul_left j (hq'_deg z hz))
        change ((F'.coeff j).derivative.eval (C z) * q' z ^ j).natDegree ≤ W₀
        exact natDegree_mul_le.trans (by omega)
      have hw_ne : w_z ≠ 0 := by
        intro hw0
        rw [hw0, neg_zero, zero_mul] at hrel
        exact mul_ne_zero (hF'der_ne z hz) h0 hrel
      have hdeg_eq := congrArg Polynomial.natDegree hrel
      rw [natDegree_mul (hF'der_ne z hz) h0,
        natDegree_mul (neg_ne_zero.mpr hw_ne) (hH_ne z hz), natDegree_neg,
        hF'der_deg z hz] at hdeg_eq
      dsimp only [c_tan]
      omega
  have hR_deg : ∀ z ∈ S_ret, (R_tan z).natDegree ≤ d + c_tan z := by
    intro z hz
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (hq'_deg z hz) le_rfl)
    · exact (natDegree_C_mul_le _ _).trans (hV_deg z hz)
  have hheight : ∑ z ∈ S_ret, c_tan z ≤
      2 * (A - (2 * a * ((Fintype.card I - d) * b + W - Δ) -
        Fintype.card I * (a * (a + 1) + 1))) * G + 2 * W * m := by
    have hcontact' : (Fintype.card I - d) * b + W₀ - Δ ≤
        ∑ x, receivedOrder F' (dom' x) (u₀' x) (u₁' x) := by
      apply hcontact.trans
      apply Finset.sum_le_sum
      intro x _
      exact receivedOrder_surfaceChart F hFirr.ne_zero r (dom x) (u₀ x) (u₁ x)
        (hr_ne x) W₀ d (fun j i k hn => coeff_weight_le d F hn)
    have hc' : ∀ k : ℕ, 0 < k →
        k ≤ max ((2 * F'.natDegree - 2) * W₀ - F'.natDegree * (F'.natDegree - 1) * d)
          F'.natDegree → (k : K) ≠ 0 := by
      intro k hk hle
      apply hchar k hk
      rw [hF'deg] at hle
      exact hle.trans (max_le_max
        (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ hW₀_le) _) le_rfl)
    have hh := height_of_mass_indexed dom' u₀' u₁' F' hF'irr (by omega)
      hF'Tot_c hF'Wt_c hc' a ((Fintype.card I - d) * b + W₀ - Δ)
      (by rwa [hF'deg]) hcontact' S_ret q' hF'0 hF'good
    dsimp only at hh
    rw [hF'deg] at hh
    have hm := discounted_weight_mono (2 * b - 2) (2 * a) (b * (b - 1) * d)
      ((Fintype.card I - d) * b) Δ (Fintype.card I * (a * (a + 1) + 1)) W₀ W (by omega) hW₀_le
    exact hh.trans (Nat.add_le_add
      (Nat.mul_le_mul_right G (Nat.mul_le_mul_left 2 hm))
      (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 hW₀_le)))
  have hAgree' : ∀ z ∈ S_ret,
      t ≤ (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x).card := by
    intro z hz
    have hAg_eq : (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x) =
        (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hscale : ((dom x - r)⁻¹) ^ d ≠ 0 := pow_ne_zero d
          (inv_ne_zero (sub_ne_zero.mpr (hr_ne x)))
      have hev := chart_eval r (dom x) (hr_ne x) d (q z) (hq z (hS_ret_S hz))
      change (q' z).eval (dom' x) = ((dom x - r)⁻¹) ^ d * (q z).eval (dom x) at hev
      rw [hev]
      dsimp only [u₀', u₁']
      rw [show ((dom x - r)⁻¹) ^ d * u₀ x + z * (((dom x - r)⁻¹) ^ d * u₁ x) =
        ((dom x - r)⁻¹) ^ d * (u₀ x + z * u₁ x) by ring]
      exact (mul_right_inj' hscale).symm
    exact (hAgree z (hS_ret_S hz)).trans_eq (congrArg Finset.card hAg_eq)
  obtain ⟨loss_tan, J', hJ'_ag, henough, hloss_sum⟩ :=
    polar_pointwise_loss_package dom' u₀' u₁' F' hF'irr (by omega) hF'Tot hF'Tot_c
      (by rwa [hF'deg]) S_ret q' hF'0 hF'lead (fun z hz => (Finset.mem_filter.mp hz).2)
      hF'der_ne hAgree'
  rw [hF'deg] at hloss_sum
  refine ⟨r, S_ret, dom', u₀', u₁', F', q', H_tan, R_tan, V_tan, c_tan, loss_tan, J',
    hr_ne, fun _ => rfl, fun _ => rfl, fun _ => rfl, hS_ret_S,
        hS_disc, hf_irr, hf_deg, hm₀_ge, hm₀_le, hF_tot_m₀, ?_, ?_, hH_ne, ?_,
    hJ'_ag, henough, ?_, ?_, hheight, hloss_sum⟩
  · intro z hz
    rw [mapBiv_eval_comm, hF'0 z hz, map_zero]
  · intro z hz
    rw [mapBiv_deriv_comm]
    exact (map_ne_zero_iff ι hι).mpr (hF'der_ne z hz)
  · intro z hz
    exact ⟨le_rfl, hR_deg z hz, hV_deg z hz⟩
  · intro z hz
    rw [eval_pderiv_zero_mv2EquivBiv, eval_pderiv_one_mv2EquivBiv, RingEquiv.apply_symm_apply,
      mapBiv_coeffDeriv_comm, mapBiv_deriv_comm, ← map_mul, ← map_mul, ← map_add]
    have hzero : H_tan z *
        ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z) +
        V_tan z * (F'.derivative.map (evalRingHom (C z))).eval (q' z) = 0 := by
      linear_combination hrel_tan z hz
    rw [hzero, map_zero]
  · intro z _
    simp [R_tan, map_sub, map_mul]

#print axioms height_of_mass_indexed
#print axioms coordinate_chart_discount
end ArkLib.ProximityGap.Frontier.ReceivedLinePolarChart
