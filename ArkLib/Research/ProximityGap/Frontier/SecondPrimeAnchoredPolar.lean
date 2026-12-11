/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PolarNonlinearComponentCap

/-! # Veronese polar caps with fixed polynomial anchor rows

`PolarNonlinearComponentCap.polar_component_cap_of_totalDegree_gt` uses the Veronese determinant
with no fixed rows. `VeroneseCheapRowPolarCap.veronese_polar_cap` allows up to `s + 1` fixed rows;
for a polynomial affine head `(A, B)` agreeing with the received pair on a large joint core, the
row `(1, A, B)` has denominator one and few lost agreements. Using `p` such anchors removes `p`
of the `C(s+2, 2)` variable rows from the Markov count.

The tangents of `PolarNonlinearComponentCap.coordinate_chart_polar_data` live in a Möbius chart
`x ↦ (x - r)⁻¹`, `u ↦ (x - r)^{-d} u` whose centre `r` is existentially hidden there. This module
re-proves that package with the chart exposed (`coordinate_chart_polar_data_chart`; the proof is
the original one, copied verbatim together with its private helper lemmas), transports the anchors
through `SecondPrimeMobiusSections.chart`, and proves

* `anchored_component_cap_of_totalDegree_gt`: for an irreducible surface of actual total degree
  above `s (s - 1)` and `p ≤ s + 1` distinct polynomial anchors of degree at most `d`, each agreeing
  with the received pair on `t - ℓᵢ` sites, the selected labels are at most
  `anchoredExtraPrice s a p Λ` with `Λ ≥ ∑ ℓᵢ` (Veronese gap reduced by `a Λ`).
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

namespace ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPolar

section MapBivBridges

variable {K : Type} [Field K]

private lemma coeff_coeffDeriv_scalar {R : Type*} [CommRing R] (P : R[X][X]) (j : ℕ) :
    (coefficientDerivative (scalarDerivative R) P).coeff j = (P.coeff j).derivative := rfl

private lemma eval_pderiv_zero_mv2EquivBiv {L : Type*} [Field L]
    (g : MvPolynomial (Fin 2) L) (z₀ y₀ : L) :
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 0 g) =
      ((coefficientDerivative (scalarDerivative L) (mv2EquivBiv g)).map (evalRingHom z₀)).eval y₀ := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    have h0 : coefficientDerivative (scalarDerivative L) (C (C c)) = 0 := by
      apply Polynomial.ext; intro j
      rw [coeff_coeffDeriv_scalar, coeff_C, coeff_zero]
      split_ifs <;> simp
    rw [MvPolynomial.pderiv_C, map_zero, mv2EquivBiv_C, h0, Polynomial.map_zero, eval_zero]
  | add p q hp hq =>
    have hadd : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p + mv2EquivBiv q) =
        coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) +
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv q) := by
      apply Polynomial.ext; intro j
      simp only [coeff_coeffDeriv_scalar, coeff_add, derivative_add]
    rw [map_add, map_add, map_add, hadd, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have hmul : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p * C Polynomial.X) =
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) * C Polynomial.X +
            mv2EquivBiv p := by
        apply Polynomial.ext; intro j
        rw [coeff_coeffDeriv_scalar, coeff_add, coeff_mul_C, coeff_mul_C, coeff_coeffDeriv_scalar,
          derivative_mul, derivative_X, mul_one]
      rw [mv2EquivBiv_X0, hmul, Polynomial.map_add, Polynomial.map_mul, map_C, eval_add, eval_mul,
        eval_C, MvPolynomial.pderiv_X_self, map_one, mul_one]
      exact congrArg₂ (· + ·) (congrArg _ (by simp)) (by rw [eval_mv2EquivBiv_K])
    · have hmul : coefficientDerivative (scalarDerivative L) (mv2EquivBiv p * Polynomial.X) =
          coefficientDerivative (scalarDerivative L) (mv2EquivBiv p) * Polynomial.X := by
        apply Polynomial.ext; intro j
        cases j with
        | zero => simp [coeff_coeffDeriv_scalar]
        | succ k => simp [coeff_coeffDeriv_scalar]
      rw [mv2EquivBiv_X1, hmul, Polynomial.map_mul, Polynomial.map_X, eval_mul, eval_X,
        MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero, mul_zero, add_zero]
      exact congrArg _ (by simp)

private lemma eval_pderiv_one_mv2EquivBiv {L : Type*} [Field L]
    (g : MvPolynomial (Fin 2) L) (z₀ y₀ : L) :
    MvPolynomial.eval ![z₀, y₀] (MvPolynomial.pderiv 1 g) =
      ((mv2EquivBiv g).derivative.map (evalRingHom z₀)).eval y₀ := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.pderiv_C, map_zero, mv2EquivBiv_C, derivative_C, Polynomial.map_zero, eval_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, derivative_add, Polynomial.map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, derivative_mul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · rw [mv2EquivBiv_X0, derivative_C, mul_zero, add_zero, Polynomial.map_mul, map_C, eval_mul,
        eval_C, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero, mul_zero,
        add_zero]
      exact congrArg _ (by simp)
    · rw [mv2EquivBiv_X1, derivative_X, mul_one, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_X, eval_add, eval_mul, eval_X, MvPolynomial.pderiv_X_self, map_one, mul_one]
      exact congrArg₂ (· + ·) (congrArg _ (by simp)) (by rw [eval_mv2EquivBiv_K])

private lemma mapBiv_eval_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((mapBiv ι F).map (evalRingHom (ι (C z)))).eval (ι q) =
      ι ((F.map (evalRingHom (C z))).eval q) := by
  intro ι
  have hcomm : (evalRingHom (ι (C z))).comp (mapRingHom ι) = ι.comp (evalRingHom (C z)) := by
    ext <;> simp
  rw [show mapBiv ι F = F.map (mapRingHom ι) from rfl, Polynomial.map_map, hcomm,
    ← Polynomial.map_map, eval_map]
  simp

private lemma mapBiv_deriv_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((mapBiv ι F).derivative.map (evalRingHom (ι (C z)))).eval (ι q) =
      ι ((F.derivative.map (evalRingHom (C z))).eval q) := by
  intro ι
  rw [show (mapBiv ι F).derivative = mapBiv ι F.derivative from derivative_map F (mapRingHom ι)]
  exact mapBiv_eval_comm F.derivative z q

private lemma mapBiv_coeffDeriv_comm (F : K[X][X][X]) (z : K) (q : K[X]) :
    let ι := algebraMap K[X] (FractionRing K[X])
    ((coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F)).map
      (evalRingHom (ι (C z)))).eval (ι q) =
      ι (((coefficientDerivative (scalarDerivative K[X]) F).map (evalRingHom (C z))).eval q) := by
  intro ι
  have hcd : coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F) =
      mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F) := by
    apply Polynomial.ext; intro j
    have h1 : (coefficientDerivative (scalarDerivative (FractionRing K[X])) (mapBiv ι F)).coeff j =
        ((F.coeff j).map ι).derivative := by
      rw [coeff_coeffDeriv_scalar]
      exact congrArg Polynomial.derivative (coeff_map _ _)
    have h2 : (mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F)).coeff j =
        (F.coeff j).derivative.map ι := by
      rw [show (mapBiv ι (coefficientDerivative (scalarDerivative K[X]) F)).coeff j =
          ((coefficientDerivative (scalarDerivative K[X]) F).coeff j).map ι from coeff_map _ _]
      rfl
    rw [h1, h2, derivative_map]
  exact (congrArg (fun P => (P.map (evalRingHom (ι (C z)))).eval (ι q)) hcd).trans
    (mapBiv_eval_comm (coefficientDerivative (scalarDerivative K[X]) F) z q)


end MapBivBridges

section PolarChartPackage

variable {K : Type} [Field K]

private lemma polar_pointwise_loss_package
    {I : Type} [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (dom' : I ↪ K) (u₀' u₁' : I → K)
    {t m : ℕ} (F' : K[X][X][X])
    (hF'irr : Irreducible F') (hb' : 2 ≤ F'.natDegree)
    (hF'Tot : TotalDegreeLe F' m)
    (hF'Tot_c : ∀ j i a, ((F'.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hchar_b : ∀ r : ℕ, 0 < r → r ≤ F'.natDegree → (r : K) ≠ 0)
    (S_ret : Finset K) (q' : K → K[X])
    (hF'0 : ∀ z ∈ S_ret, (F'.map (evalRingHom (C z))).eval (q' z) = 0)
    (hF'lead : ∀ z ∈ S_ret, F'.leadingCoeff.eval (C z) ≠ 0)
    (hF'discr_S : ∀ z ∈ S_ret, F'.discr.eval (C z) ≠ 0)
    (hF'der_ne : ∀ z ∈ S_ret, (F'.derivative.map (evalRingHom (C z))).eval (q' z) ≠ 0)
    (hAgree' : ∀ z ∈ S_ret, t ≤ (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x).card) :
    let L := FractionRing K[X]
    let b := F'.natDegree
    let G := (2 * b - 2) * m - b * (b - 1)
    let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
    let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
    let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
    ∃ (loss_tan : K → ℕ) (J' : K → Finset I),
      (∀ z ∈ S_ret, ∀ x ∈ J' z,
        (R_tan z).eval (dom' x) = u₀' x * (H_tan z).eval (dom' x) ∧
        (V_tan z).eval (dom' x) = u₁' x * (H_tan z).eval (dom' x)) ∧
      (∀ z ∈ S_ret, t ≤ (J' z).card + loss_tan z) ∧
      (∑ z ∈ S_ret, loss_tan z ≤ (G + m) * Fintype.card I) := by
  classical
  let L := FractionRing K[X]
  set b := F'.natDegree
  set G := (2 * b - 2) * m - b * (b - 1)
  let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
  let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
  let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
  have hF'discr_ne : F'.discr ≠ 0 := discr_ne_zero F' hF'irr hb' (hchar_b b (by omega) le_rfl)
  obtain ⟨V, U, H_fac, hV0, hU0, hH0, _, hdvd_all, hsplit, hVZ_le, _, _, hHx_all, _⟩ :=
    factor_split F'.discr hF'discr_ne
  have hVdvd : V.map C ∣ F'.discr := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd_all)
  have : Fact (Irreducible (F'.map (genericCoeffs (R := K[X]) (L := L)))) :=
    ⟨irreducible_map_genericCoeffs F' hF'irr (by omega)⟩
  obtain ⟨D₁, hδ₁, hD₁⟩ := exists_regular_logDerivZ (L := L) F' hF'irr hb' hchar_b hU0 hsplit
  have hF'x_ne : ∀ x : I, F'.map (mapRingHom (evalRingHom (dom' x))) ≠ 0 := by
    intro x hx
    have hprim : F'.IsPrimitive := hF'irr.isPrimitive (by omega)
    have hdvd_all_x : ∀ j, C (Polynomial.X - C (dom' x)) ∣ F'.coeff j := by
      intro j
      have h0 := congrArg (fun g : K[X][X] => g.coeff j) hx
      rw [coeff_map, coeff_zero] at h0
      refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => dvd_iff_isRoot.mpr ?_
      have h1 := congrArg (fun g : K[X] => g.coeff i) h0
      simpa [coe_mapRingHom, coeff_map, coe_evalRingHom] using h1
    have hu := hprim (C (Polynomial.X - C (dom' x))) ((C_dvd_iff_dvd_coeff _ _).mpr hdvd_all_x)
    have hux : IsUnit (Polynomial.X - C (dom' x) : K[X]) := isUnit_C.mp hu
    exact (by simp : (Polynomial.X - C (dom' x) : K[X]).natDegree ≠ 0)
      (natDegree_eq_zero_of_isUnit hux)
  have hHx_ne : ∀ x : I, H_fac.map (evalRingHom (dom' x)) ≠ 0 := fun x => hHx_all (dom' x)
  let L_line : I → K[X] := fun x => C (u₀' x) + C (u₁' x) * Polynomial.X
  have hL_deg : ∀ x : I, (L_line x).natDegree ≤ 1 := fun x =>
    (natDegree_add_le _ _).trans (max_le (by rw [natDegree_C]; exact Nat.zero_le 1)
      ((natDegree_C_mul_le _ _).trans (by rw [natDegree_X])))
  have hfac_site : ∀ x : I,
      ∃ (j : ℕ) (B : K[X][X]),
        j ≤ b ∧ B ≠ 0 ∧ B.eval (L_line x) ≠ 0 ∧ (B.eval (L_line x)).natDegree ≤ m ∧
        F'.map (mapRingHom (evalRingHom (dom' x))) = (Polynomial.X - C (L_line x)) ^ j * B := by
    intro x
    let Fx := F'.map (mapRingHom (evalRingHom (dom' x)))
    obtain ⟨j, B, hjle, hB0, hBeval, hfac⟩ := exists_max_linear_factor Fx (hF'x_ne x) (L_line x)
    have hFx_tot : TotalDegreeLe Fx m := by
      intro k hk
      rw [coeff_map] at hk ⊢
      have hk' : F'.coeff k ≠ 0 := fun h0 => hk (by simp [h0])
      exact (Nat.add_le_add_right natDegree_map_le k).trans (hF'Tot k hk')
    have hB_tot : TotalDegreeLe B m := by
      have hgen : ∀ r : ℕ, ∀ P Q : K[X][X], TotalDegreeLe P m →
          P = (Polynomial.X - C (L_line x)) ^ r * Q → TotalDegreeLe Q m := by
        intro r
        induction r with
        | zero => intro P Q hP hPQ; simp at hPQ; exact hPQ ▸ hP
        | succ r ih =>
          intro P Q hP hPQ
          have hstep1 := totalDegreeLe_of_mul_linear (hL_deg x) hP
            (by rw [hPQ, pow_succ', mul_assoc])
          exact ih _ Q (fun k hk => (hstep1 k hk).trans (Nat.sub_le m 1)) rfl
      exact hgen j Fx B hFx_tot hfac
    exact ⟨j, B, hjle.trans natDegree_map_le, hB0, hBeval,
      natDegree_eval_linear_le (hL_deg x) hB_tot, hfac⟩
  let j_site : I → ℕ := fun x => Classical.choose (hfac_site x)
  let B_site : I → K[X][X] := fun x => Classical.choose (Classical.choose_spec (hfac_site x))
  have hsite_spec : ∀ x : I,
      j_site x ≤ b ∧ B_site x ≠ 0 ∧ (B_site x).eval (L_line x) ≠ 0 ∧
      ((B_site x).eval (L_line x)).natDegree ≤ m ∧
      F'.map (mapRingHom (evalRingHom (dom' x))) =
        (Polynomial.X - C (L_line x)) ^ j_site x * B_site x :=
    fun x => Classical.choose_spec (Classical.choose_spec (hfac_site x))
  let badSite : I → Finset K := fun x =>
    S_ret.filter fun z =>
      ((B_site x).eval (L_line x)).eval z = 0 ∨ (H_fac.map (evalRingHom (dom' x))).eval z = 0
  have hbad_card : ∀ x : I, (badSite x).card ≤ G + m := by
    intro x
    have hsub : badSite x ⊆
        (((B_site x).eval (L_line x)).roots.toFinset) ∪
          ((H_fac.map (evalRingHom (dom' x))).roots.toFinset) := by
      intro z hz
      rcases (Finset.mem_filter.mp hz).2 with h1 | h2
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          ((mem_roots (hsite_spec x).2.2.1).mpr h1))
      · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          ((mem_roots (hHx_ne x)).mpr h2))
    have hc1 : (((B_site x).eval (L_line x)).roots.toFinset).card ≤ m :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hsite_spec x).2.2.2.1)
    have hc2 : ((H_fac.map (evalRingHom (dom' x))).roots.toFinset).card ≤ G := by
      have hH_Z : H_fac.natDegree ≤ G :=
        (Nat.le_add_left _ _).trans (hVZ_le.trans (discr_natDegree_le F' hb' hF'Tot_c))
      exact (Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (natDegree_map_le.trans hH_Z))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let J' : K → Finset I := fun z =>
    Finset.univ.filter fun x =>
      (q' z).eval (dom' x) = u₀' x + z * u₁' x ∧ z ∉ badSite x
  let loss_tan : K → ℕ := fun z => (Finset.univ.filter fun x => z ∈ badSite x).card
  refine ⟨loss_tan, J', ?_, ?_, ?_⟩
  · intro z hz x hx
    obtain ⟨_, hqx, hnotbad⟩ := Finset.mem_filter.mp hx
    have hnot_or : ¬ (((B_site x).eval (L_line x)).eval z = 0 ∨
        (H_fac.map (evalRingHom (dom' x))).eval z = 0) :=
      fun h => hnotbad (Finset.mem_filter.mpr ⟨hz, h⟩)
    push Not at hnot_or
    obtain ⟨hBz_ne, hHz_ne⟩ := hnot_or
    have hB_eval : ((B_site x).map (evalRingHom z)).eval ((q' z).eval (dom' x)) ≠ 0 := by
      have hEq : ((B_site x).eval (L_line x)).eval z =
          ((B_site x).map (evalRingHom z)).eval (u₀' x + z * u₁' x) := by
        have h := Polynomial.hom_eval₂ (B_site x) (RingHom.id K[X]) (evalRingHom z) (L_line x)
        simpa [L_line, eval_map, eval₂_id, mul_comm (u₁' x) z] using h
      rwa [hqx, ← hEq]
    have hj_pos : 0 < j_site x := by
      by_contra h0
      have hj0 : j_site x = 0 := by omega
      have hfac := (hsite_spec x).2.2.2.2
      rw [hj0, pow_zero, one_mul] at hfac
      have hFxz0 : ((F'.map (mapRingHom (evalRingHom (dom' x)))).map (evalRingHom z)).eval
          ((q' z).eval (dom' x)) = 0 := by
        have hcomm : (evalRingHom z).comp (mapRingHom (evalRingHom (dom' x))) =
            (evalRingHom (dom' x)).comp (evalRingHom (C z)) := by
          ext <;> simp
        rw [Polynomial.map_map, hcomm, ← Polynomial.map_map, eval_map]
        have h := Polynomial.hom_eval₂ (F'.map (evalRingHom (C z))) (RingHom.id K[X])
          (evalRingHom (dom' x)) (q' z)
        have h0 := congrArg (evalRingHom (dom' x)) (hF'0 z hz)
        simpa [eval₂_id] using h.symm.trans h0
      rw [hfac] at hFxz0
      exact hB_eval hFxz0
    have hfact : ((j_site x).factorial : K) ≠ 0 := by
      have hgen : ∀ n : ℕ, n ≤ b → (n.factorial : K) ≠ 0 := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hle
          rw [Nat.factorial_succ, Nat.cast_mul]
          exact mul_ne_zero (hchar_b (n + 1) (by omega) hle) (ih (by omega))
      exact hgen (j_site x) (hsite_spec x).1
    have hVz : V.eval z ≠ 0 := by
      intro hvz
      obtain ⟨qV, hqV⟩ := hVdvd
      have h0 := congrArg (fun p : K[X][X] => p.eval (C z)) hqV
      have hVC : (V.map C).eval (C z) = C (V.eval z) := by simp [eval_map]
      rw [eval_mul, hVC, hvz, C_0, zero_mul] at h0
      exact hF'discr_S z hz h0
    have hHtilde_ne : ((V.map C * H_fac).eval (C z)).eval (dom' x) ≠ 0 := by
      have hVC : (V.map C).eval (C z) = C (V.eval z) := by simp [eval_map]
      rw [eval_mul, hVC, eval_mul, eval_C]
      have hHev : (H_fac.eval (C z)).eval (dom' x) = (H_fac.map (evalRingHom (dom' x))).eval z := by
        rw [eval_map]
        have h := Polynomial.hom_eval₂ H_fac (RingHom.id K[X]) (evalRingHom (dom' x)) (C z)
        simpa [eval₂_id] using h
      rw [hHev]
      exact mul_ne_zero hVz hHz_ne
    have hcard : (F'.natDegree : Cardinal) < Cardinal.mk K :=
      (Cardinal.natCast_lt_aleph0 (n := F'.natDegree)).trans_le (Cardinal.aleph0_le_mk K)
    have hrt := received_tangent (L := L) F' (dom' x) z (u₀' x) (u₁' x) (q' z)
      (hF'lead z hz) (hF'0 z hz) (hF'der_ne z hz) D₁ hD₁ (V.map C * H_fac) hδ₁
      hHtilde_ne hqx (j_site x) hj_pos hfact hcard (B_site x) hB_eval (hsite_spec x).2.2.2.2
    refine ⟨?_, hrt.2.1⟩
    simp only [eval_sub, eval_mul, eval_C]
    exact hrt.2.2
  · intro z hz
    have hsub : (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x) ⊆
        J' z ∪ (Finset.univ.filter fun x => z ∈ badSite x) := by
      intro x hx
      by_cases hb0 : z ∈ badSite x
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hb0⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2, hb0⟩)
    exact (hAgree' z hz).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  · have hswap : ∑ z ∈ S_ret, loss_tan z = ∑ x : I, (badSite x).card := by
      simp_rw [loss_tan, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsub : badSite x ⊆ S_ret := Finset.filter_subset _ _
      rw [← Finset.card_filter, show S_ret.filter (fun z => z ∈ badSite x) = badSite x from by
        ext z; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩]
    rw [hswap]
    calc ∑ x : I, (badSite x).card ≤ ∑ _x : I, (G + m) := Finset.sum_le_sum fun x _ => hbad_card x
      _ = Fintype.card I * (G + m) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (G + m) * Fintype.card I := Nat.mul_comm _ _

/-- **Johnson-Free Chart + Height + Pointwise Loss + Smooth Tangent Package**:
given an irreducible surface `F : K[X][X][X]` of value degree `b ≥ 2`, total degree `≤ m`,
weighted degree `≤ W`, and sections `(z, q z)` for `z ∈ S`, returns a retained subset
`S_ret ⊆ S` (`(S \ S_ret).card ≤ G + 2 * b * m`), transformed coordinates `(dom', u₀', u₁')`,
transformed surface `F'` (with actual total degree `m₀` satisfying `b ≤ m₀ ≤ m` and matching
`F`'s own scalar/value support), transformed sections `q'`, reduced tangent triples `(H, R, V)`,
height degrees `c`, pointwise losses `loss`, and good agreement sets `J'` satisfying every
hypothesis of `VeroneseCheapRowPolarCap.{veronese_polar_cap_p0, conic_five_column_cap}`
(with ZERO Johnson assumption!). -/
theorem coordinate_chart_polar_data_chart
    {I : Type} [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a, ((F.coeff j).coeff i).coeff a ≠ 0 → a + j * d ≤ W)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S, t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    let L := FractionRing K[X]
    let ι := algebraMap K[X] L
    let b := F.natDegree
    let A := (2 * b - 2) * W - b * (b - 1) * d
    let G := (2 * b - 2) * m - b * (b - 1)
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
        ι (H z) * MvPolynomial.eval ![ι (C z), ι (q' z)] (MvPolynomial.pderiv 0 (mv2EquivBiv.symm f)) +
        ι (V z) * MvPolynomial.eval ![ι (C z), ι (q' z)] (MvPolynomial.pderiv 1 (mv2EquivBiv.symm f)) = 0) ∧
      (∀ z ∈ S_ret, ι (R z) = ι (q' z) * ι (H z) - ι (C z) * ι (V z)) ∧
      (∑ z ∈ S_ret, c z ≤ 2 * A * G + 2 * W * m) ∧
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
    have hsupp : Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j ∈ (mv2EquivBiv.symm f).support := by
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
    fun z hz => eval_deriv_ne_zero_of_discr_ne_zero F' (by omega) z (q' z) (hF'0 z hz) (hF'good z hz)
  let H_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).2
  let V_tan : K → K[X] := fun z => (tangentPair (L := L) F' z (q' z)).1
  let R_tan : K → K[X] := fun z => q' z * H_tan z - C z * V_tan z
  let c_tan : K → ℕ := fun z => (H_tan z).natDegree
  have hH_ne : ∀ z ∈ S_ret, H_tan z ≠ 0 := fun z _ =>
    nonZeroDivisors.ne_zero (IsFractionRing.den K[X] _).property
  have hrel_tan : ∀ z ∈ S_ret,
      (F'.derivative.map (evalRingHom (C z))).eval (q' z) * V_tan z =
        -(((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)) *
          H_tan z := by
    intro z hz
    let t_z := (F'.derivative.map (evalRingHom (C z))).eval (q' z)
    let w_z := ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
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
      let w_z := ((coefficientDerivative (scalarDerivative K[X]) F').map (evalRingHom (C z))).eval (q' z)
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
  have hheight : ∑ z ∈ S_ret, c_tan z ≤ 2 * A * G + 2 * W * m := by
    have h := total_denominator_height_le F' hF'irr (by omega) hF'Tot_c hF'Wt_W
      (by rwa [hF'deg]) S_ret q' hF'0 hF'good
    rwa [hF'deg] at h
  have hAgree' : ∀ z ∈ S_ret,
      t ≤ (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x).card := by
    intro z hz
    have hAg_eq : (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x) =
        (Finset.univ.filter fun x => (q' z).eval (dom' x) = u₀' x + z * u₁' x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hscale : ((dom x - r)⁻¹) ^ d ≠ 0 := pow_ne_zero d (inv_ne_zero (sub_ne_zero.mpr (hr_ne x)))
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
    hr_ne, fun _ => rfl, fun _ => rfl, fun _ => rfl, hS_ret_S, hS_disc, hf_irr, hf_deg, hm₀_ge, hm₀_le, hF_tot_m₀, ?_, ?_, hH_ne, ?_,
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

end PolarChartPackage

/-! ## Anchored Veronese polar caps -/

/-- Veronese polar price with `p` fixed polynomial anchor rows whose lost agreements total at
most `Λ`. -/
def anchoredExtraPrice (s a p Λ n d t W m b : ℕ) : ℕ :=
  let A := (2 * b - 2) * W - b * (b - 1) * d
  let G := (2 * b - 2) * m - b * (b - 1)
  let C0 := 2 * A * G + 2 * W * m
  let loss := (G + m) * n
  let h := (s + 2).choose 2
  let gap := a * h * t - ((a + 2).choose 3 * n + (s * (s + 1) * (s + 2) / 3) * d + a * Λ)
  G + 2 * b * m + s * (m * (m - 1) - (m - b) * (m - b - 1)) + (h - p) * (a * loss + s * C0) / gap

section AnchoredCap

variable {K : Type} [Field K]

/-- The Möbius chart of `SecondPrimeMobiusSections` is injective. -/
theorem chart_injective (r : K) (D : ℕ) : Function.Injective (chart r D) := by
  intro p q h
  have h1 : (p.taylor r).reflect D = (q.taylor r).reflect D := h
  have h2 := congrArg (reflect D) h1
  rw [reflect_reflect, reflect_reflect] at h2
  exact (taylorEquiv r).injective (by simpa using h2)

variable {I : Type} [Infinite K] [DecidableEq K] [Fintype I] [DecidableEq I]

/-- **Anchored Veronese polar cap.** For an irreducible surface of actual total degree above
`s (s - 1)` and `p ≤ s + 1` distinct polynomial anchors `(Aᵢ, Bᵢ)` of degree at most `d`, each
agreeing with the received pair on `Sᵢ` with `t ≤ |Sᵢ| + ℓᵢ`, the selected labels are at most
`anchoredExtraPrice s a p Λ` for any `Λ ≥ ∑ ℓᵢ`. -/
theorem anchored_component_cap_of_totalDegree_gt
    (dom : I ↪ K) (u₀ u₁ : I → K)
    {s a p Λ d t W m : ℕ} (F : K[X][X][X])
    (hFirr : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → i + j ≤ m)
    (hWt : ∀ j i a', ((F.coeff j).coeff i).coeff a' ≠ 0 → a' + j * d ≤ W)
    (has : a ≤ s) (hps : p ≤ s + 1) (hp_lt : p < (s + 2).choose 2)
    (anc : Fin p → K[X] × K[X]) (hanc : Function.Injective anc)
    (hanc_deg : ∀ i, (anc i).1.natDegree ≤ d ∧ (anc i).2.natDegree ≤ d)
    (Sanc : Fin p → Finset I) (lanc : Fin p → ℕ)
    (hanc_ag : ∀ i, ∀ x ∈ Sanc i, (anc i).1.eval (dom x) = u₀ x ∧ (anc i).2.eval (dom x) = u₁ x)
    (hanc_en : ∀ i, t ≤ (Sanc i).card + lanc i)
    (hΛ : ∑ i, lanc i ≤ Λ)
    (hgap : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d + a * Λ <
      a * (s + 2).choose 2 * t)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max (max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree)
        (m * (m - 1)) →
      (r : K) ≠ 0)
    (hm_gt : ∃ j i, (F.coeff j).coeff i ≠ 0 ∧ s * (s - 1) < i + j)
    (S : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ S, (q z).natDegree ≤ d)
    (hF0 : ∀ z ∈ S, F.eval₂ (evalRingHom (C z)) (q z) = 0)
    (hAgree : ∀ z ∈ S,
      t ≤ (Finset.univ.filter fun x => (q z).eval (dom x) = u₀ x + z * u₁ x).card) :
    S.card ≤ anchoredExtraPrice s a p Λ (Fintype.card I) d t W m F.natDegree := by
  let L := FractionRing K[X]
  let ι := algebraMap K[X] L
  have hι : Function.Injective ι := IsFractionRing.injective K[X] L
  have hchar_log : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * W - F.natDegree * (F.natDegree - 1) * d) F.natDegree →
      (r : K) ≠ 0 :=
    fun r hr hle => hchar r hr (hle.trans (le_max_left _ _))
  obtain ⟨r, S_ret, dom', u₀', u₁', F', q', H, R, V, c, loss, J', hr_ne, hdom', hu₀', hu₁',
      hsub, hdisc, hf_irr, hf_deg, hm₀_ge, hm₀_le, hF_tot_m₀, hpt_on, hpt_sm, hH_ne, hdeg, hag,
      henough, htan, hR_eq, hC₀, hR₀⟩ :=
    coordinate_chart_polar_data_chart dom u₀ u₁ F hFirr hb hTot hWt hchar_log S q hq hF0 hAgree
  let f : L[X][X] := mapBiv ι F'
  let m₀ : ℕ := (mv2EquivBiv.symm f).totalDegree
  have hsplit : S.card = (S \ S_ret).card + S_ret.card :=
    (Finset.card_sdiff_add_card_eq_card hsub).symm
  rw [hsplit]
  by_cases hempty : S_ret = ∅
  · have h0 : S_ret.card = 0 := by rw [hempty]; rfl
    rw [h0, add_zero]
    unfold anchoredExtraPrice
    dsimp only
    exact (hdisc.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
  have hf_geom : Irreducible (mapBiv (algebraMap L (AlgebraicClosure L)) f) :=
    irreducible_algebraicClosure_of_smooth_y f hf_irr (ι (C z₀)) (ι (q' z₀))
      (hpt_on z₀ hz₀) (hpt_sm z₀ hz₀)
  have hm₀_gt : s * (s - 1) < m₀ := by
    obtain ⟨j₁, i₁, hne₁, hgt₁⟩ := hm_gt
    have := hF_tot_m₀ j₁ i₁ _ (leadingCoeff_ne_zero.mpr hne₁)
    dsimp only [m₀, f, ι, L]
    omega
  have hm₀_ge' : F.natDegree ≤ m₀ := hm₀_ge
  have hm₀_le' : m₀ ≤ m := hm₀_le
  have hchar_m₀ : ∀ k : ℕ, 0 < k → k ≤ m₀ * (m₀ - 1) → (k : K) ≠ 0 := by
    intro k hk hkle
    have hmul : m₀ * (m₀ - 1) ≤ m * (m - 1) :=
      Nat.mul_le_mul hm₀_le' (Nat.sub_le_sub_right hm₀_le' 1)
    exact hchar k hk ((hkle.trans hmul).trans (le_max_right _ _))
  let D' := a * (s + 2).choose 2 * t -
    ((a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d + a * Λ)
  have hD'_pos : 0 < D' := by dsimp only [D']; omega
  have hpt_inj : Set.InjOn (fun z : K => (ι (C z), ι (q' z))) (S_ret : Set K) := by
    intro z₁ _ z₂ _ heq
    exact C_injective (hι (congrArg Prod.fst heq))
  -- The anchors, transported to the chart.
  let Hf : Fin p → K[X] := fun _ => 1
  let Rf : Fin p → K[X] := fun i => chart r d (anc i).1
  let Vf : Fin p → K[X] := fun i => chart r d (anc i).2
  have hHf : ∀ i, Hf i ≠ 0 := fun _ => one_ne_zero
  have hfix_inj : Function.Injective fun i : Fin p =>
      (ι (Rf i) / ι (Hf i), ι (Vf i) / ι (Hf i)) := by
    intro i j hij
    simp only [Hf, map_one, div_one, Prod.mk.injEq] at hij
    apply hanc
    exact Prod.ext (chart_injective r d (hι hij.1)) (chart_injective r d (hι hij.2))
  have hfix_deg : ∀ i, (Hf i).natDegree ≤ 0 ∧ (Rf i).natDegree ≤ d + 0 ∧
      (Vf i).natDegree ≤ d + 0 := fun i =>
    ⟨by simp [Hf], chart_degree_le r d _ (hanc_deg i).1, chart_degree_le r d _ (hanc_deg i).2⟩
  have hfix_ag : ∀ i, ∀ x ∈ Sanc i,
      (Rf i).eval (dom' x) = u₀' x * (Hf i).eval (dom' x) ∧
      (Vf i).eval (dom' x) = u₁' x * (Hf i).eval (dom' x) := by
    intro i x hx
    obtain ⟨hA, hB⟩ := hanc_ag i x hx
    simp only [Hf, eval_one, mul_one, Rf, Vf]
    rw [hdom' x, hu₀' x, hu₁' x, chart_eval r (dom x) (hr_ne x) d _ (hanc_deg i).1,
      chart_eval r (dom x) (hr_ne x) d _ (hanc_deg i).2, hA, hB]
    exact ⟨rfl, rfl⟩
  have hgap' : (a + 2).choose 3 * Fintype.card I + (s * (s + 1) * (s + 2) / 3) * d +
      a * (∑ i, lanc i) + s * (∑ _i : Fin p, (0 : ℕ)) + D' ≤ a * (s + 2).choose 2 * t := by
    have h1 := Nat.mul_le_mul_left a hΛ
    simp only [Finset.sum_const_zero, mul_zero, add_zero]
    dsimp only [D']
    omega
  have hret := veronese_polar_cap has hps hp_lt (by omega : 2 ≤ m₀) hm₀_ge' hm₀_gt hchar_m₀
    dom' u₀' u₁' Hf Rf Vf (fun _ => 0) lanc Sanc hHf hfix_inj hfix_deg hfix_ag hanc_en
    f rfl (le_of_eq hf_deg) hf_geom S_ret (fun z => (ι (C z), ι (q' z))) hpt_inj hpt_on H R V c
    loss J' hH_ne hdeg hag henough htan hR_eq hC₀ hR₀ hD'_pos hgap'
  have hbez_le : s * (m₀ * (m₀ - 1) - (m₀ - F.natDegree) * (m₀ - F.natDegree - 1)) ≤
      s * (m * (m - 1) - (m - F.natDegree) * (m - F.natDegree - 1)) :=
    Nat.mul_le_mul_left s (polar_bezout_mono hm₀_ge' hm₀_le')
  dsimp only [D'] at hret
  unfold anchoredExtraPrice
  dsimp only
  omega

end AnchoredCap

#print axioms coordinate_chart_polar_data_chart
#print axioms chart_injective
#print axioms anchored_component_cap_of_totalDegree_gt

end ArkLib.ProximityGap.Frontier.SecondPrimeAnchoredPolar
