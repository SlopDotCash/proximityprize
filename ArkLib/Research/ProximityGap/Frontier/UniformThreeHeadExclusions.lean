/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeCubicExact
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeUnrestrictedJetBudget
import ArkLib.Research.ProximityGap.Frontier.IntrinsicCubicQuotientWindow

/-! # Uniform component exclusions for rate one-sixteenth and `n = 16 k ≥ 2^30`

Parameterizes the fixed-length (`n = 2^30`) linear, quadratic, cubic, and quartic
obstruction bounds of `SecondPrimeCubicExact` to EVERY length `n = 16 * k ≥ 2^30`
(`d = k - 1`, `t₀ = n / 3 - 1`, `p > 3 * n ^ 2`):
- **Quartic weight & label cap**: `weight d f ≤ 283 * n / 1000` and `L.card ≤ 268435546`.
- **Cubic weight & polar-gcd / unrestricted-jet label cap**:
  `weight d f ≤ 271 * n / 1000` (for more than `100663466` labels),
  `3 * totalOrder + 35 * d ≤ 2 * n + 16 * w + 404` (for at least `5 * n / 4 - 34` labels), and
  hence `population.card < 5 * n / 4 - 34`. The cap is proved by contradiction from a
  population of at least `5 * n / 4 - 34` labels; the theorem does not state the smaller
  fixed-length bound `1200005270` of `IntrinsicCubicPopulation`.
- **Linear secant extraction & quadratic label cap**: `185` labels on a degree-`≤ 34`
  value-linear factor yield a base-field secant; any irreducible quadratic carries `≤ 263`.
-/

set_option autoImplicit false
noncomputable section

open Polynomial Finset Module
open scoped NNReal ENNReal BigOperators Differential

namespace ArkLib.ProximityGap.Frontier.UniformThreeHeadExclusions

open SecondPrimeQuarticInterpolation SecondPrimeDegreeSevenDimension
open SecondPrimeSectionResultant SecondPrimeCoordinateWeight SecondPrimeKernelCapacity
open TerminalQuarticLocalization TerminalQuarticHessianTransport
open JetMultiplierGraph IntrinsicReceivedSections QuarticIntrinsicAuxiliary
open IntrinsicQuarticSectionCap IntrinsicCubicQuotientWindow
open IntegralSectionChart SecondPrimeActualPopulations IntrinsicCubicPopulation
open HalfPredecessorBadEventRichPointBridge HalfPredecessorLineCoreGeometry
open HalfPredecessorSecantLines SecondPrimeUnrestrictedJetBudget
open _root_.ProximityGap

/-! ## Shared helpers -/

private theorem card_monomials_eq_sum (s v d t : ℕ) :
    Fintype.card (Monomials s v d t) = ∑ j ∈ Finset.range (v + 1), (s + 1 - j) * (t - j * d) := by
  simp only [Monomials, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (s + 1 - j) * (t - j * d))]

private theorem nslots_lower_card (s b d t : ℕ) :
    (s + 1 - b) * (∑ j ∈ Finset.range (b + 1), (t - j * d)) ≤
      Fintype.card (Monomials s b d t) := by
  rw [card_monomials_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (by have := Finset.mem_range.mp hi; omega) _)

private theorem nslots_upper_card (s b d t : ℕ) :
    Fintype.card (Monomials s b d t) ≤
      (s + 1) * (∑ j ∈ Finset.range (b + 1), (t - j * d)) := by
  rw [card_monomials_eq_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (Nat.sub_le ..)

private theorem cast_nslots (v d k : ℕ) (hk : (k - 1) * d ≤ v) :
    ((∑ j ∈ Finset.range k, (v - j * d) : ℕ) : ℤ) = slots (v : ℤ) (d : ℤ) k := by
  simp only [slots, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh : i * d ≤ v :=
    (Nat.mul_le_mul_right d (by have := Finset.mem_range.mp hi; omega)).trans hk
  rw [Nat.cast_sub hh, Nat.cast_mul]

private theorem generic_flat_height {K : Type} [Field K] (f : K[X][X][X]) (m : ℕ)
    (hf : WeightedSylvesterDegree.TotalDegreeLe f m) :
    Polynomial.Bivariate.degreeX (localPlane f) ≤ m := by
  apply Finset.sup_le
  intro j hj
  have hn : f.coeff j ≠ 0 := by
    intro hz
    apply Polynomial.mem_support_iff.mp hj
    simp only [localPlane, mapPlane, coeff_map, hz, map_zero]
  have he := hf j hn
  change ((localPlane f).coeff j).natDegree ≤ _
  simp only [localPlane, mapPlane, coeff_map, coe_mapRingHom]
  exact natDegree_map_le.trans (by omega)

private theorem scalar_permute {K : Type} [Field K] (f : K[X][X][X]) (m : ℕ)
    (hf : WeightedSylvesterDegree.TotalDegreeLe f m) : ScalarValueBound (permute f) m := by
  intro j a ha
  let q := ((permute f).coeff j).coeff a
  have hn : f.coeff j ≠ 0 := fun hz => ha (by simp [permute_coeff, hz])
  have he := hf j hn
  have hlead : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr ha
  have hs : ((f.coeff j).coeff q.natDegree).coeff a ≠ 0 := by
    rwa [← ApolarReciprocalCharts.swap_coeff, ← permute_coeff]
  have hc : q.natDegree ≤ (f.coeff j).natDegree :=
    le_natDegree_of_ne_zero (fun hz => hs (by simp [hz]))
  change q.natDegree + j ≤ m
  omega

private theorem coordinate_permute {K : Type} [Field K] (f : K[X][X][X]) (d : ℕ) :
    Polynomial.Bivariate.natWeightedDegree (localPlane (permute f)) 1 d ≤ weight d f := by
  apply Finset.sup_le
  intro j hj
  let q := (permute f).coeff j
  have hq : q ≠ 0 := by
    intro hz
    apply Polynomial.mem_support_iff.mp hj
    simp only [localPlane, mapPlane, coeff_map, show (permute f).coeff j = 0 from hz, map_zero]
  have hh : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hq
  let A := q.coeff q.natDegree
  have hA : A.coeff A.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hh
  have hc : ((f.coeff j).coeff A.natDegree).coeff q.natDegree ≠ 0 := by
    rwa [← ApolarReciprocalCharts.swap_coeff, ← permute_coeff]
  have hd := coeff_weight_le d f hc
  change 1 * ((localPlane (permute f)).coeff j).natDegree + d * j ≤ _
  simp only [localPlane, mapPlane, coeff_map, coe_mapRingHom, one_mul,
    natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K)]
  simpa only [Nat.mul_comm j d] using hd

private theorem root_eq_permute {K : Type} [Field K] (f : K[X][X][X]) (z : K) (q : K[X]) :
    (mapPlane (evalRingHom z) (permute f)).eval q = f.eval₂ (evalRingHom (C z)) q := by
  have he : mapPlane (evalRingHom z) (permute f) = f.map (evalRingHom (C z)) := by
    apply Polynomial.ext
    intro j
    simp only [mapPlane, coeff_map, permute_coeff, coe_mapRingHom, coe_evalRingHom]
    simpa only [Polynomial.Bivariate.evalX_eq_map, Polynomial.Bivariate.evalY] using
      (Polynomial.Bivariate.evalY_eq_evalX_swap z (f.coeff j)).symm
  rw [he, eval_map]

private theorem flat_root {K : Type} [Field K] (f : K[X][X][X]) (z : K) (q : K[X])
    (h : f.eval₂ (evalRingHom (C z)) q = 0) :
    ((localPlane f).map (evalRingHom (RatFunc.C z))).eval (algebraMap K[X] (RatFunc K) q) = 0 := by
  let θ := algebraMap K[X] (RatFunc K)
  have he : (localPlane f).map (evalRingHom (RatFunc.C z)) =
      (f.map (evalRingHom (C z))).map θ := by
    apply Polynomial.ext
    intro j
    simp only [localPlane, mapPlane, coeff_map, coe_mapRingHom, coe_evalRingHom]
    change ((f.coeff j).map θ).eval (θ (C z)) = θ ((f.coeff j).eval (C z))
    rw [eval_map_apply]
  rw [he, eval_map_apply, eval_map, h, map_zero]

/-! ## Section 1: Uniform Quartic Weight Bound & Label Cap -/

section Quartic

variable {K F ι : Type} [Field K] [Field F] [Fintype ι]

/-- Parametric quartic coordinate-weight bound `weight (k - 1) f ≤ 283 * (16 * k) / 1000`
for all `16 * k ≥ 2^30` and `t₀ = 16 * k / 3 - 1`. -/
theorem uniform_quartic_weight {k : ℕ} (hk : 2 ^ 26 ≤ k)
    (φ : F →+* K) (dom : ι ↪ K) (u₀ u₁ : ι → K)
    (hn : Fintype.card ι = 16 * k) (f : Surface K) (hi : Irreducible f)
    (hb : f.natDegree = 4) (hf : WeightedSylvesterDegree.TotalDegreeLe f 34)
    (G : Finset F) (w : F → K[X]) (hlarge : 646 < G.card)
    (hfit : ∀ z ∈ G, (w z).natDegree ≤ k - 1 ∧ ∃ S : Finset ι, 16 * k / 3 - 1 ≤ S.card ∧
      ∀ i ∈ S, (w z).eval (dom i) = u₀ i + φ z * u₁ i)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (w z) = 0) :
    weight (k - 1) f ≤ 283 * (16 * k) / 1000 := by
  classical
  let n := 16 * k
  let d := k - 1
  let t₀ := n / 3 - 1
  let w₄ := 283 * n / 1000
  by_contra! hweight
  have hsize : Fintype.card ι * (119 + 1) + Fintype.card (Monomials 115 1 d (t₀ - (w₄ + 1))) <
      Fintype.card (Monomials 119 5 d t₀) := by
    rw [hn, card_monomials_eq_sum, card_monomials_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [n, d, t₀, w₄] at *
    omega
  obtain ⟨c, hc, hesc⟩ := escapes dom u₀ u₁ f hsize
  have hdiv := divides_interpolation_kernel (s := 119) (v := 5) φ dom u₀ u₁ f hi
    (by omega) (by omega) hf G w hfit hroot (by simpa [hb] using hlarge) c hc
  obtain ⟨H, hH⟩ := hdiv
  have hne : surface c ≠ 0 := by
    intro hz
    apply hesc 0
    rw [hz]
    change 0 = f * surfaceLinear 0
    rw [map_zero, mul_zero]
  have hHne : H ≠ 0 := right_ne_zero_of_mul (hH ▸ hne)
  have hW : weight d (surface c) ≤ t₀ - 1 :=
    weight_le_of_coeff _ _ fun j i a h => by have hh := (surface_support c h).2.2; omega
  rw [hH, weight_mul _ _ _ hi.ne_zero hHne] at hW
  have hQt : Bivariate.totalDegree (surface c) ≤ 119 := by
    apply Finset.sup_le
    intro j hj
    have hi' := leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj)
    exact (surface_support c (leadingCoeff_ne_zero.mpr hi')).2.1
  rw [hH, Bivariate.totalDegree_mul hi.ne_zero hHne] at hQt
  have hFt := Bivariate.coeff_totalDegree_le f
    (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero))
  have hY : (surface c).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i a
    simp only [coeff_zero]
    by_contra h
    exact hj.not_ge (surface_support c h).1
  rw [hH, natDegree_mul hi.ne_zero hHne, hb] at hY
  obtain ⟨v, hv⟩ := exists_coefficients_of_support (s := 115) (v := 1)
    (d := d) (t := t₀ - (w₄ + 1)) H (fun j i a h => by
      have hj : H.coeff j ≠ 0 := fun hz => h (by simp [hz])
      have hii : (H.coeff j).coeff i ≠ 0 := fun hz => h (by simp [hz])
      have hY' := le_natDegree_of_ne_zero hj
      have hi' := le_natDegree_of_ne_zero hii
      have hT := Bivariate.coeff_totalDegree_le H (mem_support_iff.mpr hj)
      have hC := coeff_weight_le d H h
      change w₄ < weight d f at hweight
      exact ⟨by omega, by omega, by omega⟩)
  exact hesc v (hH.trans (congrArg (fun B => f * B) hv.symm))

private theorem deriv_product_aux {E : Type*} [Field E] [Differential E] (a b : E) :
    (a * b)′ = a * b′ + b * a′ := by
  simpa only [smul_eq_mul] using Differential.deriv.leibniz a b

private theorem uniform_quartic_site_budget {E : Type*} [Field E] [Differential K[X]]
    (φ : K[X] →+* E) (hinj : Function.Injective φ) (F : K[X][X]) (hf : F.natDegree = 4)
    (hir : Irreducible (F.map φ)) (hnd : ¬ F.map φ ∣ (ScalarHessianLocalOrder.hessian F).map φ)
    (hD : ∀ q : K[X], (Differential.deriv q).natDegree ≤ q.natDegree) {d W : ℕ} (h4d : 4 * d ≤ W)
    (hwF : Polynomial.Bivariate.natWeightedDegree F 1 d ≤ W)
    (S : Finset K) (w : K → K[X]) (r : K → ℕ)
    (hr : ∀ a ∈ S, r a ≤ 4) (hπ : ∀ a ∈ S, Differential.deriv (Polynomial.X - C a : K[X]) = 0)
    (hl : ∀ a ∈ S, Differential.deriv (Differential.deriv (w a)) = 0)
    (hlocal : ∀ a ∈ S, ScalarHessianLocalOrder.HasOrder (Polynomial.X - C a) (r a) (F.taylor (w a))) :
    7 * (∑ a ∈ S, r a) ≤ 6 * S.card + (22 * W - 48 * d) := by
  obtain ⟨hH, hdeg⟩ := WeightedHessianResultant.quartic_resultant_bound hD F d W hf.le h4d hwF
  have hres := WeightedHessianResultant.padded_ne_zero φ hinj F (ScalarHessianLocalOrder.hessian F) 10 hH hir hnd
  rw [hf] at hres
  have hsum := ScalarHessianLocalOrder.quartic_hessian_site_sum F S w r hf hH hres hr hπ hl hlocal
  omega

private theorem uniform_quartic_received_budget
    (F : (RatFunc K)[X][X]) (hf : F.natDegree = 4)
    (hir : Irreducible (MovingCubicVanishingBranch.genericEquation F))
    (hnd : ¬ MovingCubicVanishingBranch.genericEquation F ∣
      MovingCubicVanishingBranch.genericEquation (CanonicalQuarticSiteOrder.scalarFieldHessian F))
    {d W : ℕ} (h4d : 4 * d ≤ W)
    (hwF : Polynomial.Bivariate.natWeightedDegree F 1 d ≤ W)
    (D : Finset K) (u v : K → K) :
    7 * (∑ a ∈ D, CanonicalQuarticSiteOrder.siteOrder F (RatFunc.C a)
        (C (RatFunc.C (u a) + RatFunc.X * RatFunc.C (v a)))) ≤
      6 * D.card + (22 * W - 48 * d) := by
  classical
  let _ : Differential K[X] := MovingCubicVanishingBranch.coordinateDifferential
  let _ : Differential (RatFunc K) := CanonicalQuarticSiteOrder.scalarFieldDifferential K
  let _ : Differential (RatFunc K)[X] := ImplicitDerivativeBidegree.coefficientDifferential
  have hC (a : K) : (RatFunc.C a)′ = 0 := by
    change (algebraMap K[X] (RatFunc K) (C a))′ = 0
    rw [GenericDifferentialFunctionField.fraction_deriv_algebraMap K[X] (RatFunc K)]
    change algebraMap K[X] (RatFunc K) (C a).derivative = 0
    simp
  have hZ : (RatFunc.X : RatFunc K)′ = 1 := by
    change (algebraMap K[X] (RatFunc K) Polynomial.X)′ = 1
    rw [GenericDifferentialFunctionField.fraction_deriv_algebraMap K[X] (RatFunc K)]
    change algebraMap K[X] (RatFunc K) (Polynomial.X : K[X]).derivative = 1
    simp
  let emb : K ↪ RatFunc K := ⟨RatFunc.C, RatFunc.C_injective⟩
  let recover (z : RatFunc K) := z.num.coeff 0
  let line (z : RatFunc K) : RatFunc K :=
    RatFunc.C (u (recover z)) + RatFunc.X * RatFunc.C (v (recover z))
  have hline (z : RatFunc K) : (line z)′ = RatFunc.C (v (recover z)) := by
    dsimp only [line]
    rw [map_add, hC, deriv_product_aux, hC, hZ]
    simp
  have hbound := uniform_quartic_site_budget (algebraMap _ (RatFunc (RatFunc K)))
    (RatFunc.algebraMap_injective _) F hf hir hnd
    ImplicitDerivativeBidegree.coefficientDifferential_degree h4d hwF
    (D.map emb) (fun z => C (line z))
    (fun z => CanonicalQuarticSiteOrder.siteOrder F z (C (line z)))
    (fun z _ => (CanonicalQuarticSiteOrder.siteOrder_le F z _).trans hf.le)
    (fun z hz => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
      change Differential.mapCoeffs (Polynomial.X - C (RatFunc.C a)) = 0
      simp [hC])
    (fun z _ => by
      change Differential.mapCoeffs (Differential.mapCoeffs (C (line z))) = 0
      simp only [Differential.mapCoeffs_C, hline, hC, map_zero])
    (fun z _ => CanonicalQuarticSiteOrder.order_at_site F z _)
  simpa [emb, line, recover] using hbound

private theorem uniform_quartic_auxiliary {k : ℕ} (hk : 2 ^ 26 ≤ k)
    (F : K[X][X][X]) (D : Finset K) (hn : D.card = 16 * k) (u v : K → K)
    (hscalar : ScalarValueBound F 34)
    (hprim : (mapPlane (algebraMap K[X] (RatFunc K)) F).IsPrimitive)
    (hfour : (mapPlane (algebraMap K[X] (RatFunc K)) F).natDegree = 4)
    (hir : Irreducible (MovingCubicVanishingBranch.genericEquation
      (mapPlane (algebraMap K[X] (RatFunc K)) F)))
    (hnd : ¬ MovingCubicVanishingBranch.genericEquation (mapPlane (algebraMap K[X] (RatFunc K)) F)
      ∣ MovingCubicVanishingBranch.genericEquation (CanonicalQuarticSiteOrder.scalarFieldHessian
        (mapPlane (algebraMap K[X] (RatFunc K)) F)))
    (hw : Polynomial.Bivariate.natWeightedDegree (mapPlane (algebraMap K[X] (RatFunc K)) F)
      1 (k - 1) ≤ 283 * (16 * k) / 1000) :
    ∃ P : K[X][X][X], P ≠ 0 ∧ P.natDegree ≤ 3 ∧ ScalarValueBound P 67108864 ∧
      ∀ (z : K) (q : K[X]) (H : Finset K), H ⊆ D → 16 * k / 3 - 1 ≤ H.card →
        q.natDegree ≤ k - 1 → (mapPlane (evalRingHom z) F).eval q = 0 →
        (∀ a ∈ H, q.eval a = u a + z * v a) → (mapPlane (evalRingHom z) P).eval q = 0 := by
  classical
  let d := k - 1
  let t₀ := 16 * k / 3 - 1
  let G := mapPlane (algebraMap K[X] (RatFunc K)) F
  let r (a : K) := receivedOrder F a (u a) (v a)
  have small (a : K) : r a ≤ 4 :=
    (CanonicalQuarticSiteOrder.siteOrder_le G _ _).trans hfour.le
  have fieldLine (a : K) : algebraMap K[X] (RatFunc K) (received (u a) (v a)) =
      RatFunc.C (u a) + RatFunc.X * RatFunc.C (v a) := by
    rw [received, map_add, map_mul]; rfl
  have Hsum : 7 * (∑ a ∈ D, r a) ≤ 6 * (16 * k) + (22 * (283 * (16 * k) / 1000) - 48 * d) := by
    have h := uniform_quartic_received_budget G hfour hir hnd (by omega) hw D u v
    rw [hn] at h
    simpa only [r, receivedOrder, fieldLine] using h
  let Win := Monomials 67108864 3 d (64 * t₀)
  let E := Win → K
  let surf : E →ₗ[K] K[X][X][X] := sectionMap
  have hpt (a : K) : 2080 * 67108865 ≤ ((64 - r a) * (64 - r a + 1) / 2) * 67108831 +
      64 * r a * 67108831 + 2080 * 34 := by
    have ha := small a
    interval_cases h' : r a <;> decide
  have hsumPt := Finset.sum_le_sum fun a (_ : a ∈ D) => hpt a
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hn] at hsumPt
  have hsumR : ∑ x ∈ D, 64 * r x * 67108831 = 64 * 67108831 * ∑ x ∈ D, r x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsumR] at hsumPt
  have hcardWin : Fintype.card Win =
      ∑ j ∈ Finset.range 4, (67108865 - j) * (64 * t₀ - j * d) := card_monomials_eq_sum 67108864 3 d (64 * t₀)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hcardWin
  have hcard : finrank K E = Fintype.card Win := Module.finrank_pi K
  have hstrict : D.card * (2080 * 67108865) <
      finrank K E + ∑ x ∈ D, ((64 - r x) * (64 - r x + 1) / 2) * 67108831 := by
    rw [hn, hcard, hcardWin]
    dsimp only [d, t₀] at *
    omega
  obtain ⟨e, he, hall⟩ := exists_section_outside (μ := 64) (s := 67108864) D u v F hprim hscalar
    (fun x _ => (small x).trans (by decide)) (by decide : 34 ≤ 67108864 + 1) surf
    (fun c => section_scalar_bound c (by decide)) ⊥ (by
      rw [finrank_bot, add_zero]
      exact hstrict)
  refine ⟨surf e, section_ne_zero e he, section_value_degree e, section_scalar_bound e (by decide), ?_⟩
  intro z q H hH ht hd hF ha
  exact hall z q H hH hF ha ((section_graph_degree e z q hd (by dsimp [t₀]; omega)).trans_le (by
    dsimp [t₀]; omega))

/-- Every irreducible quartic factor of a degree-`≤ 34` interpolant carries at most `268435546`
bad scalars uniformly for all `16 * k ≥ 2^30` and `276 < p`. -/
theorem uniform_quartic_label_cap [DecidableEq F] {k : ℕ} (hk : 2 ^ 26 ≤ k)
    (φ : F →+* K) {p : ℕ} [CharP K p] (hp : 276 < p) (dom : ι ↪ F) (δ : ℝ≥0)
    (u : Code.WordStack F (Fin 2) ι) (hn : Fintype.card ι = 16 * k)
    (ht : 16 * k / 3 - 1 ≤ ⌈(1 - δ) * (Fintype.card ι : ℝ≥0)⌉₊)
    (fam : BadScalarRichPointFamily dom k δ u)
    (Q f : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : f ∣ Q) (hi : Irreducible f) (hy : f.natDegree = 4)
    (htri : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34)
    (L : Finset F) (hL : L ⊆ fam.G)
    (hroot : ∀ z ∈ L, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    L.card ≤ 268435546 := by
  classical
  by_cases hlarge : 646 < L.card
  · have htotal := factor_triangle hQ hdiv htri
    have hw : weight (k - 1) f ≤ 283 * (16 * k) / 1000 := by
      apply uniform_quartic_weight hk φ (dom.trans ⟨φ, φ.injective⟩)
        (fun i => φ (u 0 i)) (fun i => φ (u 1 i)) hn f hi hy htotal L (fun z => (fam.q z).map φ)
        hlarge _ hroot
      intro z hz
      refine ⟨natDegree_map_le.trans (by have hh := fam.degree_lt z (hL hz); omega),
        fullAgreement dom (u 0) (u 1) z (fam.q z), ht.trans (fam.threshold_le z (hL hz)), ?_⟩
      intro i hi'
      have h := (mem_filter.mp hi').2
      simpa only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, eval_map_apply,
        map_add, map_mul] using congrArg φ h
    have hpos : 0 < f.natDegree := by omega
    have hj := local_generic f hi hpos
    have hin : Irreducible (permute f) := (MulEquiv.irreducible_iff permute).mpr hi
    have hf4 : (localPlane (permute f)).natDegree = 4 := by rw [local_degree, permute_degree, hy]
    by_cases hflat : MovingCubicVanishingBranch.genericEquation (localPlane (permute f)) ∣
        MovingCubicVanishingBranch.genericEquation (CanonicalQuarticSiteOrder.scalarFieldHessian
          (localPlane (permute f)))
    · have hc := ReverseHessianAffineSection.card_embedded_scalar_le_one
        ((RatFunc.C : K →+* RatFunc K).comp φ) (localPlane f) hj.2 hj.1
        (by rw [local_degree, hy]; decide) (by rw [local_degree, hy])
        (by rw [local_degree, hy]; omega) 34 (generic_flat_height f 34 htotal) hp
        (flat_of_not_proper f hi hpos hflat) L
        (fun z hz => ⟨_, flat_root f (φ z) ((fam.q z).map φ) (hroot z hz)⟩)
      omega
    · let φe : F ↪ K := ⟨φ, φ.injective⟩
      let domK : ι ↪ K := dom.trans φe
      let D := (Finset.univ : Finset ι).map domK
      let uK (i : Fin 2) : K → K := Function.extend domK (fun x => φ (u i x)) (fun _ => 0)
      let qK : K → K[X] := Function.extend φ (fun z => (fam.q z).map φ) (fun _ => 0)
      have hr := local_generic (permute f) hin (by rwa [permute_degree])
      obtain ⟨P, hP, hPy, hPs, hall⟩ := uniform_quartic_auxiliary hk (permute f) D
        (by simpa [D] using hn) (uK 0) (uK 1) (scalar_permute f 34 htotal) hr.1 hf4 hr.2 hflat
        ((coordinate_permute f (k - 1)).trans hw)
      have hc := common_section_cap (permute f) P hf4 (by decide : 3 < 4) hP hPy hr.2
        (scalar_permute f 34 htotal) hPs (L.map φe) qK (by
          intro z hz
          obtain ⟨w, hw', rfl⟩ := Finset.mem_map.mp hz
          have hq : qK (φe w) = (fam.q w).map φ := φ.injective.extend_apply _ _ _
          rw [hq]
          have hF : (mapPlane (evalRingHom (φe w)) (permute f)).eval ((fam.q w).map φ) = 0 :=
            (root_eq_permute f (φ w) _).trans (hroot w hw')
          refine ⟨hF, hall (φe w) ((fam.q w).map φ)
            ((fullAgreement dom (u 0) (u 1) w (fam.q w)).map domK)
            (Finset.map_subset_map.mpr (Finset.subset_univ _))
            (by rw [Finset.card_map]; exact ht.trans (fam.threshold_le w (hL hw')))
            (natDegree_map_le.trans (by have := fam.degree_lt w (hL hw'); omega)) hF ?_⟩
          intro x hx
          obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hx
          have ha := congrArg φ (Finset.mem_filter.mp hi').2
          change ((fam.q w).map φ).eval (φ (dom i)) = uK 0 (domK i) + φ w * uK 1 (domK i)
          rw [eval_map_apply,
            show uK 0 (domK i) = φ (u 0 i) from domK.injective.extend_apply _ _ _,
            show uK 1 (domK i) = φ (u 1 i) from domK.injective.extend_apply _ _ _]
          simpa only [map_add, map_mul] using ha)
      simpa only [Finset.card_map] using hc
  · omega

end Quartic

/-! ## Section 2: Uniform Cubic Weight Bound, Polar-GCD & Unrestricted Jet Exclusion -/

section Cubic

variable {K F I : Type} [Field K] [Field F] [Fintype I]

/-- Parametric cubic coordinate-weight bound `weight (k - 1) f ≤ 271 * (16 * k) / 1000`
for all `16 * k ≥ 2^30` and `t₀ = 16 * k / 3 - 1`. -/
theorem uniform_cubic_weight {k : ℕ} (hk : 2 ^ 26 ≤ k)
    (φ : F →+* K) (dom : I ↪ K) (u₀ u₁ : I → K)
    (hn : Fintype.card I = 16 * k) (f : Surface K) (hi : Irreducible f)
    (hb : f.natDegree = 3) (hf : WeightedSylvesterDegree.TotalDegreeLe f 34)
    (G : Finset F) (w : F → K[X]) (hlarge : 100663466 < G.card)
    (hfit : ∀ z ∈ G, (w z).natDegree ≤ k - 1 ∧ ∃ S : Finset I, 16 * k / 3 - 1 ≤ S.card ∧
      ∀ i ∈ S, (w z).eval (dom i) = u₀ i + φ z * u₁ i)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (w z) = 0) :
    weight (k - 1) f ≤ 271 * (16 * k) / 1000 := by
  classical
  let n := 16 * k
  let d := k - 1
  let t₀ := n / 3 - 1
  let w₃ := 271 * n / 1000
  by_contra! hweight
  have hsize : Fintype.card I * (33554432 + 1) +
      Fintype.card (Monomials 33554429 2 d (t₀ - (w₃ + 1))) <
      Fintype.card (Monomials 33554432 5 d t₀) := by
    rw [hn, card_monomials_eq_sum, card_monomials_eq_sum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    dsimp only [n, d, t₀, w₃] at *
    omega
  obtain ⟨c, hc, hesc⟩ := escapes dom u₀ u₁ f hsize
  have hdiv := divides_interpolation_kernel (s := 33554432) (v := 5) φ dom u₀ u₁ f hi
    (by omega) (by omega) hf G w hfit hroot (by simpa [hb] using hlarge) c hc
  obtain ⟨H, hH⟩ := hdiv
  have hne : surface c ≠ 0 := by
    intro hz
    apply hesc 0
    rw [hz]
    change 0 = f * surfaceLinear 0
    rw [map_zero, mul_zero]
  have hHne : H ≠ 0 := right_ne_zero_of_mul (hH ▸ hne)
  have hW : weight d (surface c) ≤ t₀ - 1 :=
    weight_le_of_coeff _ _ fun j i a h => by have hh := (surface_support c h).2.2; omega
  rw [hH, weight_mul _ _ _ hi.ne_zero hHne] at hW
  have hQt : Bivariate.totalDegree (surface c) ≤ 33554432 := by
    apply Finset.sup_le
    intro j hj
    have hi' := leadingCoeff_ne_zero.mpr (mem_support_iff.mp hj)
    exact (surface_support c (leadingCoeff_ne_zero.mpr hi')).2.1
  rw [hH, Bivariate.totalDegree_mul hi.ne_zero hHne] at hQt
  have hFt := Bivariate.coeff_totalDegree_le f
    (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hi.ne_zero))
  have hY : (surface c).natDegree ≤ 5 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i a
    simp only [coeff_zero]
    by_contra h
    exact hj.not_ge (surface_support c h).1
  rw [hH, natDegree_mul hi.ne_zero hHne, hb] at hY
  obtain ⟨v, hv⟩ := exists_coefficients_of_support (s := 33554429) (v := 2)
    (d := d) (t := t₀ - (w₃ + 1)) H (fun j i a h => by
      have hj : H.coeff j ≠ 0 := fun hz => h (by simp [hz])
      have hii : (H.coeff j).coeff i ≠ 0 := fun hz => h (by simp [hz])
      have hY' := le_natDegree_of_ne_zero hj
      have hi' := le_natDegree_of_ne_zero hii
      have hT := Bivariate.coeff_totalDegree_le H (mem_support_iff.mpr hj)
      have hC := coeff_weight_le d H h
      change w₃ < weight d f at hweight
      exact ⟨by omega, by omega, by omega⟩)
  exact hesc v (hH.trans (congrArg (fun B => f * B) hv.symm))

private theorem uniform_supported_gcd_inequality
    (F : K[X][X][X]) (c₁ c₂ : K) (d w : ℕ) (hd1 : 1 ≤ d) (hw : 3 * d ≤ w) (hd : F.natDegree ≤ 3)
    (hW : ∀ j, F.coeff j ≠ 0 → (F.coeff j).natDegree + d * j ≤ w)
    (hM : ∀ j, F.coeff j ≠ 0 → Bivariate.degreeX (F.coeff j) + j ≤ 34)
    (h₁ : IntegralOrdinaryPolars.polarResultant F (C c₁) ≠ 0)
    (h₂ : IntegralOrdinaryPolars.polarResultant F (C c₂) ≠ 0)
    (S : Finset K) (q : K → K[X])
    (hroot : ∀ z ∈ S, (F.map (mapRingHom (evalRingHom z))).eval (q z) = 0)
    (hdeg : ∀ z ∈ S, ((F.map (mapRingHom (evalRingHom z))).derivative.eval (q z)).natDegree = w - d) :
    let g := OrdinaryPolarGcdBudget.genericDegree
      (IntegralOrdinaryPolars.polarResultant F (C c₁))
      (IntegralOrdinaryPolars.polarResultant F (C c₂))
    S.card * (2 * (w - d) - g) ≤ 390 * (6 * w - 9 * d - 3 - g) := by
  dsimp only
  rw [show (390 : ℕ) = 195 * 2 by decide, mul_assoc, Nat.mul_comm 195 _]
  apply OrdinaryPolarCappedGcd.gcd_budget _ _ h₁ h₂ _ 195 _
    (IntegralOrdinaryPolars.coordinate_bound _ _ d w hd1 (by omega) hW)
    (IntegralOrdinaryPolars.coordinate_bound _ _ d w hd1 (by omega) hW)
    (IntegralOrdinaryPolars.scalar_bound _ _ 34 hM)
    (IntegralOrdinaryPolars.scalar_bound _ _ 34 hM) (by omega) S
    (fun z => (F.map (mapRingHom (evalRingHom z))).derivative.eval (q z))
  intro z hz
  have hdeg' := hdeg z hz
  have hn : (F.map (mapRingHom (evalRingHom z))).derivative.eval (q z) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg'
    omega
  exact ⟨hn, hdeg', IntegralOrdinaryPolars.section_square F c₁ z _ hd (hroot z hz) hn,
    IntegralOrdinaryPolars.section_square F c₂ z _ hd (hroot z hz) hn⟩

private theorem uniform_chart_inequality [Infinite K] (p₃ : (3 : K) ≠ 0)
    (f : K[X][X][X]) (hi : Irreducible f) (hd : f.natDegree = 3)
    (d w : ℕ) (hd1 : 1 ≤ d) (hw : 3 * d ≤ w)
    (hW : ∀ j, f.coeff j ≠ 0 → Bivariate.degreeX (f.coeff j) + d * j ≤ w)
    (hM : WeightedSylvesterDegree.TotalDegreeLe f 34)
    (G sites : Finset K) (q : K → K[X])
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C z)) (q z) = 0) :
    ∃ r ∉ sites,
      let F := chart r w d (orient f)
      ∀ c₁ c₂ : K, IntegralOrdinaryPolars.polarResultant F (C c₁) ≠ 0 →
        IntegralOrdinaryPolars.polarResultant F (C c₂) ≠ 0 →
        let g := OrdinaryPolarGcdBudget.genericDegree
          (IntegralOrdinaryPolars.polarResultant F (C c₁))
          (IntegralOrdinaryPolars.polarResultant F (C c₂))
        (G.card - 161) * (2 * (w - d) - g) ≤ 390 * (6 * w - 9 * d - 3 - g) := by
  classical
  let mult (z : K) := f.derivative.eval₂ (evalRingHom (C z)) (q z) = 0
  let S := G.filter (fun z => ¬ mult z)
  have hs : S ⊆ G := filter_subset _ _
  have cap := cubic_multiple_section_cap (RingHom.id K) f p₃ hi hd (by decide : 3 ≤ 34) hM G q hroot
  change (G.filter mult).card ≤ 5 * 34 - 9 at cap
  have hcount := card_filter_add_card_filter_not (s := G) mult
  change (G.filter mult).card + S.card = G.card at hcount
  have hn (j : ℕ) (h : (orient f).coeff j ≠ 0) : f.coeff j ≠ 0 := fun hz => h (by simp [orient, hz])
  have hw₀ (j : ℕ) (h : (orient f).coeff j ≠ 0) : ((orient f).coeff j).natDegree + d * j ≤ w := by
    rw [(orient_profile f j).1]; exact hW _ (hn _ h)
  have hm₀ (j : ℕ) (h : (orient f).coeff j ≠ 0) : Bivariate.degreeX ((orient f).coeff j) + j ≤ 34 := by
    rw [(orient_profile f j).2]; exact hM _ (hn _ h)
  have hdo : (orient f).natDegree ≤ 3 := natDegree_map_le.trans hd.le
  obtain ⟨r, hr, _, _, h⟩ := common_chart (RingHom.id K) (∅ : Finset K[X]) (by simp) (orient f)
    S sites q w d (by omega) hdo hw₀ (fun z hz => hq z (hs hz))
    (fun z hz => by rw [fiber_orient, eval_map]; exact hroot z (hs hz))
    (fun z hz => by rw [fiber_orient, derivative_map, eval_map]; exact (mem_filter.mp hz).2)
  refine ⟨r, hr, fun c₁ c₂ ha hb => ?_⟩
  apply le_trans (Nat.mul_le_mul_right _ (show G.card - 161 ≤ S.card by omega))
  exact uniform_supported_gcd_inequality _ c₁ c₂ d w hd1 hw ((chart_natDegree ..).le.trans hdo)
    (coordinate_weight r w d (orient f) hw₀) (scalar_weight r w d 34 (orient f) hm₀)
    ha hb S (fun z => _root_.ProximityGap.CommonSectionChart.change r d (q z))
    (fun z hz => (h z hz).1) (fun z hz => (h z hz).2.1)

local instance : Differential K[X] := MovingCubicVanishingBranch.coordinateDifferential
local instance : Differential (RatFunc K) := CanonicalQuarticSiteOrder.scalarFieldDifferential K
local instance : Differential (RatFunc K)[X] := ImplicitDerivativeBidegree.coefficientDifferential

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private theorem uniform_order_budget_of_defect [Infinite K]
    (C₀ : K[X][X][X]) (d w p defect : ℕ) [CharP (RatFunc K) p]
    (hd1 : 1 ≤ d) (hw : 3 * d ≤ w) (hp : 6 * w - 9 * d - 3 < p)
    (hW : ∀ j, C₀.coeff j ≠ 0 → (C₀.coeff j).natDegree + d * j ≤ w)
    (hf : (IntegralPolarDescent.generic C₀).natDegree = 3)
    (hprim : (IntegralPolarDescent.generic C₀).IsPrimitive)
    (h₂ : (2 : RatFunc K) ≠ 0) (h₃ : (3 : RatFunc K) ≠ 0)
    (hV : (IntegralPolarDescent.generic C₀).resultant (IntegralPolarDescent.generic C₀).derivative 3 3 ≠ 0)
    (hH : (IntegralPolarDescent.generic C₀).resultant
      (ScalarHessianLocalOrder.hessian (IntegralPolarDescent.generic C₀)) 3 7 ≠ 0)
    (hpolar : ∀ c₁ c₂ : K, IntegralOrdinaryPolars.polarResultant C₀ (C c₁) ≠ 0 →
      IntegralOrdinaryPolars.polarResultant C₀ (C c₂) ≠ 0 →
      2 * (w - d) ≤ OrdinaryPolarGcdBudget.genericDegree
        (IntegralOrdinaryPolars.polarResultant C₀ (C c₁))
        (IntegralOrdinaryPolars.polarResultant C₀ (C c₂)) + defect)
    (D : Finset (RatFunc K)) (l : RatFunc K → RatFunc K) (r : RatFunc K → ℕ)
    (hsite : ∀ α ∈ D, α′ = 0 ∧ (l α)′′ = 0 ∧ ∃ i, TruncatedJetMultipliers.Leader
      (ReceivedJetContact.shifted (IntegralPolarDescent.generic C₀) α (l α)) (r α) i) :
    3 * (∑ α ∈ D, r α) + 35 * d ≤ 2 * D.card + 16 * w + 2 * defect := by
  classical
  obtain ⟨c, _, hcr, hA, hAp⟩ := IntegralPolarDescent.bounded_first C₀ w d p hd1 (by omega)
    hW hp hf hprim h₂ h₃ hV ∅
  let m := algebraMap K[X] (RatFunc K)
  let A := (IntegralOrdinaryPolars.polarResultant C₀ (C c)).map m
  obtain ⟨b, _, hB, hbudget⟩ := CubicPolarDescent.cubic_site_budget
    (algebraMap K (RatFunc K)) p h₂ h₃ (IntegralPolarDescent.generic C₀) hf hprim hV hH A hA hAp {c}
    D l r hsite
  let B := (IntegralPolarDescent.generic C₀).resultant (GenericProjectivePolarGcd.polar
    (ReceivedPolarContacts.dx (IntegralPolarDescent.generic C₀))
    (IntegralPolarDescent.generic C₀).derivative (algebraMap K (RatFunc K) b)) 3 3
  change B ≠ 0 at hB
  have hBmap : (IntegralOrdinaryPolars.polarResultant C₀ (C b)).map m = B :=
    IntegralPolarDescent.resultant_eq C₀ b
  have hb : IntegralOrdinaryPolars.polarResultant C₀ (C b) ≠ 0 :=
    fun hz => hB (hBmap.symm.trans (by rw [hz, Polynomial.map_zero]))
  have hdg₀ := hpolar c b hcr hb
  have hgcd : OrdinaryPolarGcdBudget.genericDegree (IntegralOrdinaryPolars.polarResultant C₀ (C c))
      (IntegralOrdinaryPolars.polarResultant C₀ (C b)) = (GCDMonoid.gcd A B).natDegree :=
    (IntegralPolarDescent.genericDegree_eq _ _).trans
      (congrArg (fun t : (RatFunc K)[X] => (GCDMonoid.gcd A t).natDegree) hBmap)
  have hdg := hdg₀.trans_eq (congrArg (fun q : ℕ => q + defect) hgcd)
  have hg : Bivariate.natWeightedDegree (IntegralPolarDescent.generic C₀) 1 d ≤ w := by
    apply Finset.sup_le
    intro j hj
    have hnj := mem_support_iff.mp hj
    change ((C₀.map (mapRingHom m)).coeff j) ≠ 0 at hnj
    rw [coeff_map] at hnj
    have hn : C₀.coeff j ≠ 0 := fun hz => hnj (by rw [hz, map_zero])
    change 1 * ((C₀.map (mapRingHom m)).coeff j).natDegree + d * j ≤ w
    rw [one_mul, coeff_map, coe_mapRingHom]
    exact (Nat.add_le_add_right natDegree_map_le _).trans (hW j hn)
  have hweight := CubicPolarSiteBudget.weighted_degree_budget (IntegralPolarDescent.generic C₀) hf d w
    hw hg
  dsimp only [B] at hdg
  clear * - hbudget hweight hdg hw
  omega

/-- Parametric cubic received-order budget with defect `202` for every `16 * k ≥ 2^30`,
`p > 2 * (16 * k)`, and population `≥ 5 * (16 * k) / 4 - 34`. -/
theorem uniform_cubic_received_budget [Infinite K] [DecidableEq F] {k : ℕ} (hk : 2 ^ 26 ≤ k)
    {dom : I ↪ F} {δ : ℝ≥0} {u : Code.WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u) (φ : F →+* K) (p : ℕ) [CharP K p]
    (hp : 2 * (16 * k) < p) (hn : Fintype.card I = 16 * k)
    (f : K[X][X][X]) (hi : Irreducible f) (hy : f.natDegree = 3)
    (hw : weight (k - 1) f ≤ 271 * (16 * k) / 1000)
    (ht : WeightedSylvesterDegree.TotalDegreeLe f 34) (hproper : Proper f)
    (M : Finset F) (hMsub : M ⊆ fam.G)
    (hMroot : ∀ z ∈ M, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0)
    (hpop : 5 * (16 * k) / 4 - 34 ≤ M.card) :
    3 * totalOrder φ dom u f + 35 * (k - 1) ≤ 2 * Fintype.card I + 16 * weight (k - 1) f + 404 := by
  classical
  let pmap : K →+* RatFunc K := RatFunc.C
  let _ : CharP (RatFunc K) p := charP_of_injective_ringHom pmap.injective p
  have sm (j : ℕ) (hj : 0 < j) (hj' : j < p) : (j : K) ≠ 0 := fun h =>
    hj'.not_ge (Nat.le_of_dvd hj ((CharP.cast_eq_zero_iff K p j).mp h))
  have h₃ : (3 : K) ≠ 0 := sm 3 (by decide) (by omega)
  have h₂ : (2 : K) ≠ 0 := sm 2 (by decide) (by omega)
  have h₂' : (2 : RatFunc K) ≠ 0 := by simpa only [map_ofNat, map_zero] using pmap.injective.ne h₂
  have h₃' : (3 : RatFunc K) ≠ 0 := by simpa only [map_ofNat, map_zero] using pmap.injective.ne h₃
  let d := k - 1
  let w := weight d f
  obtain ⟨hprof, _⟩ := PrimitiveIntegralSectionChart.weight_profile f hi.ne_zero d
  have hraw0 (j : ℕ) (hj : f.coeff j ≠ 0) : (orient f).coeff j ≠ 0 := by
    change (permute f).coeff j ≠ 0
    rw [permute_coeff]
    simpa only [map_zero] using Bivariate.swap.injective.ne hj
  have hraw (j : ℕ) (hj : f.coeff j ≠ 0) : Bivariate.degreeX (f.coeff j) + d * j ≤ w := by
    rw [← (orient_profile f j).1]; exact hprof j (hraw0 j hj)
  have hlow : 3 * d ≤ w := by
    have top : f.coeff 3 ≠ 0 := hy ▸ leadingCoeff_ne_zero.mpr hi.ne_zero
    have := hprof 3 (hraw0 3 top)
    omega
  let e : F ↪ K := ⟨φ, φ.injective⟩
  let dom' : I ↪ K := dom.trans e
  let sites := Finset.univ.map dom'
  let G := M.map e
  let q := Function.extend e (fun z => (fam.q z).map φ) (fun _ => 0)
  have hq (z : F) : q (e z) = (fam.q z).map φ := e.injective.extend_apply _ _ _
  obtain ⟨a, ha, hg⟩ := uniform_chart_inequality h₃ f hi hy d w (by dsimp [d]; omega) hlow
    hraw ht G sites q
    (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
      rw [hq]
      exact natDegree_map_le.trans (by have := fam.degree_lt z' (hMsub hz'); omega))
    (fun z hz => by
      obtain ⟨z', hz', rfl⟩ := mem_map.mp hz
      rw [hq]
      exact hMroot z' hz')
  let C₀ := chart a w d (orient f)
  have hprim := PrimitiveIntegralSectionChart.primitive_of_original f hi (by omega) a d
  obtain ⟨hval, hhes⟩ := SecondPrimeCubicExact.chart_resultants f hi hy h₃ hproper a d
  obtain ⟨D, l, r, hD, hs, hsite⟩ := ReceivedOrderChartFamily.received_sites f hy.le w d
    hlow (by dsimp [d]; omega) hraw a dom' (fun i => φ (u 0 i)) (fun i => φ (u 1 i))
    (fun i h => ha (h ▸ Finset.mem_map_of_mem dom' (Finset.mem_univ i))) hprim
  have hbound := uniform_order_budget_of_defect C₀ d w p 202 (by dsimp [d]; omega) hlow
    (by dsimp [w, d]; omega)
    (coordinate_weight a w d (orient f) hprof)
    (OriginalCubicResultants.chart_bounds f hy d a).1 hprim h₂' h₃' hval hhes
    (fun c₁ c₂ h₁ h₂ => by
      have H := hg c₁ c₂ h₁ h₂
      rw [Finset.card_map] at H
      have hmin : 20 * k - 195 ≤ M.card - 161 := by omega
      have H' := (Nat.mul_le_mul_right _ hmin).trans H
      have hw' : w ≤ 271 * (16 * k) / 1000 := hw
      set g := OrdinaryPolarGcdBudget.genericDegree
        (IntegralOrdinaryPolars.polarResultant C₀ (C c₁))
        (IntegralOrdinaryPolars.polarResultant C₀ (C c₂))
      by_contra hbad
      have h203 : 203 ≤ 2 * (w - d) - g := by omega
      have hlhs : (20 * k - 195) * (2 * (w - d) - g) =
          (20 * k - 585) * (2 * (w - d) - g) + 390 * (2 * (w - d) - g) := by
        rw [← Nat.add_mul]
        exact congrArg (· * (2 * (w - d) - g)) (by omega)
      have hrhs : 390 * (6 * w - 9 * d - 3 - g) =
          390 * (4 * w - 7 * d - 3) + 390 * (2 * (w - d) - g) := by
        have : 6 * w - 9 * d - 3 - g = (4 * w - 7 * d - 3) + (2 * (w - d) - g) := by omega
        rw [this, Nat.mul_add]
      have hsub : (20 * k - 585) * (2 * (w - d) - g) ≤ 390 * (4 * w - 7 * d - 3) := by
        rw [hlhs, hrhs] at H'; omega
      have hlow2 : (20 * k - 585) * 203 ≤ (20 * k - 585) * (2 * (w - d) - g) :=
        Nat.mul_le_mul_left _ h203
      dsimp only [d] at hw' hsub hlow2
      omega)
    D l r hsite
  change totalOrder φ dom u f ≤ ∑ α ∈ D, r α at hs
  rw [hD] at hbound
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hs) _).trans hbound

/-- Uniform quadratic concavity certificate for the unrestricted cubic jet surplus
(`μ = 32, m = 171, s = 400_000_000, defect = 202`) across all `k ≥ 2^26` and `w ∈ [3d, 271n/1000]`. -/
private theorem uniform_jet_surplus (k w r t₀ : ℤ) (hk : 2 ^ 26 ≤ k)
    (htl : 16 * k - 5 ≤ 3 * t₀) (htu : 3 * t₀ ≤ 16 * k - 3)
    (hl : 3 * (k - 1) ≤ w) (hu : 1000 * w ≤ 271 * (16 * k))
    (hr : 3 * r ≤ 2 * (16 * k) + 16 * w - 35 * (k - 1) + 404) :
    2 * (k - 1) * (170 * slots (32 * t₀) (k - 1) 171 +
        (400000001 - 34) * (31 * r + 16 * k) + 34 * (16 * k) * 528) <
      400000001 * (2 * (32 * t₀) * w - w ^ 2) := by
  have hslot := twice_slots (32 * t₀) (k - 1) 171
  have h170 : 170 * slots (32 * t₀) (k - 1) 171 = 85 * (171 * (2 * (32 * t₀) - (k - 1) * 170)) := by
    norm_num at hslot; linarith
  rw [h170]
  have hd_pos : (0 : ℤ) < k - 1 := by omega
  have hw_lo : 3000 * (k - 1) ≤ 1000 * w := by omega
  let W : ℤ := 1000 * w
  let Wlo : ℤ := 3000 * (k - 1)
  let Whi : ℤ := 271 * (16 * k)
  let span : ℤ := Whi - Wlo
  have hspan : 0 < span := by dsimp [span, Whi, Wlo]; omega
  -- Define exact integer polynomial polyQ(y) = 3 * 10^6 * (RHS - LHS_upper) evaluated at 3*t₀ = 16*k - 5
  let polyQ (y : ℤ) : ℤ :=
    3 * 400000001 * (2 * 32 * (16 * k - 5) * 1000 * y - 3 * y ^ 2) -
    2 * (k - 1) * (3 * 85 * 171 * (2 * 32 * (16 * k - 5) - 3 * (k - 1) * 170) * 1000000 +
      3 * 399999967 * (31 * (2 * (16 * k) * 1000 + 16 * y - 35 * (k - 1) * 1000 + 404000) +
        3 * (16 * k) * 1000) * 1000 +
      3 * 3 * 34 * (16 * k) * 528 * 1000000)
  have hQlo : 0 < polyQ Wlo := by
    have hu : (0 : ℤ) ≤ k - 2 ^ 26 := by omega
    have hid : polyQ Wlo =
        190750298733000000 * (k - 2 ^ 26) ^ 2 +
        25602041310500067150000000 * (k - 2 ^ 26) +
        859060934134011393104008773000000 := by
      dsimp only [polyQ, Wlo]; ring
    rw [hid]; positivity
  have hQhi : 0 < polyQ Whi := by
    have hu : (0 : ℤ) ≤ k - 2 ^ 26 := by omega
    have hid : polyQ Whi =
        206769608354871936 * (k - 2 ^ 26) ^ 2 +
        27752117779826828696433408 * (k - 2 ^ 26) +
        931205566659868604734707675728256 := by
      dsimp only [polyQ, Whi]; ring
    rw [hid]; positivity
  have hconc : span * polyQ W =
      9 * 400000001 * span * (W - Wlo) * (Whi - W) + (Whi - W) * polyQ Wlo + (W - Wlo) * polyQ Whi := by
    dsimp only [polyQ, span, Whi, Wlo]; ring
  have hQW_pos : 0 < polyQ W := by
    have h1 : 0 ≤ 9 * 400000001 * span * (W - Wlo) * (Whi - W) := by
      have : 0 ≤ W - Wlo := by dsimp [W, Wlo]; omega
      have : 0 ≤ Whi - W := by dsimp [W, Whi]; omega
      positivity
    have h2 : 0 ≤ (Whi - W) * polyQ Wlo := mul_nonneg (by dsimp [W, Whi]; omega) hQlo.le
    have h3 : 0 ≤ (W - Wlo) * polyQ Whi := mul_nonneg (by dsimp [W, Wlo]; omega) hQhi.le
    have hsum_pos : 0 < (Whi - W) * polyQ Wlo + (W - Wlo) * polyQ Whi := by
      by_cases hmid : W = Wlo
      · rw [hmid, sub_self, zero_mul, add_zero]
        exact mul_pos (by dsimp [Wlo, Whi]; omega) hQlo
      · have : 0 < W - Wlo := by dsimp [W, Wlo] at *; omega
        have := mul_pos this hQhi
        linarith
    have hprod : 0 < span * polyQ W := by linarith
    nlinarith only [hprod, hspan]
  have hmono_t : 0 ≤ (3 * t₀ - (16 * k - 5)) *
      (3 * 400000001 * 2 * 32 * 1000 * W - 2 * (k - 1) * 3 * 85 * 171 * 2 * 32 * 1000000) := by
    apply mul_nonneg (by omega)
    dsimp [W]; omega
  have hmono_r : 0 ≤ 2 * (k - 1) * 3 * 399999967 * 31 * 1000000 *
      (2 * (16 * k) + 16 * w - 35 * (k - 1) + 404 - 3 * r) := by
    have : 0 ≤ 2 * (16 * k) + 16 * w - 35 * (k - 1) + 404 - 3 * r := by omega
    positivity
  have hdiff : 9 * 1000000 * (400000001 * (2 * (32 * t₀) * w - w ^ 2) -
        2 * (k - 1) * (85 * (171 * (2 * (32 * t₀) - (k - 1) * 170)) +
          (400000001 - 34) * (31 * r + 16 * k) + 34 * (16 * k) * 528)) =
      polyQ W + (3 * t₀ - (16 * k - 5)) *
        (3 * 400000001 * 2 * 32 * 1000 * W - 2 * (k - 1) * 3 * 85 * 171 * 2 * 32 * 1000000) +
      2 * (k - 1) * 3 * 399999967 * 31 * 1000000 *
        (2 * (16 * k) + 16 * w - 35 * (k - 1) + 404 - 3 * r) := by
    dsimp only [polyQ, W]; ring
  linarith

private theorem uniform_strict_count {k : ℕ} (hk : 2 ^ 26 ≤ k) (r : I → ℕ) (w : ℕ)
    (hn : Fintype.card I = 16 * k) (hr : ∀ i, r i ≤ 3)
    (hl : 3 * (k - 1) ≤ w) (hu : w ≤ 271 * (16 * k) / 1000)
    (hR : 3 * (∑ i, (r i : ℤ)) ≤ 2 * (16 * k : ℤ) + 16 * (w : ℤ) - 35 * ((k - 1 : ℕ) : ℤ) + 404) :
    let d := k - 1
    let T := 32 * (16 * k / 3 - 1)
    let qR := (T - w - 1) / d + 1
    Fintype.card I * (528 * 400000001) + Fintype.card (Monomials 400000000 (qR - 1) d (T - w)) <
      Fintype.card (Monomials 400000000 170 d T) +
        ∑ i, ((32 - r i) * (32 - r i + 1) / 2) * 399999967 := by
  dsimp only
  let d := k - 1
  let t₀ := 16 * k / 3 - 1
  let T := 32 * t₀
  let qR := (T - w - 1) / d + 1
  let R := ∑ i, r i
  have hd_pos : 0 < d := by dsimp [d]; omega
  have hTw : w < T := by dsimp [T, t₀]; omega
  have hqR_pos : 0 < qR := Nat.succ_pos _
  have hqR_lo : (qR - 1) * d ≤ T - w := by
    dsimp [qR]
    have h := Nat.div_mul_le_self (T - w - 1) d
    omega
  have hqR_hi : T - w ≤ qR * d := by
    dsimp [qR]
    have h := Nat.lt_mul_div_succ (T - w - 1) hd_pos
    rw [Nat.mul_comm] at h
    omega
  have h170_lo : 170 * d ≤ T := by dsimp [d, T, t₀]; omega
  have h171_hi : T ≤ 171 * d := by dsimp [d, T, t₀]; omega
  have hsum : (R : ℤ) = ∑ i, (r i : ℤ) := Nat.cast_sum ..
  have hinc := uniform_jet_surplus (k : ℤ) (w : ℤ) (R : ℤ) (t₀ : ℤ) (by exact_mod_cast hk)
    (by dsimp [t₀]; omega) (by dsimp [t₀]; omega)
    (by omega) (by omega)
    (by
      rw [hsum]
      have hk1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rwa [hk1] at hR)
  have slots2 := slot_difference_lower (T : ℤ) (w : ℤ) (d : ℤ) 171 qR
    (by omega) (by dsimp [d] at *; omega)
    (by omega) (by omega)
    (by
      have h1 : 1 ≤ qR := by omega
      simpa only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub hTw.le, Nat.cast_one] using
        (Nat.cast_le.mpr hqR_lo : (((qR - 1) * d : ℕ) : ℤ) ≤ ((T - w : ℕ) : ℤ)))
    (by
      simpa only [Nat.cast_mul, Nat.cast_sub hTw.le] using
        (Nat.cast_le.mpr hqR_hi : ((T - w : ℕ) : ℤ) ≤ ((qR * d : ℕ) : ℤ)))
  have slotsQ : (∑ j ∈ Finset.range qR, ((T - w - j * d : ℕ) : ℤ)) =
      slots ((T : ℤ) - (w : ℤ)) (d : ℤ) qR := by
    rw [← Nat.cast_sum, cast_nslots _ _ _ hqR_lo, Nat.cast_sub hTw.le]
  have slotsS : (∑ j ∈ Finset.range 171, ((T - j * d : ℕ) : ℤ)) = slots (T : ℤ) (d : ℤ) 171 := by
    rw [← Nat.cast_sum]; exact cast_nslots _ _ _ h170_lo
  have hcost : 400000001 * (∑ j ∈ Finset.range qR, (T - w - j * d)) +
      399999967 * (31 * R + 16 * k) + 34 * (16 * k) * 528 <
      (400000001 - 170) * (∑ j ∈ Finset.range 171, (T - j * d)) := by
    zify
    rw [slotsQ, slotsS]
    have hdZ : (d : ℤ) = (k : ℤ) - 1 := by dsimp [d]; omega
    have hTZ : (T : ℤ) = 32 * (t₀ : ℤ) := rfl
    have hmulPos : (0 : ℤ) < 2 * ((k : ℤ) - 1) := by omega
    rw [hdZ, hTZ] at slots2 ⊢
    nlinarith only [hinc, mul_le_mul_of_nonneg_left slots2 (by decide : (0 : ℤ) ≤ 400000001), hmulPos]
  have low : (400000000 + 1 - 170) * (∑ j ∈ Finset.range 171, (T - j * d)) ≤
      Fintype.card (Monomials 400000000 170 d T) := nslots_lower_card 400000000 170 d T
  have up : Fintype.card (Monomials 400000000 (qR - 1) d (T - w)) ≤
      (400000000 + 1) * (∑ j ∈ Finset.range qR, (T - w - j * d)) := by
    have h := nslots_upper_card 400000000 (qR - 1) d (T - w)
    rwa [show Finset.range (qR - 1 + 1) = Finset.range qR from congrArg Finset.range (by omega)] at h
  have hb (i : I) : 528 * 400000001 ≤ ((32 - r i) * (32 - r i + 1) / 2) * 399999967 +
      399999967 * (31 * r i + 1) + 34 * 528 := by
    have hh := hr i
    interval_cases h' : r i <;> decide
  have hrow := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => hb i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum, hn] at hrow
  change 16 * k * (528 * 400000001) ≤
    (∑ i, ((32 - r i) * (32 - r i + 1) / 2) * 399999967) +
      399999967 * (31 * R + 16 * k * 1) + 16 * k * (34 * 528) at hrow
  rw [hn]
  change 16 * k * (528 * 400000001) + Fintype.card (Monomials 400000000 (qR - 1) d (T - w)) <
    Fintype.card (Monomials 400000000 170 d T) + ∑ i, ((32 - r i) * (32 - r i + 1) / 2) * 399999967
  omega

set_option maxRecDepth 8192 in
/-- Every irreducible cubic factor of a degree-`≤ 34` interpolant carries `< 5 * (16 * k) / 4 - 34`
bad scalars uniformly for all `16 * k ≥ 2^30` and `p > 2 * (16 * k)`. -/
theorem uniform_cubic_label_cap [Infinite K] [DecidableEq F] {k : ℕ} (hk : 2 ^ 26 ≤ k)
    (φ : F →+* K) {p : ℕ} [CharP K p] (hp : 2 * (16 * k) < p)
    (dom : I ↪ F) (δ : ℝ≥0) (u : Code.WordStack F (Fin 2) I)
    (hn : Fintype.card I = 16 * k)
    (ht : 16 * k / 3 - 1 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (fam : BadScalarRichPointFamily dom k δ u)
    (Q f : K[X][X][X]) (hQ : Q ≠ 0) (hi : Irreducible f) (hd : f ∣ Q) (hf : f.natDegree = 3)
    (hs : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34)
    (G : Finset F) (hGsub : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    G.card < 5 * (16 * k) / 4 - 34 := by
  classical
  by_contra! hlarge
  have htotal := factor_triangle hQ hd hs
  let d := k - 1
  let t₀ := 16 * k / 3 - 1
  let T := 32 * t₀
  have hfit (z : F) (hz : z ∈ G) : ((fam.q z).map φ).natDegree ≤ d ∧
      ∃ S : Finset I, t₀ ≤ S.card ∧
        ∀ i ∈ S, ((fam.q z).map φ).eval (φ (dom i)) = φ (u 0 i) + φ z * φ (u 1 i) := by
    refine ⟨natDegree_map_le.trans (by have := fam.degree_lt z (hGsub hz); dsimp [d]; omega),
      fullAgreement dom (u 0) (u 1) z (fam.q z), ht.trans (fam.threshold_le z (hGsub hz)), ?_⟩
    intro i hi'
    rw [eval_map_apply]
    simpa only [map_add, map_mul] using congrArg φ (Finset.mem_filter.mp hi').2
  have hw : weight d f ≤ 271 * (16 * k) / 1000 :=
    uniform_cubic_weight hk φ (dom.trans ⟨φ, φ.injective⟩)
      (fun i => φ (u 0 i)) (fun i => φ (u 1 i)) hn f hi hf htotal G
      (fun z => (fam.q z).map φ) (by omega) hfit hroot
  by_cases hproper : Proper f
  · have hRnat := uniform_cubic_received_budget hk fam φ p hp hn f hi hf hw htotal hproper
      G hGsub hroot hlarge
    rw [hn] at hRnat
    let w := weight d f
    have hlow : 3 * d ≤ w := by
      have hnF : f ≠ 0 := hi.ne_zero
      have ha : f.coeff 3 ≠ 0 := hf ▸ leadingCoeff_ne_zero.mpr hnF
      let a := f.coeff 3
      let b := a.coeff a.natDegree
      have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr ha
      have h := coeff_weight_le d f (j := 3) (i := a.natDegree) (a := b.natDegree)
        (leadingCoeff_ne_zero.mpr hb)
      dsimp [w]; omega
    let dk : I ↪ K := dom.trans ⟨φ, φ.injective⟩
    let r (i : I) := originalOrder f (dk i) (φ (u 0 i)) (φ (u 1 i))
    have hRint : 3 * (∑ i, (r i : ℤ)) ≤
        2 * (16 * k : ℤ) + 16 * (w : ℤ) - 35 * (d : ℤ) + 404 := by
      have hsum : (∑ i, (r i : ℤ)) = ((totalOrder φ dom u f : ℕ) : ℤ) := (Nat.cast_sum ..).symm
      rw [hsum]; dsimp only [w, d] at hRnat ⊢; omega
    let qR := (T - w - 1) / d + 1
    let U := multiples (s := 400000000) (b := 170) (d := d) (t := T) f
    let V := Monomials 400000000 170 d T → K
    let L : V →ₗ[K] K[X][X][X] := sectionMap
    let D := (Finset.univ : Finset I).map dk
    let uK := Function.extend dk (fun i => φ (u 0 i)) (fun _ => 0)
    let vK := Function.extend dk (fun i => φ (u 1 i)) (fun _ => 0)
    have huK (i : I) : uK (dk i) = φ (u 0 i) := dk.injective.extend_apply _ _ _
    have hvK (i : I) : vK (dk i) = φ (u 1 i) := dk.injective.extend_apply _ _ _
    have hy : (localPlane (permute f)).natDegree = 3 := by rw [local_degree, permute_degree, hf]
    have hprim := (local_generic (permute f) ((MulEquiv.irreducible_iff permute).mpr hi)
      (by rw [permute_degree, hf]; decide)).1
    have hr (i : I) : r i ≤ 3 := (CanonicalQuarticSiteOrder.siteOrder_le _ _ _).trans hy.le
    have hqR_hi : T - w ≤ qR * d := by
      dsimp [qR]
      have h := Nat.lt_mul_div_succ (T - w - 1) (show 0 < d by dsimp [d]; omega)
      rw [Nat.mul_comm] at h
      omega
    have hU : finrank K U ≤ Fintype.card (Monomials 400000000 (qR - 1) d (T - w)) :=
      finite_quotient_window f hi.ne_zero (by dsimp [T, t₀]; omega) qR hqR_hi (Nat.succ_pos _)
    have hcount := uniform_strict_count hk r w hn hr hlow hw hRint
    let cost (x : K) := let m := receivedOrder (permute f) x (uK x) (vK x)
      ((32 - m) * (32 - m + 1) / 2) * 399999967
    have hsD : ∑ x ∈ D, cost x = ∑ i, ((32 - r i) * (32 - r i + 1) / 2) * 399999967 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [cost, r, originalOrder]
      rw [huK i, hvK i]
    have hdU := Nat.add_le_add_left hU (Fintype.card I * (528 * 400000001))
    have hbefore := hdU.trans_lt hcount
    have hV : finrank K V = Fintype.card (Monomials 400000000 170 d T) := Module.finrank_pi K
    obtain ⟨c, hc, hsOut⟩ := exists_section_outside (μ := 32) (s := 400000000) D uK vK (permute f)
      hprim (scalar_permute f 34 htotal)
      (fun x hx => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        rw [huK, hvK]
        exact (hr i).trans (by decide))
      (by decide) L (fun c => section_scalar_bound c (by decide)) U (by
        change D.card * (528 * 400000001) + finrank K U < finrank K V + ∑ x ∈ D, cost x
        rw [hsD, hV, Finset.card_map, Finset.card_univ]
        exact hbefore)
    have hnd : ¬ f ∣ surface c := fun hd' => hc ((mem_multiples f c).mpr hd')
    have hnC : c ≠ 0 := fun h => hc (h ▸ U.zero_mem)
    have hC := surface_ne_zero hnC
    have hsh := factor_triangle hC (dvd_refl (surface c)) (fun j i a hn' => (surface_support c hn').2.1)
    have hval : (surface c).natDegree ≤ 170 := by
      rw [← permute_section c, permute_degree]
      exact section_value_degree c
    apply hnd
    apply divides_of_many_sections φ f (surface c) hi (by omega) htotal hsh G (fun z => (fam.q z).map φ)
    · intro z hz
      refine ⟨hroot z hz, ?_⟩
      obtain ⟨hdegz, H, hH, ha⟩ := hfit z hz
      have hzero := hsOut (φ z) ((fam.q z).map φ) (H.map dk)
        (Finset.map_subset_map.mpr (Finset.subset_univ _))
        ((root_eq_permute f (φ z) _).trans (hroot z hz))
        (fun x hx => by
          obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hx
          change ((fam.q z).map φ).eval (φ (dom i)) = uK (dk i) + φ z * vK (dk i)
          simpa only [huK, hvK] using ha i hi')
        (by
          rw [Finset.card_map]
          exact (section_graph_degree c (φ z) ((fam.q z).map φ) hdegz (by dsimp [T, t₀]; omega)).trans_le
            (by dsimp [T]; omega))
      rw [← root_eq_permute]
      have hperm : permute (surface c) = sectionMap c := by
        rw [← permute_section]
        apply Polynomial.ext; intro j
        rw [permute_coeff, permute_coeff, Bivariate.swap_swap_apply]
      -- Transport the known root along the section identity without reducing
      -- the large monomial index type while searching the local hypotheses.
      exact (congrArg (fun g => (mapPlane (evalRingHom (φ z)) g).eval ((fam.q z).map φ))
        hperm).trans hzero
    · rw [hf]; omega
  · have hflat := Classical.not_not.mp hproper
    have he := local_generic f hi (by omega)
    have hh := ReverseHessianAffineSection.card_embedded_scalar_le_one
      ((RatFunc.C : K →+* RatFunc K).comp φ) (localPlane f) he.2 he.1
      (by rw [local_degree, hf]; decide) (by rw [local_degree, hf]; decide)
      (by rw [local_degree, hf]; omega) 34 (generic_flat_height f 34 htotal)
      (by omega : 276 < p) (flat_of_not_proper f hi (by omega) hflat) G
      (fun z hz => ⟨_, flat_root f (φ z) ((fam.q z).map φ) (hroot z hz)⟩)
    omega

end Cubic

/-! ## Section 3: Uniform Linear Extraction & Quadratic Cap -/

section LinearQuadratic

variable {I F K : Type} [Fintype I] [Nonempty I] [DecidableEq I]
variable [Field F] [Fintype F] [DecidableEq F] [Field K]

/-- Uniform secant extraction (`185` labels -> `≥ 35` on one base-field secant) for every
`16 * k ≥ 2^30` and `t ≥ 16 * k / 3 - 1`. -/
theorem uniform_secant_extraction {k : ℕ} (hk : 2 ^ 26 ≤ k)
    {dom : I ↪ F} {δ : ℝ≥0} {u : Code.WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u)
    (hn : Fintype.card I = 16 * k)
    (ht : 16 * k / 3 - 1 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊) :
    SecondPrimeLinearFactor.SecantExtraction fam 185 := by
  intro M hM hcard U hoff hon
  obtain ⟨hU, W, hWM, hW, htr⟩ := TerminalLinearComponent.triple_incidence_bounds
    M (fun z => fullAgreement dom (u 0) (u 1) z (fam.q z)) U 151 33 (16 * k / 3 - 1)
    (by decide) hcard (fun z hz => ht.trans (fam.threshold_le z (hM hz))) hoff hon
  have htr' : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      k - 1 < (fullAgreement dom (u 0) (u 1) a (fam.q a) ∩
        fullAgreement dom (u 0) (u 1) b (fam.q b) ∩
        fullAgreement dom (u 0) (u 1) c (fam.q c)).card := by
    intro a ha b hb c hc
    have h := htr a ha b hb c hc
    rw [hn] at hU
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < W.card by omega)
  refine ⟨secantParameter fam a b,
    secantParameter_mem_lineParameters fam (hM (hWM ha)) (hM (hWM hb)) hab, ?_⟩
  have hWsub : W ⊆ M ∩ pointsOn fam (secantParameter fam a b) := by
    intro c hc
    refine Finset.mem_inter.mpr ⟨hWM hc, ?_⟩
    by_cases hac : a = c
    · subst c; exact first_point_mem_pointsOn_secant fam (hM (hWM ha))
    · refine (mem_pointsOn_iff fam _ c).mpr ⟨hM (hWM hc),
        third_point_on_secant_line_of_slope_eq hac ?_⟩
      by_contra hne
      have hcap := triple_fullAgreement_card_le_pred_of_slope_ne dom (u 0) (u 1)
        (by omega : 1 ≤ k) hab hac (fam.degree_lt a (hM (hWM ha)))
        (fam.degree_lt b (hM (hWM hb))) (fam.degree_lt c (hM (hWM hc))) (Ne.symm hne)
      exact (htr' a ha b hb c hc).not_ge hcap
  exact hW.trans (Finset.card_le_card hWsub)

/-- Uniform value-linear extraction for degree-`≤ 34` interpolant factors (`185` labels -> secant). -/
theorem uniform_linear_extraction {k : ℕ} (hk : 2 ^ 26 ≤ k)
    {dom : I ↪ F} {δ : ℝ≥0} {u : Code.WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u) (φ : F →+* K)
    (hn : Fintype.card I = 16 * k)
    (ht : 16 * k / 3 - 1 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (f : K[X][X][X]) (hf : Irreducible f) (hl : f.natDegree = 1)
    (hB : (f.coeff 0).natDegree ≤ 34) (hA : (f.coeff 1).natDegree ≤ 33)
    (G : Finset F) (hG : G ⊆ fam.G) (hlarge : 185 ≤ G.card)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    ∃ l ∈ lineParameters fam, G ⊆ pointsOn fam l := by
  cases k with
  | zero => omega
  | succ d =>
    exact TerminalLinearComponent.secant_of_agreement_selection (d := d) (m := 33) (N := 185)
      φ fam f hf hl hB hA (fun M S U hM hS hoff hon => by
        obtain ⟨hU, W, hWM, hW, htr⟩ := TerminalLinearComponent.triple_incidence_bounds
          M S U 151 33 (16 * (d + 1) / 3 - 1) (by decide) hM
          (fun z hz => ht.trans (hS z hz)) hoff hon
        refine ⟨W, hWM, hW, fun a ha b hb c hc => ?_⟩
        have h := htr a ha b hb c hc
        rw [hn] at hU
        omega) G hG hlarge hroot

/-- Uniform value-linear extraction for degree-`≤ 10` plateau interpolant factors (`49` labels -> secant)
at `t ≥ 6 * k + 1`. -/
theorem uniform_plateau_linear_extraction {k : ℕ} (hk : 2 ^ 26 ≤ k)
    {dom : I ↪ F} {δ : ℝ≥0} {u : Code.WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u) (φ : F →+* K)
    (hn : Fintype.card I = 16 * k)
    (ht : 6 * k + 1 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (f : K[X][X][X]) (hf : Irreducible f) (hl : f.natDegree = 1)
    (hB : (f.coeff 0).natDegree ≤ 10) (hA : (f.coeff 1).natDegree ≤ 9)
    (G : Finset F) (hG : G ⊆ fam.G) (hlarge : 49 ≤ G.card)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    ∃ l ∈ lineParameters fam, G ⊆ pointsOn fam l := by
  cases k with
  | zero => omega
  | succ d =>
    exact TerminalLinearComponent.secant_of_agreement_selection (d := d) (m := 9) (N := 49)
      φ fam f hf hl hB hA (fun M S U hM hS hoff hon => by
        obtain ⟨hU, W, hWM, hW, htr⟩ := TerminalLinearComponent.triple_incidence_bounds
          M S U 39 9 (6 * (d + 1) + 1) (by decide) hM
          (fun z hz => ht.trans (hS z hz)) hoff hon
        refine ⟨W, hWM, hW, fun a ha b hb c hc => ?_⟩
        have h := htr a ha b hb c hc
        rw [hn] at hU
        omega) G hG hlarge hroot

/-- Uniform quadratic factor cap `≤ 263` for all `16 * k ≥ 2^30` and `p > 2 * (16 * k / 3 - 1)`. -/
theorem uniform_quadratic_cap {k : ℕ} (hk : 2 ^ 26 ≤ k)
    {dom : I ↪ F} {δ : ℝ≥0} {u : Code.WordStack F (Fin 2) I}
    (fam : BadScalarRichPointFamily dom k δ u) (φ : F →+* K)
    {p : ℕ} [CharP K p] (hp : 2 * (16 * k / 3 - 1) < p)
    (Q f : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : f ∣ Q) (hf : Irreducible f) (hd : f.natDegree = 2)
    (hshape : ∀ j i a, ((Q.coeff j).coeff i).coeff a ≠ 0 → i + j ≤ 34 ∧ a < 16 * k / 3 - 1)
    (hn : Fintype.card I = 16 * k)
    (ht : 16 * k / 3 - 1 ≤ ⌈(1 - δ) * (Fintype.card I : ℝ≥0)⌉₊)
    (G : Finset F) (hG : G ⊆ fam.G)
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0) :
    G.card ≤ 263 := by
  classical
  have h := SecondPrimeQuadraticFactor.quadratic_population_of_extraction
    (w := 16 * k / 3 - 2) (m := 184) fam φ Q f hQ hdiv hf hd
    (fun j i a ha => ⟨(hshape j i a ha).1, by have := (hshape j i a ha).2; omega⟩)
    (by omega)
    (fun i hi hj hc => (show ¬ p ≤ i by omega) (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p i).mp hc)))
    (uniform_secant_extraction hk fam hn ht)
  have hsub : G ⊆ fam.G.filter fun z => f.eval₂ (evalRingHom (C (φ z))) ((fam.q z).map φ) = 0 :=
    fun z hz => Finset.mem_filter.mpr ⟨hG hz, hroot z hz⟩
  exact (Finset.card_le_card hsub).trans (h.trans (by decide : max 184 263 ≤ 263))

end LinearQuadratic

#print axioms uniform_quartic_weight
#print axioms uniform_quartic_label_cap
#print axioms uniform_cubic_weight
#print axioms uniform_cubic_received_budget
#print axioms uniform_cubic_label_cap
#print axioms uniform_secant_extraction
#print axioms uniform_linear_extraction
#print axioms uniform_plateau_linear_extraction
#print axioms uniform_quadratic_cap

end ArkLib.ProximityGap.Frontier.UniformThreeHeadExclusions
