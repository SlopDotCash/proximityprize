/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeSectionResultant
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineWitnessOrder
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Selecting a section outside the full repeated-factor cofactor

The resultant excludes simultaneous containment of too many assigned sections.
Removing every copy of the selected factor is essential. The surviving cofactor
may have coordinate or scalar content and may itself have repeated factors.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineCofactorSelection
open Polynomial Finset
open WeightedSylvesterDegree SecondPrimeSectionResultant
open ReceivedLineNewtonLoss ReceivedLineHeightDiscount ReceivedLineSurfaceChart
open SecondPrimeCoordinateWeight
variable {K F I : Type} [Field K] [Field F] [Fintype I]

/-- A proper cofactor misses some assigned section once the actual resultant
budget is exceeded. No simple-section or separability hypothesis is needed. -/
theorem exists_avoiding (φ : F →+* K) (f H : K[X][X][X])
    (hi : Irreducible f) (hb : 0 < f.natDegree) (hnd : ¬ f ∣ H)
    {m s : ℕ} (hf : TotalDegreeLe f m) (hH : TotalDegreeLe H s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + H.natDegree * m - f.natDegree * H.natDegree < G.card) :
    ∃ z ∈ G, H.eval₂ (evalRingHom (C (φ z))) (q z) ≠ 0 := by
  by_contra! h
  exact hnd (divides_of_many_sections φ f H hi hb hf hH G q
    (fun z hz => ⟨hroot z hz, h z hz⟩) hlarge)

/-- Extract all copies, including from a nonprimitive parent. -/
theorem maximal_power (Q f : K[X][X][X]) (hQ : Q ≠ 0)
    (hi : Irreducible f) (hdvd : f ∣ Q) :
    ∃ (a : ℕ) (H : K[X][X][X]), 0 < a ∧ Q = f ^ a * H ∧ H ≠ 0 ∧ ¬ f ∣ H := by
  obtain ⟨a, H, hnd, hfac⟩ := WfDvdMonoid.max_power_factor (a₀ := Q) (x := f) hQ hi
  have ha : 0 < a := by
    by_contra! hz
    have he : Q = H := by simpa [Nat.eq_zero_of_le_zero hz] using hfac
    exact hnd (he ▸ hdvd)
  exact ⟨a, H, ha, hfac, right_ne_zero_of_mul (hfac ▸ hQ), hnd⟩

lemma totalDegreeLe_of_dvd (Q H : K[X][X][X]) (hQ : Q ≠ 0) (hdiv : H ∣ Q)
    {s : ℕ} (hQtot : TotalDegreeLe Q s) : TotalDegreeLe H s := by
  obtain ⟨J, rfl⟩ := hdiv
  have ht : Bivariate.totalDegree (H * J) ≤ s := by
    classical
    exact Finset.sup_le (fun j hj => hQtot j (mem_support_iff.mp hj))
  rw [Bivariate.totalDegree_mul (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)] at ht
  intro j hj
  exact (Bivariate.coeff_totalDegree_le H (mem_support_iff.mpr hj)).trans (by omega)

/-- The old coarse resultant cutoff already suffices to select a witness
outside the cofactor after every repeated copy has been removed. -/
theorem maximal_power_avoiding (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 0 < f.natDegree) (hdvd : f ∣ Q)
    {m s : ℕ} (hf : TotalDegreeLe f m) (hQtot : TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card) :
    ∃ (a : ℕ) (H : K[X][X][X]) (z : F),
      0 < a ∧ Q = f ^ a * H ∧ H ≠ 0 ∧ ¬ f ∣ H ∧ z ∈ G ∧
      H.eval₂ (evalRingHom (C (φ z))) (q z) ≠ 0 := by
  obtain ⟨a, H, ha, hfac, hH, hnd⟩ := maximal_power Q f hQ hi hdvd
  have hdiv : H ∣ Q := hfac ▸ dvd_mul_left H (f ^ a)
  have ht := totalDegreeLe_of_dvd Q H hQ hdiv hQtot
  have hd := natDegree_le_of_dvd hdiv hQ
  obtain ⟨z, hz, he⟩ := exists_avoiding φ f H hi hb hnd hf ht G q hroot
    ((Nat.sub_le _ _).trans_lt ((Nat.add_le_add_left
      (Nat.mul_le_mul_right m hd) _).trans_lt hlarge))
  exact ⟨a, H, z, ha, hfac, hH, hnd, hz, he⟩

lemma specialize_orient (P : K[X][X][X]) (z : K) :
    mapBi (evalRingHom z) (P.map Bivariate.swap.toRingHom) =
      P.map (evalRingHom (C z)) := by
  ext j : 2
  simp only [mapBi, coeff_map, coe_mapRingHom, coe_evalRingHom]
  rw [← Bivariate.evalX_eq_map]
  exact (Bivariate.evalY_eq_evalX_swap z (P.coeff j)).symm

lemma coordinateWeight_mapBi {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (P : A[X][X]) (d : ℕ) :
    coordinateWeight d (mapBi φ P) ≤ coordinateWeight d P := by
  have he : (mapBi φ P).comp (C ((Polynomial.X : B[X]) ^ d) * Polynomial.X) =
      mapBi φ (P.comp (C ((Polynomial.X : A[X]) ^ d) * Polynomial.X)) := by
    simp [mapBi, map_comp]
  unfold coordinateWeight
  rw [he]
  classical
  apply Finset.sup_le
  intro j _
  simpa only [mapBi, coeff_map, coe_mapRingHom] using
    (natDegree_map_le (f := φ)
    (p := (P.comp (C ((Polynomial.X : A[X]) ^ d) * Polynomial.X)).coeff j)).trans
    (Bivariate.coeff_natDegree_le_degreeX
      (P.comp (C ((Polynomial.X : A[X]) ^ d) * Polynomial.X)) j)

/-- The cofactor price is now in the surface's original axes and weight. -/
theorem cofactor_order [DecidableEq K] (H : K[X][X][X]) (z : K) (q : K[X])
    (he : H.eval₂ (evalRingHom (C z)) q ≠ 0)
    (dom : I ↪ K) (u v : I → K) (d e : ℕ) (hq : q.natDegree ≤ d)
    (herr : (Finset.univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e) :
    (∑ i, receivedOrder H (dom i) (u i) (v i)) ≤ weight d H + e * H.natDegree := by
  classical
  have he' : (mapBi (evalRingHom z) (H.map Bivariate.swap.toRingHom)).eval q ≠ 0 := by
    rwa [specialize_orient, eval_map]
  have h := ReceivedLineWitnessOrder.scalar_witness_order _ z q he' dom u v d e hq herr
  exact h.trans (Nat.add_le_add
    (coordinateWeight_mapBi (evalRingHom z) (H.map Bivariate.swap.toRingHom) d)
    (Nat.mul_le_mul_left e natDegree_map_le))

lemma receivedOrder_mul (P H : K[X][X][X]) (hP : P ≠ 0) (hH : H ≠ 0)
    (x u v : K) : receivedOrder (P * H) x u v =
      receivedOrder P x u v + receivedOrder H x u v := by
  unfold receivedOrder
  rw [Polynomial.map_mul]
  exact order_mul _ _
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hP)
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hH) _ _

lemma receivedOrder_pow (P : K[X][X][X]) (hP : P ≠ 0) (a : ℕ) (x u v : K) :
    receivedOrder (P ^ a) x u v = a * receivedOrder P x u v := by
  induction a with
  | zero => simp [receivedOrder, order, diagonal, PrimeHDQuadraticDiscriminant.shiftBi]
  | succ a ih =>
    rw [pow_succ, receivedOrder_mul _ _ (pow_ne_zero _ hP) hP, ih]
    ring

lemma weight_pow (P : K[X][X][X]) (hP : P ≠ 0) (a d : ℕ) :
    weight d (P ^ a) = a * weight d P := by
  induction a with
  | zero =>
    simp only [pow_zero, weight, twist, Polynomial.map_one, one_comp, Bivariate.degreeX, zero_mul,
      Finset.sup_eq_zero, mem_support_iff]
    intro i _
    change ((1 : K[X][X][X]).coeff i).natDegree = 0
    by_cases hi : i = 0 <;> simp [Polynomial.coeff_one, hi]
  | succ a ih =>
    rw [pow_succ, weight_mul d _ _ (pow_ne_zero _ hP) hP, ih]
    ring

/-- Multiplicity divides the defect charge. There is no sign hypothesis on
`W + e*l - R`; all natural subtractions are truncated. -/
theorem repeated_budget (a rF rH wF wH b c R W l e : ℕ)
    (ha : 0 < a) (hr : R ≤ a * rF + rH) (hh : rH ≤ wH + e * c)
    (hw : a * wF + wH ≤ W) (hd : a * b + c = l) :
    wF + e * b - (W + e * l - R) / a ≤ rF := by
  have hbase : a * (wF + e * b) ≤ a * rF + (W + e * l - R) := by
    have htrunc : W + e * l ≤ (W + e * l - R) + R := by omega
    nlinarith
  by_cases h : wF + e * b ≤ rF
  · exact (Nat.sub_le _ _).trans h
  · have hprod : (wF + e * b - rF) * a ≤ W + e * l - R := by
      have he : wF + e * b - rF + rF = wF + e * b := by omega
      nlinarith
    have hh := (Nat.le_div_iff_mul_le ha).mpr hprod
    omega

/-- Actual repeated-factor contacts, retaining the multiplicity saving. -/
theorem factor_order_of_avoiding [DecidableEq K]
    (Q f H : K[X][X][X]) (hf : f ≠ 0) (hH : H ≠ 0) (a : ℕ) (ha : 0 < a)
    (hfac : Q = f ^ a * H) (z : K) (q : K[X])
    (he : H.eval₂ (evalRingHom (C z)) q ≠ 0)
    (dom : I ↪ K) (u v : I → K) (d e W R : ℕ) (hq : q.natDegree ≤ d)
    (herr : (Finset.univ.filter fun i => q.eval (dom i) ≠ u i + z * v i).card ≤ e)
    (hw : weight d Q ≤ W)
    (hr : R ≤ ∑ i, receivedOrder Q (dom i) (u i) (v i)) :
    weight d f + e * f.natDegree - (W + e * Q.natDegree - R) / a ≤
      ∑ i, receivedOrder f (dom i) (u i) (v i) := by
  have hsum : (∑ i, receivedOrder Q (dom i) (u i) (v i)) =
      a * (∑ i, receivedOrder f (dom i) (u i) (v i)) +
        ∑ i, receivedOrder H (dom i) (u i) (v i) := by
    simp only [hfac, receivedOrder_mul _ _ (pow_ne_zero _ hf) hH,
      receivedOrder_pow f hf, Finset.sum_add_distrib, Finset.mul_sum]
  have hdeg : a * f.natDegree + H.natDegree = Q.natDegree := by
    rw [hfac, natDegree_mul (pow_ne_zero _ hf) hH, natDegree_pow]
  have hwt : a * weight d f + weight d H ≤ W := by
    simpa only [hfac, weight_mul d _ _ (pow_ne_zero _ hf) hH, weight_pow f hf a d] using hw
  exact repeated_budget a _ _ _ _ _ _ R W _ e ha (hsum ▸ hr)
    (cofactor_order H z q he dom u v d e hq herr) hwt hdeg

/-- A large irreducible component of an arbitrary parent inherits the
error-priced contact bound. The avoiding section is constructed, not assumed. -/
theorem factor_order [DecidableEq K]
    (φ : F →+* K) (Q f : K[X][X][X])
    (hQ : Q ≠ 0) (hi : Irreducible f) (hb : 0 < f.natDegree) (hdvd : f ∣ Q)
    {m s : ℕ} (hf : TotalDegreeLe f m) (hQtot : TotalDegreeLe Q s)
    (G : Finset F) (q : F → K[X])
    (hroot : ∀ z ∈ G, f.eval₂ (evalRingHom (C (φ z))) (q z) = 0)
    (hlarge : f.natDegree * s + Q.natDegree * m < G.card)
    (dom : I ↪ K) (u v : I → K) (d e W R : ℕ)
    (hq : ∀ z ∈ G, (q z).natDegree ≤ d)
    (herr : ∀ z ∈ G,
      (Finset.univ.filter fun i => (q z).eval (dom i) ≠ u i + φ z * v i).card ≤ e)
    (hw : weight d Q ≤ W)
    (hr : R ≤ ∑ i, receivedOrder Q (dom i) (u i) (v i)) :
    weight d f + e * f.natDegree - (W + e * Q.natDegree - R) ≤
      ∑ i, receivedOrder f (dom i) (u i) (v i) := by
  obtain ⟨a, H, z, ha, hfac, hH, _, hz, he⟩ :=
    maximal_power_avoiding φ Q f hQ hi hb hdvd hf hQtot G q hroot hlarge
  have hh := factor_order_of_avoiding Q f H hi.ne_zero hH a ha hfac (φ z) (q z) he
    dom u v d e W R (hq z hz) (herr z hz) hw hr
  exact (Nat.sub_le_sub_left (Nat.div_le_self _ _) _).trans hh

#print axioms exists_avoiding
#print axioms maximal_power_avoiding
#print axioms cofactor_order
#print axioms factor_order_of_avoiding
#print axioms factor_order
#print axioms repeated_budget
end ArkLib.ProximityGap.Frontier.ReceivedLineCofactorSelection
