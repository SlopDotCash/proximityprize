/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineChartOrder
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineHeightDiscount
import ArkLib.Research.ProximityGap.Frontier.SecondPrimeMobiusIrreducible

/-! # Received-line orders on the actual common coordinate chart -/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSurfaceChart
open Polynomial Finset
open PrimeHDQuadraticDiscriminant ReceivedLineNewtonLoss ReceivedLineChartOrder

section Maps
variable {A B : Type*} [CommRing A] [CommRing B]
def mapBi (φ : A →+* B) (P : A[X][X]) := P.map (mapRingHom φ)

lemma mapBi_shift (φ : A →+* B) (P : A[X][X]) (x y : A) :
    mapBi φ (shiftBi x y P) = shiftBi (φ x) (φ y) (mapBi φ P) := by
  have hh : (mapRingHom φ).comp (compRingHom (C x + Polynomial.X)) =
      (compRingHom (C (φ x) + Polynomial.X)).comp (mapRingHom φ) := by
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, coe_mapRingHom, coe_compRingHom, map_comp,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
  simp only [mapBi, shiftBi, map_comp, Polynomial.map_map, hh,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, coe_mapRingHom]

lemma mult_map_iff (φ : A →+* B) (hinj : Function.Injective φ)
    (P : A[X][X]) (x y : A) (r : ℕ) :
    biMultGE (φ x) (φ y) (mapBi φ P) r ↔ biMultGE x y P r := by
  constructor <;> intro h i j hij
  · apply hinj
    rw [map_zero]
    have hh := h i j hij
    rw [← mapBi_shift] at hh
    simpa only [mapBi, coeff_map, coe_mapRingHom] using hh
  · rw [← mapBi_shift]
    simpa only [mapBi, coeff_map, coe_mapRingHom, map_zero] using congrArg φ (h i j hij)
end Maps

variable {K : Type} [Field K]
open IntegralSectionChart ReceivedLineHeightDiscount

lemma map_integral_chart (c : K) (W d : ℕ) (P : K[X][X][X])
    (L : Type) [Field L] (φ : K[X] →+* L) :
    mapBi φ (IntegralSectionChart.chart c W d P) =
      SecondPrimeMobiusSections.plane (φ (C c)) W d (mapBi φ P) := by
  ext j : 2
  simp only [mapBi, coeff_map, coe_mapRingHom, IntegralSectionChart.coeff_chart,
    SecondPrimeMobiusSections.plane_coeff, SecondPrimeMobiusSections.chart]
  rw [← reflect_map, map_taylor, Nat.mul_comm d j]
  rfl

lemma supported_orient (F : K[X][X][X]) (W d : ℕ)
    (hw : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W) :
    ∀ j, (orient F).coeff j ≠ 0 → ((orient F).coeff j).natDegree + j * d ≤ W := by
  intro j hj
  have hne : F.coeff j ≠ 0 := by
    intro hz
    apply hj
    simp [orient, hz]
  obtain ⟨i, hi, he, _⟩ := Bivariate.exists_max_index_degreeX (F.coeff j) hne
  have h := hw j i _ (leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi))
  rw [he, ← (orient_profile F j).1] at h
  exact h

/-- Every received-line order survives the very surface chart used in the
polar section package. No separability or square-free hypothesis is used here. -/
theorem receivedOrder_surfaceChart [Infinite K]
    (F : K[X][X][X]) (hF : F ≠ 0) (c x u v : K) (hx : x ≠ c) (W d : ℕ)
    (hw : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → k + j * d ≤ W) :
    receivedOrder F x u v ≤ receivedOrder (SecondPrimeMobiusSections.surfaceChart c W d F)
      ((x - c)⁻¹) (((x - c)⁻¹) ^ d * u) (((x - c)⁻¹) ^ d * v) := by
  let L := FractionRing K[X]
  let φ := algebraMap K[X] L
  have hφ : Function.Injective φ := IsFractionRing.injective K[X] L
  let _ : Infinite L := Infinite.of_injective φ hφ
  let P := orient F
  have hP : P ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := Bivariate.swap.toRingEquiv.toRingHom)
      Bivariate.swap.toRingEquiv.injective).mpr hF
  have hP' : IntegralSectionChart.chart c W d P ≠ 0 := by
    intro hz
    have hh := congrArg (fun p : K[X][X][X] => p.coeff P.natDegree) hz
    rw [IntegralSectionChart.coeff_chart, coeff_zero] at hh
    exact (leadingCoeff_ne_zero.mpr hP) (by simpa using hh)
  let R := receivedOrder F x u v
  have hR : biMultGE (C x) (C u + Polynomial.X * C v) P R :=
    (order_ge_iff P hP _ _ R).mp le_rfl
  have hmap : Supported W d (mapBi φ P) := by
    intro j hj
    have hne : P.coeff j ≠ 0 := by
      intro hz
      apply hj
      simp [mapBi, hz]
    have hh := supported_orient F W d hw j hne
    have hh' := natDegree_map_le (p := P.coeff j) (f := φ)
    simp only [mapBi, coeff_map, coe_mapRingHom]
    change (P.coeff j).natDegree + j * d ≤ W at hh
    omega
  have hcx : φ (C x) ≠ φ (C c) := fun he => hx (C_injective (hφ he))
  have hlocal := mult_plane (mapBi φ P) (φ (C c)) (φ (C x)) (φ (C u + Polynomial.X * C v)) hcx
    W d R hmap ((mult_map_iff φ hφ P _ _ R).mpr hR)
  have hunit : (φ (C x) - φ (C c))⁻¹ = φ (C ((x - c)⁻¹)) := by
    have he : (φ (C x) - φ (C c)) * φ (C ((x - c)⁻¹)) = 1 := by
      rw [← map_sub, ← map_mul, ← map_sub,
          ← C_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hx), C_1, map_one]
    exact inv_eq_of_mul_eq_one_right he
  rw [hunit, ← map_integral_chart c W d P L φ] at hlocal
  have hvalue : φ (C ((x - c)⁻¹)) ^ d * φ (C u + Polynomial.X * C v) =
      φ (C (((x - c)⁻¹) ^ d * u) + Polynomial.X * C (((x - c)⁻¹) ^ d * v)) := by
    rw [← map_pow, ← map_mul]
    congr 1
    simp only [← C_pow, C_mul]
    ring
  rw [hvalue] at hlocal
  have hh := (mult_map_iff φ hφ _ _ _ R).mp hlocal
  have hh' := (order_ge_iff _ hP' _ _ R).mpr hh
  change R ≤ order (orient (SecondPrimeMobiusSections.surfaceChart c W d F)) _ _
  rw [SecondPrimeMobiusIrreducible.orient_surfaceChart]
  exact hh'

#print axioms receivedOrder_surfaceChart
end ArkLib.ProximityGap.Frontier.ReceivedLineSurfaceChart
