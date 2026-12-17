/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedLoss
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineFactorHeight

/-! # Paying tangent height from a shared positive-loss budget

The local bound uses the actual polynomial's error-priced loss. Its dependence
on that loss has a nonnegative coefficient. Summation pays the largest such
coefficient once against the shared budget, rather than once per component.
The new shared-loss theorem supplies that budget for large component families.
This height allocation is separate from the quarter-rate numerical consumer.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSharedHeight
open Polynomial Finset SecondPrimeCoordinateWeight ReceivedLineHeightDiscount
open ReceivedLineFactorHeight CoordinateChartAndHeightSum
open ArkLib.ProximityGap.RepeatedSectionSpecialization

/-- A global affine majorant remains valid at both natural-subtraction kinks. -/
theorem remainder_from_loss (A u R C δ : ℕ) :
    A - (u * (R - δ) - C) ≤ (A + C - u * R) + u * δ := by
  have hm := Nat.mul_le_mul_left u (show R ≤ R - δ + δ by omega)
  rw [Nat.mul_add] at hm
  have h1 : A + C ≤ (A + C - u * R) + u * R := by omega
  have h2 : u * (R - δ) ≤ (u * (R - δ) - C) + C := by omega
  omega

/-- Actual tangent-denominator heights, priced by the actual positive loss.
The low or negative untruncated-loss cases need no extra hypothesis. -/
theorem height_from_loss {K : Type} [Field K] [Infinite K]
    (F : K[X][X][X]) (d e m : ℕ)
    (hi : Irreducible F) (hb : 2 ≤ F.natDegree)
    (hTot : ∀ j i k, ((F.coeff j).coeff i).coeff k ≠ 0 → i + j ≤ m)
    (hchar : ∀ r : ℕ, 0 < r →
      r ≤ max ((2 * F.natDegree - 2) * weight d F - F.natDegree * (F.natDegree - 1) * d)
        F.natDegree → (r : K) ≠ 0)
    (T : Finset K) (u v : K → K) (a : ℕ) (ha : a < F.natDegree)
    (S : Finset K) (q : K → K[X])
    (hroot : ∀ z ∈ S, (F.map (evalRingHom (C z))).eval (q z) = 0)
    (hgood : ∀ z ∈ S, (F.leadingCoeff * F.discr).eval (C z) ≠ 0) :
    let W := weight d F
    let b := F.natDegree
    let A := (2 * b - 2) * W - b * (b - 1) * d
    let G := (2 * b - 2) * m - b * (b - 1)
    let R := W + e * b
    let δ := R - ∑ x ∈ T, receivedOrder F x (u x) (v x)
    let base := A + T.card * (a * (a + 1) + 1) - 2 * a * R
    ∑ z ∈ S, ((tangentPair (L := FractionRing K[X]) F z (q z)).2).natDegree ≤
      (2 * base * G + 2 * W * m) + (4 * a * G) * δ := by
  dsimp only
  have hR : weight d F + e * F.natDegree -
      (weight d F + e * F.natDegree - ∑ x ∈ T, receivedOrder F x (u x) (v x)) ≤
      ∑ x ∈ T, receivedOrder F x (u x) (v x) := by omega
  have hh := height_of_mass F hi hb hTot
    (fun j i k hn => coeff_weight_le d F hn) hchar T u v a _ ha hR S q hroot hgood
  apply hh.trans
  have hc := remainder_from_loss
    ((2 * F.natDegree - 2) * weight d F - F.natDegree * (F.natDegree - 1) * d) (2 * a)
    (weight d F + e * F.natDegree) (T.card * (a * (a + 1) + 1))
    (weight d F + e * F.natDegree-∑ x ∈ T, receivedOrder F x (u x) (v x))
  have hm := Nat.mul_le_mul_right ((2 * F.natDegree - 2) * m - F.natDegree * (F.natDegree - 1))
    (Nat.mul_le_mul_left 2 hc)
  nlinarith only [hm]

/-- The height coefficient multiplies the total loss once. -/
theorem allocate_height {ι : Type*} (S : Finset ι) (height base coeff δ : ι → ℕ)
    (C D : ℕ) (hD : ∑ i ∈ S, δ i ≤ D)
    (hC : ∀ i ∈ S, coeff i ≤ C)
    (hH : ∀ i ∈ S, height i ≤ base i + coeff i * δ i) :
    ∑ i ∈ S, height i ≤ (∑ i ∈ S, base i) + C * D := by
  have hh := Finset.sum_le_sum hH
  rw [Finset.sum_add_distrib] at hh
  have hw := Finset.sum_le_sum (s := S) (fun i hi => Nat.mul_le_mul_right (δ i) (hC i hi))
  rw [← Finset.mul_sum] at hw
  exact hh.trans (Nat.add_le_add_left (hw.trans (Nat.mul_le_mul_left C hD)) _)

/-- The positive integer loss is precisely the natural contact deficit used by
`height_from_loss`, including when the signed loss is negative. -/
theorem natural_loss {K I : Type} [Field K] [Fintype I]
    (d e : ℕ) (F : K[X][X][X]) (dom : I ↪ K) (u v : I → K) :
    ((weight d F + e * F.natDegree - ∑ x, receivedOrder F (dom x) (u x) (v x) : ℕ) : ℤ) =
      max 0 (ReceivedLineSharedLoss.loss d e F dom u v) := by
  unfold ReceivedLineSharedLoss.loss
  have hs : ((∑ x, receivedOrder F (dom x) (u x) (v x) : ℕ) : ℤ) =
      ∑ x, (receivedOrder F (dom x) (u x) (v x) : ℤ) := by
    simp only [Nat.cast_sum]
  have hm : ((weight d F + e * F.natDegree : ℕ) : ℤ) =
      (weight d F : ℤ) + e * F.natDegree := by push_cast; rfl
  omega

#print axioms remainder_from_loss
#print axioms height_from_loss
#print axioms allocate_height
#print axioms natural_loss
end ArkLib.ProximityGap.Frontier.ReceivedLineSharedHeight
