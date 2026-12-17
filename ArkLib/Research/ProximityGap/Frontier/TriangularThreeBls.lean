/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThree

/-! # Arithmetic for the triangular third-order BLS profiles -/

namespace ProximityGap.TriangularThree
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-- The arithmetic side conditions under which a capped profile certifies the list budget `B`.
No jet-cap condition is needed: the truncation bounds the jet degree by `v`. -/
structure OutputSound (p : CapProfile) (B : ℕ) : Prop where
  kA : p.k ≤ p.A
  An : p.A ≤ 2^30
  four : 4 ≤ p.k
  kn : p.k ≤ 2^30
  vn : p.v < 2^30
  block : fast p.m p.W p.v = p.r
  source : capSourceBudget (p.k-1) (p.m*p.A) p.W p.v p.c = p.N
  surplus : 2^30*p.r < p.N
  budget : tieredSum (2^30) p.A p.k p.k p.v p.c 3 ≤ (B:ℚ)

def certified : Fin 4 → CapProfile
  | 0 => ⟨536870912,728889044,104,59,140,19,22397581,24049219478530420⟩
  | 1 => ⟨268435456,482487959,99,79,176,26,39706784,42634834881060429⟩
  | 2 => ⟨134217728,319778258,96,94,226,31,56060180,60194160270769308⟩
  | 3 => ⟨67108864,213015647,92,107,290,35,69723212,74864729503612089⟩


set_option maxRecDepth 100000 in
private theorem blsBlock₀ : fast 104 59 140 = 22397581 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    fastCapSource (536870912-1) (104*728889044) 59 140 19 = 24049219478530420 := by decide +kernel

private theorem blsTop₀ : sumTo (fun i => (140 - i) * (1 + 2*536870912*(140 - i - 1))^3) 19 =
    6841331984122396320649230306586397113 := by decide +kernel

private theorem blsLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (140+1) =
    110193689455761384328406670 := by decide +kernel

private theorem blsCharge₀ :
    tieredSum (2^30) 728889044 536870912 536870912 140 19 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₀, blsLow₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : fast 99 79 176 = 39706784 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    fastCapSource (268435456-1) (99*482487959) 79 176 26 = 42634834881060429 := by decide +kernel

private theorem blsTop₁ : sumTo (fun i => (176 - i) * (1 + 2*268435456*(176 - i - 1))^3) 26 =
    2858663985538239723416618014196371611 := by decide +kernel

private theorem blsLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (176+1) =
    68876049501841315069967576 := by decide +kernel

private theorem blsCharge₁ :
    tieredSum (2^30) 482487959 268435456 268435456 176 26 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₁, blsLow₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : fast 96 94 226 = 56060180 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    fastCapSource (134217728-1) (96*319778258) 94 226 31 = 60194160270769308 := by decide +kernel

private theorem blsTop₂ : sumTo (fun i => (226 - i) * (1 + 2*134217728*(226 - i - 1))^3) 31 =
    1184444163182139172913892613154675085 := by decide +kernel

private theorem blsLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (226+1) =
    46855655889371339843200051 := by decide +kernel

private theorem blsCharge₂ :
    tieredSum (2^30) 319778258 134217728 134217728 226 31 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₂, blsLow₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : fast 92 107 290 = 69723212 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    fastCapSource (67108864-1) (92*213015647) 107 290 35 = 74864729503612089 := by decide +kernel

private theorem blsTop₃ : sumTo (fun i => (290 - i) * (1 + 2*67108864*(290 - i - 1))^3) 35 =
    468748321350284803115769839008884051 := by decide +kernel

private theorem blsLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (290+1) =
    31779501073070556058789075 := by decide +kernel

private theorem blsCharge₃ :
    tieredSum (2^30) 213015647 67108864 67108864 290 35 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₃, blsLow₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]
/-- All four capped BLS profiles certify the BLS budget. -/
theorem certified_sound (i : Fin 4) : OutputSound (certified i) blsBudget := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      blsBlock₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      blsBlock₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      blsBlock₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      blsBlock₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₃, by decide, blsCharge₃⟩

/-- The certified error counts and message dimensions of the four capped BLS profiles. -/
theorem certified_errors (i : Fin 4) :
    2^30 - (certified i).A = ![344852780, 591253865, 753963566, 860726177] i ∧
      (certified i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

#print axioms certified_sound
#print axioms certified_errors

end
end ProximityGap.TriangularThree
