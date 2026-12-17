/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThree

/-! # Capped rows in the upper half of the sponsor field range -/

set_option autoImplicit false
namespace ProximityGap.TriangularThree
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-- The four capped order-three profiles for the budget `2^127`, in descending rate order. -/
def upper : Fin 4 → CapProfile
  | 0 => ⟨536870912,728822731,106,61,143,20,25399641,27272656909453285⟩
  | 1 => ⟨268435456,482395868,101,80,180,26,42980553,46150017409111546⟩
  | 2 => ⟨134217728,319710131,98,95,231,31,60470194,64929376746529708⟩
  | 3 => ⟨67108864,212956960,94,110,295,36,78625550,84423541539025654⟩


set_option maxRecDepth 100000 in
private theorem largeBlock₀ : fast 106 61 143 = 25399641 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₀ :
    fastCapSource (536870912-1) (106*728822731) 61 143 20 = 27272656909453285 := by decide +kernel

private theorem largeTop₀ : sumTo (fun i => (143 - i) * (1 + 2*536870912*(143 - i - 1))^3) 20 =
    7775892311047766096084788202191194734 := by decide +kernel

private theorem largeLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (143+1) =
    119959112149822082717329464 := by decide +kernel

private theorem largeCharge₀ :
    tieredSum (2^30) 728822731 536870912 536870912 143 20 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₀, largeLow₀]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₁ : fast 101 80 180 = 42980553 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₁ :
    fastCapSource (268435456-1) (101*482395868) 80 180 26 = 46150017409111546 := by decide +kernel

private theorem largeTop₁ : sumTo (fun i => (180 - i) * (1 + 2*268435456*(180 - i - 1))^3) 26 =
    3148352696963055140472807600685060355 := by decide +kernel

private theorem largeLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (180+1) =
    75360693974587511647780770 := by decide +kernel

private theorem largeCharge₁ :
    tieredSum (2^30) 482395868 268435456 268435456 180 26 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₁, largeLow₁]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₂ : fast 98 95 231 = 60470194 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₂ :
    fastCapSource (134217728-1) (98*319710131) 95 231 31 = 64929376746529708 := by decide +kernel

private theorem largeTop₂ : sumTo (fun i => (231 - i) * (1 + 2*134217728*(231 - i - 1))^3) 31 =
    1300555495757183252546911240542231080 := by decide +kernel

private theorem largeLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (231+1) =
    51145138537926115008211116 := by decide +kernel

private theorem largeCharge₂ :
    tieredSum (2^30) 319710131 134217728 134217728 231 31 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₂, largeLow₂]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₃ : fast 94 110 295 = 78625550 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₃ :
    fastCapSource (67108864-1) (94*212956960) 110 295 36 = 84423541539025654 := by decide +kernel

private theorem largeTop₃ : sumTo (fun i => (295 - i) * (1 + 2*67108864*(295 - i - 1))^3) 36 =
    514918159355411590867262695859562246 := by decide +kernel

private theorem largeLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (295+1) =
    34029869282621089529244300 := by decide +kernel

private theorem largeCharge₃ :
    tieredSum (2^30) 212956960 67108864 67108864 295 36 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₃, largeLow₃]
  norm_num [dimensionSensitiveIncidenceProduct]


/-- The upper-range rank, source count, interpolation surplus and tiered charge. -/
theorem upper_costs (i : Fin 4) :
    let p := upper i
    fast p.m p.W p.v = p.r ∧
    capSourceBudget (p.k-1) (p.m*p.A) p.W p.v p.c = p.N ∧
    2^30*p.r < p.N ∧
    tieredSum (2^30) p.A p.k p.k p.v p.c 3 ≤ (2^127:ℚ) := by
  fin_cases i
  · exact ⟨largeBlock₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₀, by decide, largeCharge₀⟩
  · exact ⟨largeBlock₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₁, by decide, largeCharge₁⟩
  · exact ⟨largeBlock₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₂, by decide, largeCharge₂⟩
  · exact ⟨largeBlock₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₃, by decide, largeCharge₃⟩

#print axioms upper_costs

end
end ProximityGap.TriangularThree
