/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LastJetOutput

/-! # Capped rows at the BLS scalar budget -/

set_option autoImplicit false
namespace ProximityGap.LastJetOutput
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-! ### The budget `⌊P_BLS/2^128⌋`: every prime `p` at least the BLS12-381 scalar prime -/

/-- The four capped order-three profiles for the BLS budget, in descending rate order. -/
def certified : Fin 4 → CapProfile
  | 0 => ⟨536870912,729249254,111,62,149,14,28618390,30728762350787967⟩
  | 1 => ⟨268435456,483076411,104,82,186,19,47778697,51301985505821785⟩
  | 2 => ⟨134217728,320300333,102,98,241,22,69712357,74853073804932605⟩
  | 3 => ⟨67108864,213733464,99,111,312,24,87780111,94253176912728159⟩


set_option maxRecDepth 100000 in
private theorem blsBlock₀ : fastOutput 111 62 149 14 = 28618390 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    fastCapSource (536870912-1) (111*729249254) 62 149 14 = 30728762350787967 := by decide +kernel

private theorem blsTop₀ : sumTo (fun i => (149 - i) * (1 + 2*536870912*(149 - i - 1))^3) 14 =
    7030960377144626661074940033287325643 := by decide +kernel

private theorem blsLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (149+1) =
    141422251673838244646103975 := by decide +kernel

private theorem blsCharge₀ :
    tieredSum (2^30) 729249254 536870912 536870912 149 14 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₀, blsLow₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : fastOutput 104 82 186 19 = 47778697 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    fastCapSource (268435456-1) (104*483076411) 82 186 19 = 51301985505821785 := by decide +kernel

private theorem blsTop₁ : sumTo (fun i => (186 - i) * (1 + 2*268435456*(186 - i - 1))^3) 19 =
    2853543434415792384461587552105663779 := by decide +kernel

private theorem blsLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (186+1) =
    85932920761365313460650991 := by decide +kernel

private theorem blsCharge₁ :
    tieredSum (2^30) 483076411 268435456 268435456 186 19 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₁, blsLow₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : fastOutput 102 98 241 22 = 69712357 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    fastCapSource (134217728-1) (102*320300333) 98 241 22 = 74853073804932605 := by decide +kernel

private theorem blsTop₂ : sumTo (fun i => (241 - i) * (1 + 2*134217728*(241 - i - 1))^3) 22 =
    1191088998257569846789350940051772367 := by decide +kernel

private theorem blsLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (241+1) =
    60600670055006987888914921 := by decide +kernel

private theorem blsCharge₂ :
    tieredSum (2^30) 320300333 134217728 134217728 241 22 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₂, blsLow₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : fastOutput 99 111 312 24 = 87780111 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    fastCapSource (67108864-1) (99*213733464) 111 312 24 = 94253176912728159 := by decide +kernel

private theorem blsTop₃ : sumTo (fun i => (312 - i) * (1 + 2*67108864*(312 - i - 1))^3) 24 =
    469962817843539223620134301769669676 := by decide +kernel

private theorem blsLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (312+1) =
    42583829730048482308308668 := by decide +kernel

private theorem blsCharge₃ :
    tieredSum (2^30) 213733464 67108864 67108864 312 24 3 ≤ (blsBudget:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, blsTop₃, blsLow₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]
/-- All four capped BLS profiles certify the BLS budget. -/
theorem certified_sound (i : Fin 4) : OutputSound (certified i) blsBudget := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans blsBlock₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans blsSource₃, by decide, blsCharge₃⟩

/-- For every prime `p` at least the BLS12-381 scalar prime, at length `2^30`, the capped BLS
profiles give the integer 128-bit list budget `⌊p/2^128⌋` at all four radii and all widths. -/
theorem certified_production {p : ℕ} [Fact p.Prime] (hp : BlsScalarSubgroup.P ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := certified i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((certified_sound i).all_width dom width).trans
  rw [blsBudget_eq]
  exact_mod_cast Nat.div_le_div_right hp

/-- The certified error counts and message dimensions of the four capped BLS profiles. -/
theorem certified_errors (i : Fin 4) :
    2^30 - (certified i).A = ![344492570, 590665413, 753441491, 860008360] i ∧
      (certified i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

#print axioms certified_production
#print axioms certified_errors

end
end ProximityGap.LastJetOutput
