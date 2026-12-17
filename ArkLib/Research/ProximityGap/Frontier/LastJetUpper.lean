/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LastJetOutput

/-! # Capped rows in the upper half of the sponsor field range -/

set_option autoImplicit false
namespace ProximityGap.LastJetOutput
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-- The four capped order-three profiles for the budget `2^127`, in descending rate order. -/
def upper : Fin 4 → CapProfile
  | 0 => ⟨536870912,729197972,113,63,152,14,30948064,33230230704295623⟩
  | 1 => ⟨268435456,482987627,107,84,191,19,54015592,57998800297154760⟩
  | 2 => ⟨134217728,320235696,104,99,247,22,74729043,80239698940063257⟩
  | 3 => ⟨67108864,213679315,101,113,320,24,95817814,102883595428383756⟩


set_option maxRecDepth 100000 in
private theorem largeBlock₀ : fastOutput 113 63 152 14 = 30948064 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₀ :
    fastCapSource (536870912-1) (113*729197972) 63 152 14 = 33230230704295623 := by decide +kernel

private theorem largeTop₀ : sumTo (fun i => (152 - i) * (1 + 2*536870912*(152 - i - 1))^3) 14 =
    7643828238767668720172926381645105141 := by decide +kernel

private theorem largeLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (152+1) =
    153174444044886613633805676 := by decide +kernel

private theorem largeCharge₀ :
    tieredSum (2^30) 729197972 536870912 536870912 152 14 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₀, largeLow₀]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₁ : fastOutput 107 84 191 19 = 54015592 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₁ :
    fastCapSource (268435456-1) (107*482987627) 84 191 19 = 57998800297154760 := by decide +kernel

private theorem largeTop₁ : sumTo (fun i => (191 - i) * (1 + 2*268435456*(191 - i - 1))^3) 19 =
    3190392325816355205077843615149985154 := by decide +kernel

private theorem largeLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (191+1) =
    95561466885078606728415136 := by decide +kernel

private theorem largeCharge₁ :
    tieredSum (2^30) 482987627 268435456 268435456 191 19 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₁, largeLow₁]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₂ : fastOutput 104 99 247 22 = 74729043 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₂ :
    fastCapSource (134217728-1) (104*320235696) 99 247 22 = 80239698940063257 := by decide +kernel

private theorem largeTop₂ : sumTo (fun i => (247 - i) * (1 + 2*134217728*(247 - i - 1))^3) 22 =
    1320169330382734287237807926002324563 := by decide +kernel

private theorem largeLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (247+1) =
    66869286725574306400597924 := by decide +kernel

private theorem largeCharge₂ :
    tieredSum (2^30) 320235696 134217728 134217728 247 22 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₂, largeLow₂]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem largeBlock₃ : fastOutput 101 113 320 24 = 95817814 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem largeSource₃ :
    fastCapSource (67108864-1) (101*213679315) 113 320 24 = 102883595428383756 := by decide +kernel

private theorem largeTop₃ : sumTo (fun i => (320 - i) * (1 + 2*67108864*(320 - i - 1))^3) 24 =
    522093109434015844305019937446960364 := by decide +kernel

private theorem largeLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (320+1) =
    47124821988734748002928800 := by decide +kernel

private theorem largeCharge₃ :
    tieredSum (2^30) 213679315 67108864 67108864 320 24 3 ≤ (2^127:ℚ) := by
  rw [ThirdOrderTieredLists.tiered_eq, largeTop₃, largeLow₃]
  norm_num [dimensionSensitiveIncidenceProduct]
/-- All four upper-range profiles certify the budget `2^127`. -/
theorem upper_sound (i : Fin 4) : OutputSound (upper i) (2^127) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans largeBlock₀,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₀, by decide, largeCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans largeBlock₁,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₁, by decide, largeCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans largeBlock₂,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₂, by decide, largeCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide,
      (fastOutput_eq (by decide) (by decide) (by decide)).symm.trans largeBlock₃,
      (fastCapSource_eq (by decide) (by decide)).symm.trans largeSource₃, by decide, largeCharge₃⟩

/-- Stronger interpolation thresholds in the upper half of the field range. -/
theorem upper_production {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := upper i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((upper_sound i).all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^127*2^128 ≤ 2^255).trans hp)

/-- The certified error counts and message dimensions of the four upper-range profiles. -/
theorem upper_errors (i : Fin 4) :
    2^30 - (upper i).A = ![344543852, 590754197, 753506128, 860062509] i ∧
      (upper i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

#print axioms upper_production
#print axioms upper_errors

end
end ProximityGap.LastJetOutput
