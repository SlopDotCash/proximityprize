/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseList

/-! # Staircase profiles at length `2^30` -/
namespace ProximityGap.StaircaseLists

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section


def certified : Fin 4 → CapProfile
  | 0 => ⟨536870912,728870538,105,59,141,19,22925066,24615602250136911⟩
  | 1 => ⟨268435456,482450523,100,79,179,26,40700214,43701522217204950⟩
  | 2 => ⟨134217728,319748869,97,95,230,31,58989066,63339027786946283⟩
  | _ => ⟨67108864,212980476,93,110,294,36,76655870,82308614155863789⟩

def certifiedCap : Fin 4 → ℕ → ℕ
  | 0 => fun i =>
    if i < 141 then 19 else
    17
  | 1 => fun i =>
    if i < 152 then 26 else
    if i < 164 then 24 else
    if i < 170 then 23 else
    if i < 173 then 22 else
    if i < 175 then 21 else
    if i < 176 then 20 else
    if i < 177 then 19 else
    if i < 178 then 17 else
    if i < 179 then 15 else
    7
  | 2 => fun i =>
    if i < 188 then 31 else
    if i < 203 then 29 else
    if i < 212 then 28 else
    if i < 217 then 27 else
    if i < 220 then 26 else
    if i < 223 then 25 else
    if i < 225 then 24 else
    if i < 226 then 23 else
    if i < 227 then 22 else
    if i < 228 then 20 else
    if i < 229 then 18 else
    if i < 230 then 15 else
    7
  | _ => fun i =>
    if i < 231 then 36 else
    if i < 252 then 34 else
    if i < 265 then 33 else
    if i < 273 then 32 else
    if i < 278 then 31 else
    if i < 282 then 30 else
    if i < 285 then 29 else
    if i < 286 then 28 else
    if i < 288 then 27 else
    if i < 289 then 26 else
    if i < 290 then 25 else
    if i < 291 then 24 else
    if i < 292 then 22 else
    if i < 293 then 20 else
    if i < 294 then 15 else
    5

def certifiedHeight : Fin 4 → ℕ → ℕ
  | 0 => fun i =>
    if i < 18 then 141 else
    140
  | 1 => fun i =>
    if i < 8 then 179 else
    if i < 16 then 178 else
    if i < 18 then 177 else
    if i < 20 then 176 else
    if i < 21 then 175 else
    if i < 22 then 174 else
    if i < 23 then 172 else
    if i < 24 then 169 else
    if i < 25 then 163 else
    151
  | 2 => fun i =>
    if i < 8 then 230 else
    if i < 16 then 229 else
    if i < 19 then 228 else
    if i < 21 then 227 else
    if i < 23 then 226 else
    if i < 24 then 225 else
    if i < 25 then 224 else
    if i < 26 then 222 else
    if i < 27 then 219 else
    if i < 28 then 216 else
    if i < 29 then 211 else
    if i < 30 then 202 else
    187
  | _ => fun i =>
    if i < 6 then 294 else
    if i < 16 then 293 else
    if i < 21 then 292 else
    if i < 23 then 291 else
    if i < 25 then 290 else
    if i < 26 then 289 else
    if i < 27 then 288 else
    if i < 28 then 287 else
    if i < 29 then 285 else
    if i < 30 then 284 else
    if i < 31 then 281 else
    if i < 32 then 277 else
    if i < 33 then 272 else
    if i < 34 then 264 else
    if i < 35 then 251 else
    230


set_option maxRecDepth 100000 in
private theorem blsBlock₀ : TriangularThree.fast 105 59 141 = 22925066 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₀ :
    source (536870912-1) (105*728870538) 59 141 (certifiedCap 0) = 24615602250136911 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsCheck₀ :
    check (certifiedCap 0) (certifiedHeight 0) 141 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsTop₀ :
    sumTo (fun i => (certifiedHeight 0 i - i) * (1 + 2*536870912*(certifiedHeight 0 i - i - 1))^3) 19 =
      7043802890917171319489246989364758987 := by decide +kernel

private theorem blsLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (141+1) =
    113379903325935257958491931 := by decide +kernel

private theorem blsCharge₀ :
    cost (2^30) 728870538 536870912 536870912 141 19 3 0 (certifiedHeight 0) ≤ (blsBudget:ℚ) := by
  rw [cost_eq, blsTop₀, blsLow₀]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₁ : TriangularThree.fast 100 79 179 = 40700214 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₁ :
    source (268435456-1) (100*482450523) 79 179 (certifiedCap 1) = 43701522217204950 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsCheck₁ :
    check (certifiedCap 1) (certifiedHeight 1) 179 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsTop₁ :
    sumTo (fun i => (certifiedHeight 1 i - i) * (1 + 2*268435456*(certifiedHeight 1 i - i - 1))^3) 26 =
      2890453937886300333489007548442874001 := by decide +kernel

private theorem blsLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (179+1) =
    73698359867743056408100590 := by decide +kernel

private theorem blsCharge₁ :
    cost (2^30) 482450523 268435456 268435456 179 26 3 0 (certifiedHeight 1) ≤ (blsBudget:ℚ) := by
  rw [cost_eq, blsTop₁, blsLow₁]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₂ : TriangularThree.fast 97 95 230 = 58989066 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₂ :
    source (134217728-1) (97*319748869) 95 230 (certifiedCap 2) = 63339027786946283 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsCheck₂ :
    check (certifiedCap 2) (certifiedHeight 2) 230 31 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsTop₂ :
    sumTo (fun i => (certifiedHeight 2 i - i) * (1 + 2*134217728*(certifiedHeight 2 i - i - 1))^3) 31 =
      1186198423949075758664191707831081319 := by decide +kernel

private theorem blsLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (230+1) =
    50264601944513515471529925 := by decide +kernel

private theorem blsCharge₂ :
    cost (2^30) 319748869 134217728 134217728 230 31 3 0 (certifiedHeight 2) ≤ (blsBudget:ℚ) := by
  rw [cost_eq, blsTop₂, blsLow₂]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

set_option maxRecDepth 100000 in
private theorem blsBlock₃ : TriangularThree.fast 93 110 294 = 76655870 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsSource₃ :
    source (67108864-1) (93*212980476) 110 294 (certifiedCap 3) = 82308614155863789 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsCheck₃ :
    check (certifiedCap 3) (certifiedHeight 3) 294 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem blsTop₃ :
    sumTo (fun i => (certifiedHeight 3 i - i) * (1 + 2*67108864*(certifiedHeight 3 i - i - 1))^3) 36 =
      468907653638834592313547431276979678 := by decide +kernel

private theorem blsLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (294+1) =
    33570526980475960615283045 := by decide +kernel

private theorem blsCharge₃ :
    cost (2^30) 212980476 67108864 67108864 294 36 3 0 (certifiedHeight 3) ≤ (blsBudget:ℚ) := by
  rw [cost_eq, blsTop₃, blsLow₃]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

theorem certified_sound (i : Fin 4) :
    OutputSound (certified i) blsBudget (certifiedCap i) (certifiedHeight i) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      blsCheck₀, blsBlock₀, blsSource₀, by decide, blsCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      blsCheck₁, blsBlock₁, blsSource₁, by decide, blsCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      blsCheck₂, blsBlock₂, blsSource₂, by decide, blsCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      blsCheck₃, blsBlock₃, blsSource₃, by decide, blsCharge₃⟩

theorem certified_errors (i : Fin 4) :
    2^30 - (certified i).A = ![344871286, 591291301, 753992955, 860761348] i ∧
      (certified i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

theorem certified_production {p : ℕ} [Fact p.Prime] (hp : BlsScalarSubgroup.P ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := certified i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((certified_sound i).all_width dom width).trans
  rw [blsBudget_eq]
  exact_mod_cast Nat.div_le_div_right hp

#print axioms certified_errors
#print axioms certified_production

end
end ProximityGap.StaircaseLists
