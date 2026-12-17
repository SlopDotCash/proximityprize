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


def upper : Fin 4 → CapProfile
  | 0 => ⟨536870912,728803301,107,61,144,20,25987514,27903880768166751⟩
  | 1 => ⟨268435456,482375059,102,81,182,27,45362072,48707154100233327⟩
  | 2 => ⟨134217728,319679598,99,97,235,32,65212266,70021137682735099⟩
  | _ => ⟨67108864,212916712,96,113,302,37,88398180,94916823440737203⟩

def upperCap : Fin 4 → ℕ → ℕ
  | 0 => fun i =>
    if i < 133 then 20 else
    if i < 139 then 18 else
    if i < 141 then 17 else
    if i < 143 then 16 else
    if i < 144 then 15 else
    12
  | 1 => fun i =>
    if i < 146 then 27 else
    if i < 163 then 25 else
    if i < 170 then 24 else
    if i < 174 then 23 else
    if i < 177 then 22 else
    if i < 179 then 21 else
    if i < 180 then 20 else
    if i < 181 then 19 else
    if i < 182 then 17 else
    12
  | 2 => fun i =>
    if i < 182 then 32 else
    if i < 201 then 30 else
    if i < 212 then 29 else
    if i < 219 then 28 else
    if i < 223 then 27 else
    if i < 226 then 26 else
    if i < 228 then 25 else
    if i < 230 then 24 else
    if i < 231 then 23 else
    if i < 232 then 21 else
    if i < 233 then 20 else
    if i < 234 then 17 else
    if i < 235 then 13 else
    0
  | _ => fun i =>
    if i < 212 then 37 else
    if i < 237 then 35 else
    if i < 253 then 34 else
    if i < 265 then 33 else
    if i < 273 then 32 else
    if i < 279 then 31 else
    if i < 284 then 30 else
    if i < 287 then 29 else
    if i < 290 then 28 else
    if i < 292 then 27 else
    if i < 293 then 26 else
    if i < 295 then 25 else
    if i < 296 then 24 else
    if i < 297 then 23 else
    if i < 298 then 22 else
    if i < 299 then 20 else
    if i < 300 then 19 else
    if i < 301 then 16 else
    if i < 302 then 13 else
    7

def upperHeight : Fin 4 → ℕ → ℕ
  | 0 => fun i =>
    if i < 13 then 144 else
    if i < 16 then 143 else
    if i < 17 then 142 else
    if i < 18 then 140 else
    if i < 19 then 138 else
    132
  | 1 => fun i =>
    if i < 13 then 182 else
    if i < 18 then 181 else
    if i < 20 then 180 else
    if i < 21 then 179 else
    if i < 22 then 178 else
    if i < 23 then 176 else
    if i < 24 then 173 else
    if i < 25 then 169 else
    if i < 26 then 162 else
    145
  | 2 => fun i =>
    if i < 1 then 235 else
    if i < 14 then 234 else
    if i < 18 then 233 else
    if i < 21 then 232 else
    if i < 22 then 231 else
    if i < 24 then 230 else
    if i < 25 then 229 else
    if i < 26 then 227 else
    if i < 27 then 225 else
    if i < 28 then 222 else
    if i < 29 then 218 else
    if i < 30 then 211 else
    if i < 31 then 200 else
    181
  | _ => fun i =>
    if i < 8 then 302 else
    if i < 14 then 301 else
    if i < 17 then 300 else
    if i < 20 then 299 else
    if i < 21 then 298 else
    if i < 23 then 297 else
    if i < 24 then 296 else
    if i < 25 then 295 else
    if i < 26 then 294 else
    if i < 27 then 292 else
    if i < 28 then 291 else
    if i < 29 then 289 else
    if i < 30 then 286 else
    if i < 31 then 283 else
    if i < 32 then 278 else
    if i < 33 then 272 else
    if i < 34 then 264 else
    if i < 35 then 252 else
    if i < 36 then 236 else
    211


set_option maxRecDepth 100000 in
private theorem upBlock₀ : TriangularThree.fast 107 61 144 = 25987514 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upSource₀ :
    source (536870912-1) (107*728803301) 61 144 (upperCap 0) = 27903880768166751 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upCheck₀ :
    check (upperCap 0) (upperHeight 0) 144 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upTop₀ :
    sumTo (fun i => (upperHeight 0 i - i) * (1 + 2*536870912*(upperHeight 0 i - i - 1))^3) 20 =
      7769059867430711786836624678336858727 := by decide +kernel

private theorem upLow₀ : sumTo (fun j => j*(1+2*536870912*(j-1))^2) (144+1) =
    123354069375935883289569480 := by decide +kernel

private theorem upCharge₀ :
    cost (2^30) 728803301 536870912 536870912 144 20 3 0 (upperHeight 0) ≤ ((2^127:ℕ):ℚ) := by
  rw [cost_eq, upTop₀, upLow₀]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem upBlock₁ : TriangularThree.fast 102 81 182 = 45362072 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upSource₁ :
    source (268435456-1) (102*482375059) 81 182 (upperCap 1) = 48707154100233327 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upCheck₁ :
    check (upperCap 1) (upperHeight 1) 182 27 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upTop₁ :
    sumTo (fun i => (upperHeight 1 i - i) * (1 + 2*268435456*(upperHeight 1 i - i - 1))^3) 27 =
      3188541492503734675809139604259344750 := by decide +kernel

private theorem upLow₁ : sumTo (fun j => j*(1+2*268435456*(j-1))^2) (182+1) =
    78769566386827297288110349 := by decide +kernel

private theorem upCharge₁ :
    cost (2^30) 482375059 268435456 268435456 182 27 3 0 (upperHeight 1) ≤ ((2^127:ℕ):ℚ) := by
  rw [cost_eq, upTop₁, upLow₁]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem upBlock₂ : TriangularThree.fast 99 97 235 = 65212266 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upSource₂ :
    source (134217728-1) (99*319679598) 97 235 (upperCap 2) = 70021137682735099 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upCheck₂ :
    check (upperCap 2) (upperHeight 2) 235 32 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upTop₂ :
    sumTo (fun i => (upperHeight 2 i - i) * (1 + 2*134217728*(upperHeight 2 i - i - 1))^3) 32 =
      1308530630565951317433980347157060253 := by decide +kernel

private theorem upLow₂ : sumTo (fun j => j*(1+2*134217728*(j-1))^2) (235+1) =
    54783472737933580377812050 := by decide +kernel

private theorem upCharge₂ :
    cost (2^30) 319679598 134217728 134217728 235 32 3 0 (upperHeight 2) ≤ ((2^127:ℕ):ℚ) := by
  rw [cost_eq, upTop₂, upLow₂]
  norm_num [dimensionSensitiveIncidenceProduct]

set_option maxRecDepth 100000 in
private theorem upBlock₃ : TriangularThree.fast 96 113 302 = 88398180 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upSource₃ :
    source (67108864-1) (96*212916712) 113 302 (upperCap 3) = 94916823440737203 := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upCheck₃ :
    check (upperCap 3) (upperHeight 3) 302 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem upTop₃ :
    sumTo (fun i => (upperHeight 3 i - i) * (1 + 2*67108864*(upperHeight 3 i - i - 1))^3) 37 =
      516997029070064534401603469823715172 := by decide +kernel

private theorem upLow₃ : sumTo (fun j => j*(1+2*67108864*(j-1))^2) (302+1) =
    37378598824094199374197433 := by decide +kernel

private theorem upCharge₃ :
    cost (2^30) 212916712 67108864 67108864 302 37 3 0 (upperHeight 3) ≤ ((2^127:ℕ):ℚ) := by
  rw [cost_eq, upTop₃, upLow₃]
  norm_num [dimensionSensitiveIncidenceProduct]

theorem upper_sound (i : Fin 4) :
    OutputSound (upper i) (2^127) (upperCap i) (upperHeight i) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      upCheck₀, upBlock₀, upSource₀, by decide, upCharge₀⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      upCheck₁, upBlock₁, upSource₁, by decide, upCharge₁⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      upCheck₂, upBlock₂, upSource₂, by decide, upCharge₂⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      upCheck₃, upBlock₃, upSource₃, by decide, upCharge₃⟩

theorem upper_errors (i : Fin 4) :
    2^30 - (upper i).A = ![344938523, 591366765, 754062226, 860825112] i ∧
      (upper i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

theorem upper_production {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := upper i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((upper_sound i).all_width dom width).trans
  have hb : 2^127 ≤ p/2^128 := (Nat.le_div_iff_mul_le (by norm_num)).mpr
    ((show 2^127 * 2^128 = (2:ℕ)^255 by norm_num).le.trans hp)
  exact_mod_cast hb

#print axioms upper_errors
#print axioms upper_production

end
end ProximityGap.StaircaseLists
