/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket

/-! # Coupled degree exchanges at the three lower prize rates

Six explicit staircase supports improve the operational list floors.
Rows 0–2 use the BLS scalar prime as field lower bound; rows 3–5 use `2^255`.
The rates in each group are one quarter, one eighth and one sixteenth.
All arithmetic is checked by the kernel. The geometric list theorem is
`StaircaseLists.OutputSound.all_width`; no external rank input is assumed.
-/
set_option autoImplicit false

namespace ProximityGap.LowerRateExchange

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists
open StaircaseLists Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

noncomputable section

/-- Explicit interpolation parameters, with recomputed source counts. -/
def profile : Fin 6 → CapProfile
  | 0 => ⟨268435456, 482450056, 100, 79, 179, 26, 40700214, 43701522217108215⟩
  | 1 => ⟨134217728, 319748565, 97, 95, 230, 31, 58989066, 63339027634717880⟩
  | 2 => ⟨67108864, 212980414, 93, 110, 294, 36, 76655870, 82308613872672762⟩
  | 3 => ⟨268435456, 482374739, 102, 81, 182, 27, 45362072, 48707153939958591⟩
  | 4 => ⟨134217728, 319679475, 99, 97, 235, 32, 65212266, 70021137757610295⟩
  | _ => ⟨67108864, 212916531, 96, 113, 302, 37, 88398180, 94916823708392892⟩

/-- Degree ceiling for each successive derivative in the third jet. -/
def height : Fin 6 → ℕ → ℕ
  | 0 => fun a =>
    if a < 8 then 179 else
    if a < 16 then 178 else
    if a < 18 then 177 else
    if a < 20 then 176 else
    if a < 21 then 175 else
    if a < 22 then 174 else
    if a < 23 then 172 else
    if a < 24 then 167 else
    if a < 25 then 164 else
    154
  | 1 => fun a =>
    if a < 8 then 230 else
    if a < 16 then 229 else
    if a < 19 then 228 else
    if a < 21 then 227 else
    if a < 22 then 226 else
    if a < 23 then 225 else
    if a < 25 then 224 else
    if a < 26 then 221 else
    if a < 27 then 219 else
    if a < 28 then 216 else
    if a < 29 then 211 else
    if a < 30 then 203 else
    193
  | 2 => fun a =>
    if a < 6 then 294 else
    if a < 16 then 293 else
    if a < 21 then 292 else
    if a < 23 then 291 else
    if a < 25 then 290 else
    if a < 26 then 289 else
    if a < 27 then 288 else
    if a < 28 then 287 else
    if a < 29 then 285 else
    if a < 30 then 284 else
    if a < 31 then 280 else
    if a < 32 then 276 else
    if a < 33 then 272 else
    if a < 34 then 262 else
    if a < 35 then 251 else
    237
  | 3 => fun a =>
    if a < 14 then 182 else
    if a < 18 then 181 else
    if a < 20 then 180 else
    if a < 21 then 179 else
    if a < 22 then 178 else
    if a < 23 then 176 else
    if a < 24 then 172 else
    if a < 25 then 169 else
    if a < 26 then 161 else
    147
  | 4 => fun a =>
    if a < 1 then 235 else
    if a < 13 then 234 else
    if a < 18 then 233 else
    if a < 21 then 232 else
    if a < 23 then 231 else
    if a < 24 then 230 else
    if a < 25 then 229 else
    if a < 26 then 227 else
    if a < 27 then 225 else
    if a < 28 then 222 else
    if a < 29 then 216 else
    if a < 30 then 211 else
    if a < 31 then 200 else
    186
  | _ => fun a =>
    if a < 9 then 302 else
    if a < 14 then 301 else
    if a < 17 then 300 else
    if a < 20 then 299 else
    if a < 21 then 298 else
    if a < 23 then 297 else
    if a < 24 then 296 else
    if a < 25 then 295 else
    if a < 26 then 294 else
    if a < 27 then 292 else
    if a < 28 then 290 else
    if a < 29 then 288 else
    if a < 30 then 285 else
    if a < 31 then 283 else
    if a < 32 then 278 else
    if a < 33 then 272 else
    if a < 34 then 263 else
    if a < 35 then 252 else
    if a < 36 then 236 else
    219

/-- Inverse staircase: allowed third-jet degree at each total degree. -/
def cap : Fin 6 → ℕ → ℕ
  | 0 => fun t =>
    if t ≤ 154 then 26 else
    if t ≤ 164 then 24 else
    if t ≤ 167 then 23 else
    if t ≤ 172 then 22 else
    if t ≤ 174 then 21 else
    if t ≤ 175 then 20 else
    if t ≤ 176 then 19 else
    if t ≤ 177 then 17 else
    if t ≤ 178 then 15 else
    7
  | 1 => fun t =>
    if t ≤ 193 then 31 else
    if t ≤ 203 then 29 else
    if t ≤ 211 then 28 else
    if t ≤ 216 then 27 else
    if t ≤ 219 then 26 else
    if t ≤ 221 then 25 else
    if t ≤ 224 then 24 else
    if t ≤ 225 then 22 else
    if t ≤ 226 then 21 else
    if t ≤ 227 then 20 else
    if t ≤ 228 then 18 else
    if t ≤ 229 then 15 else
    7
  | 2 => fun t =>
    if t ≤ 237 then 36 else
    if t ≤ 251 then 34 else
    if t ≤ 262 then 33 else
    if t ≤ 272 then 32 else
    if t ≤ 276 then 31 else
    if t ≤ 280 then 30 else
    if t ≤ 284 then 29 else
    if t ≤ 285 then 28 else
    if t ≤ 287 then 27 else
    if t ≤ 288 then 26 else
    if t ≤ 289 then 25 else
    if t ≤ 290 then 24 else
    if t ≤ 291 then 22 else
    if t ≤ 292 then 20 else
    if t ≤ 293 then 15 else
    5
  | 3 => fun t =>
    if t ≤ 147 then 27 else
    if t ≤ 161 then 25 else
    if t ≤ 169 then 24 else
    if t ≤ 172 then 23 else
    if t ≤ 176 then 22 else
    if t ≤ 178 then 21 else
    if t ≤ 179 then 20 else
    if t ≤ 180 then 19 else
    if t ≤ 181 then 17 else
    13
  | 4 => fun t =>
    if t ≤ 186 then 32 else
    if t ≤ 200 then 30 else
    if t ≤ 211 then 29 else
    if t ≤ 216 then 28 else
    if t ≤ 222 then 27 else
    if t ≤ 225 then 26 else
    if t ≤ 227 then 25 else
    if t ≤ 229 then 24 else
    if t ≤ 230 then 23 else
    if t ≤ 231 then 22 else
    if t ≤ 232 then 20 else
    if t ≤ 233 then 17 else
    if t ≤ 234 then 12 else
    0
  | _ => fun t =>
    if t ≤ 219 then 37 else
    if t ≤ 236 then 35 else
    if t ≤ 252 then 34 else
    if t ≤ 263 then 33 else
    if t ≤ 272 then 32 else
    if t ≤ 278 then 31 else
    if t ≤ 283 then 30 else
    if t ≤ 285 then 29 else
    if t ≤ 288 then 28 else
    if t ≤ 290 then 27 else
    if t ≤ 292 then 26 else
    if t ≤ 294 then 25 else
    if t ≤ 295 then 24 else
    if t ≤ 296 then 23 else
    if t ≤ 297 then 22 else
    if t ≤ 298 then 20 else
    if t ≤ 299 then 19 else
    if t ≤ 300 then 16 else
    if t ≤ 301 then 13 else
    8

/-- Field lower bound for each row. -/
def fieldFloor (i : Fin 6) : ℕ := if i.val < 3 then BlsScalarSubgroup.P else 2^255

/-- Integer list budget used by the certificate. -/
def budget (i : Fin 6) : ℕ := if i.val < 3 then blsBudget else 2^127

/-- Index in the sponsor's four-rate ordering. -/
def rate : Fin 6 → Fin 4 := ![1, 2, 3, 1, 2, 3]

/-- Inclusive lower bounds on the first failing integer error count. -/
def firstFloor : Fin 6 → ℕ := ![591291769, 753993260, 860761411, 591367086, 754062350, 860825294]

set_option maxRecDepth 100000 in
private theorem source_0 :
    source (268435456-1) (100*482450056) 79 179 (cap 0) = 43701522217108215 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_0 : check (cap 0) (height 0) 179 26 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_0 :
    sumTo (fun a => (height 0 a - a) *
      (1 + 2*268435456*(height 0 a - a - 1))^3) 26 =
        2892173137638415353138132961730760851 := by decide +kernel

private theorem low_0 :
    sumTo (fun t => t*(1+2*268435456*(t-1))^2) (179+1) =
      73698359867743056408100590 := by decide +kernel

private theorem charge_0 :
    cost (2^30) 482450056 268435456 268435456 179 26 3 0 (height 0) ≤
      (blsBudget : ℚ) := by
  rw [cost_eq, top_0, low_0]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]


set_option maxRecDepth 100000 in
private theorem source_1 :
    source (134217728-1) (97*319748565) 95 230 (cap 1) = 63339027634717880 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_1 : check (cap 1) (height 1) 230 31 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_1 :
    sumTo (fun a => (height 1 a - a) *
      (1 + 2*134217728*(height 1 a - a - 1))^3) 31 =
        1186621649110208296033050216200411499 := by decide +kernel

private theorem low_1 :
    sumTo (fun t => t*(1+2*134217728*(t-1))^2) (230+1) =
      50264601944513515471529925 := by decide +kernel

private theorem charge_1 :
    cost (2^30) 319748565 134217728 134217728 230 31 3 0 (height 1) ≤
      (blsBudget : ℚ) := by
  rw [cost_eq, top_1, low_1]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]


set_option maxRecDepth 100000 in
private theorem source_2 :
    source (67108864-1) (93*212980414) 110 294 (cap 2) = 82308613872672762 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_2 : check (cap 2) (height 2) 294 36 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_2 :
    sumTo (fun a => (height 2 a - a) *
      (1 + 2*67108864*(height 2 a - a - 1))^3) 36 =
        468905829877529168347045943528400353 := by decide +kernel

private theorem low_2 :
    sumTo (fun t => t*(1+2*67108864*(t-1))^2) (294+1) =
      33570526980475960615283045 := by decide +kernel

private theorem charge_2 :
    cost (2^30) 212980414 67108864 67108864 294 36 3 0 (height 2) ≤
      (blsBudget : ℚ) := by
  rw [cost_eq, top_2, low_2]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]


set_option maxRecDepth 100000 in
private theorem source_3 :
    source (268435456-1) (102*482374739) 81 182 (cap 3) = 48707153939958591 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_3 : check (cap 3) (height 3) 182 27 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_3 :
    sumTo (fun a => (height 3 a - a) *
      (1 + 2*268435456*(height 3 a - a - 1))^3) 27 =
        3189977100928319586961084794978439535 := by decide +kernel

private theorem low_3 :
    sumTo (fun t => t*(1+2*268435456*(t-1))^2) (182+1) =
      78769566386827297288110349 := by decide +kernel

private theorem charge_3 :
    cost (2^30) 482374739 268435456 268435456 182 27 3 0 (height 3) ≤
      ((2^127:ℕ) : ℚ) := by
  rw [cost_eq, top_3, low_3]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]


set_option maxRecDepth 100000 in
private theorem source_4 :
    source (134217728-1) (99*319679475) 97 235 (cap 4) = 70021137757610295 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_4 : check (cap 4) (height 4) 235 32 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_4 :
    sumTo (fun a => (height 4 a - a) *
      (1 + 2*134217728*(height 4 a - a - 1))^3) 32 =
        1308723220534337234822092653762452128 := by decide +kernel

private theorem low_4 :
    sumTo (fun t => t*(1+2*134217728*(t-1))^2) (235+1) =
      54783472737933580377812050 := by decide +kernel

private theorem charge_4 :
    cost (2^30) 319679475 134217728 134217728 235 32 3 0 (height 4) ≤
      ((2^127:ℕ) : ℚ) := by
  rw [cost_eq, top_4, low_4]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]


set_option maxRecDepth 100000 in
private theorem source_5 :
    source (67108864-1) (96*212916531) 113 302 (cap 5) = 94916823708392892 := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem check_5 : check (cap 5) (height 5) 302 37 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem top_5 :
    sumTo (fun a => (height 5 a - a) *
      (1 + 2*67108864*(height 5 a - a - 1))^3) 37 =
        517054089092138516605384869520877417 := by decide +kernel

private theorem low_5 :
    sumTo (fun t => t*(1+2*67108864*(t-1))^2) (302+1) =
      37378598824094199374197433 := by decide +kernel

private theorem charge_5 :
    cost (2^30) 212916531 67108864 67108864 302 37 3 0 (height 5) ≤
      ((2^127:ℕ) : ℚ) := by
  rw [cost_eq, top_5, low_5]
  norm_num [dimensionSensitiveIncidenceProduct, blsBudget]

/-- Every listed row discharges the actual interpolation and list-counting hypotheses. -/
theorem sound (i : Fin 6) : OutputSound (profile i) (budget i) (cap i) (height i) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_0, (certified_sound 1).block, source_0, by decide, charge_0⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_1, (certified_sound 2).block, source_1, by decide, charge_1⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_2, (certified_sound 3).block, source_2, by decide, charge_2⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_3, (upper_sound 1).block, source_3, by decide, charge_3⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_4, (upper_sound 2).block, source_4, by decide, charge_4⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      check_5, (upper_sound 3).block, source_5, by decide, charge_5⟩

set_option maxRecDepth 100000 in
/-- These fixed supports fail the sufficient dimension test one agreement lower.
This is a limitation of the six certificates, not a failure witness for a list. -/
theorem predecessor_source (i : Fin 6) :
    source ((profile i).k-1) ((profile i).m*((profile i).A-1))
      (profile i).W (profile i).v (cap i) ≤ 2^30*(profile i).r := by
  fin_cases i <;> decide +kernel

theorem budget_eq (i : Fin 6) : budget i = fieldFloor i / 2^128 := by
  fin_cases i <;> norm_num [budget, fieldFloor, blsBudget, BlsScalarSubgroup.P]

theorem counts (i : Fin 6) :
    2^30 - (profile i).A + 1 = firstFloor i ∧
    prizeDimension (ι := Fin (2^30)) (rate i) = (profile i).k := by
  simp only [prizeDimension, Fintype.card_fin]
  fin_cases i <;> decide

/-- Gains over the corresponding existing staircase profiles, in integer errors. -/
theorem gains (i : Fin 6) :
    (if i.val < 3 then 2^30 - (certified (rate i)).A
      else 2^30 - (upper (rate i)).A) + 1 + ![467, 304, 62, 320, 123, 181] i =
        firstFloor i := by
  fin_cases i <;> decide

/-- Closed-ball safety for every injected domain and every interleaving width. -/
theorem production {p : ℕ} [Fact p.Prime] (i : Fin 6) (hp : fieldFloor i ≤ p)
    (D : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (profile i).k : Set (Fin (2^30) → ZMod p)))
      (1-((profile i).A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((sound i).all_width D width).trans
  rw [budget_eq]
  exact_mod_cast Nat.div_le_div_right hp

/-- Operational first-failure bounds for the supplied smooth domain, at tolerance `2^-128`.
The upper endpoints are the existing failure witnesses; only the lower endpoints change. -/
theorem bracket {p : ℕ} [Fact p.Prime] (i : Fin 6)
    (hlo : fieldFloor i ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2^30)) (rate i)) width = some e ∧
      firstFloor i ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p (rate i) := by
  have hb : BlsScalarSubgroup.P ≤ fieldFloor i := by
    fin_cases i <;> norm_num [fieldFloor, BlsScalarSubgroup.P]
  obtain ⟨e, he, _, hub⟩ := StaircaseListBracket.bracket (hb.trans hlo) hhi D (rate i) width
  have ha : 2^30 - (profile i).A ≤ Fintype.card (Fin (2^30)) := by
    rw [Fintype.card_fin]
    exact Nat.sub_le _ _
  have hs : Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2^30)) (rate i)) :
        Set (Fin (2^30) → ZMod p)))
      ((gridPt (ι := Fin (2^30)) (2^30 - (profile i).A) : ℝ≥0) : ℝ) ≤
        ((p/2^128:ℕ):ℕ∞) := by
    rw [(counts i).2, SponsorRegimeBracketV2.grid_real30 (sound i).An rfl]
    exact production i hlo D width
  have hl := SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le (rate i))
    ha hs he
  rw [(counts i).1] at hl
  exact ⟨e, he, hl, hub⟩

#print axioms sound
#print axioms predecessor_source
#print axioms counts
#print axioms gains
#print axioms production
#print axioms bracket

end
end ProximityGap.LowerRateExchange
