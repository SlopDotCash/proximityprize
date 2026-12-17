/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.StaircaseListBracket
import ArkLib.Research.ProximityGap.Frontier.StaircaseChargeThreshold

/-! # Field-adaptive half-rate operational list floors

Six exact staircase profiles at length `2^30`. The second improves the
previous upper-band floor by 439 errors; the other profiles exploit finer
field-size cutoffs. Each profile is valid on every injective prime-field
domain and at every width. The operational existence theorem uses smoothness.
No new floor at the BLS scalar prime itself is asserted.
-/

set_option autoImplicit false

namespace ProximityGap.StaircaseHalfAdaptive

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential
open ThirdOrderAllWidthLists ThirdOrderCappedLists StaircaseLists
open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

noncomputable section

def profile : Fin 6 → CapProfile
  | 0 => ⟨536870912, 728847584, 106, 61, 142, 20,
      25396708, 27269507625088654⟩
  | 1 => ⟨536870912, 728802862, 107, 61, 144, 20,
      25987514, 27903880754333883⟩
  | 2 => ⟨536870912, 728655930, 112, 64, 150, 21,
      32571733, 34973632083651008⟩
  | 3 => ⟨536870912, 728548366, 116, 67, 156, 22,
      39592148, 42511745340883242⟩
  | 4 => ⟨536870912, 728447983, 120, 68, 161, 22,
      44562438, 47848553577781977⟩
  | _ => ⟨536870912, 728389258, 122, 70, 164, 23,
      49738718, 53406541912948428⟩

def height : Fin 6 → ℕ → ℕ
  | 0 => fun a =>
    if a < 14 then 142 else
    if a < 16 then 141 else
    if a < 17 then 139 else
    if a < 18 then 137 else
    if a < 19 then 135 else
    129
  | 1 => fun a =>
    if a < 13 then 144 else
    if a < 15 then 143 else
    if a < 17 then 142 else
    if a < 18 then 140 else
    if a < 19 then 138 else
    134
  | 2 => fun a =>
    if a < 17 then 150 else
    if a < 18 then 149 else
    if a < 19 then 147 else
    if a < 20 then 145 else
    140
  | 3 => fun a =>
    if a < 14 then 156 else
    if a < 16 then 155 else
    if a < 17 then 154 else
    if a < 18 then 153 else
    if a < 19 then 152 else
    if a < 20 then 150 else
    if a < 21 then 146 else
    140
  | 4 => fun a =>
    if a < 17 then 161 else
    if a < 18 then 160 else
    if a < 19 then 159 else
    if a < 20 then 157 else
    if a < 21 then 154 else
    150
  | _ => fun a =>
    if a < 15 then 164 else
    if a < 17 then 163 else
    if a < 19 then 162 else
    if a < 20 then 161 else
    if a < 21 then 159 else
    if a < 22 then 155 else
    148

def cap : Fin 6 → ℕ → ℕ
  | 0 => fun t =>
    if t ≤ 129 then 20 else
    if t ≤ 135 then 18 else
    if t ≤ 137 then 17 else
    if t ≤ 139 then 16 else
    if t ≤ 141 then 15 else
    if t ≤ 142 then 13 else
    0
  | 1 => fun t =>
    if t ≤ 134 then 20 else
    if t ≤ 138 then 18 else
    if t ≤ 140 then 17 else
    if t ≤ 142 then 16 else
    if t ≤ 143 then 14 else
    if t ≤ 144 then 12 else
    0
  | 2 => fun t =>
    if t ≤ 140 then 21 else
    if t ≤ 145 then 19 else
    if t ≤ 147 then 18 else
    if t ≤ 149 then 17 else
    if t ≤ 150 then 16 else
    0
  | 3 => fun t =>
    if t ≤ 140 then 22 else
    if t ≤ 146 then 20 else
    if t ≤ 150 then 19 else
    if t ≤ 152 then 18 else
    if t ≤ 153 then 17 else
    if t ≤ 154 then 16 else
    if t ≤ 155 then 15 else
    if t ≤ 156 then 13 else
    0
  | 4 => fun t =>
    if t ≤ 150 then 22 else
    if t ≤ 154 then 20 else
    if t ≤ 157 then 19 else
    if t ≤ 159 then 18 else
    if t ≤ 160 then 17 else
    if t ≤ 161 then 16 else
    0
  | _ => fun t =>
    if t ≤ 148 then 23 else
    if t ≤ 155 then 21 else
    if t ≤ 159 then 20 else
    if t ≤ 161 then 19 else
    if t ≤ 162 then 18 else
    if t ≤ 163 then 16 else
    if t ≤ 164 then 14 else
    0

/-- Rounded once, after combining both incidence terms. -/
def budget : Fin 6 → ℕ :=
  ![159503721180699638396776682052207982881,
    170128351178418167767755282575662902079,
    212669953983265917136855074484045001889,
    255187448723402043578666492969845454316,
    297726710460495496839162958350600990637,
    329633144098004136225324310289855280275]

def highMoment : Fin 6 → ℕ :=
  ![7293006180274152072289278572766431804,
    7773362233953904780381250478632077928,
    9694837989069443737772092324728277865,
    11613491124527706313926456975065877590,
    13528161281990262539916299368287702230,
    14964162168210919373281659370812214680]

def lowMoment : Fin 6 → ℕ :=
  ![116634718331476853787731881,
    123354069375935883289569480,
    145261653222452732362763325,
    169965336889610437750960086,
    192852131557626322857505521,
    207649060495157056587707610]

/-- Exact sufficient field order for the corresponding profile. -/
def fieldCut (i : Fin 6) : ℕ := budget i * 2^128

/-- Convenient, slightly larger cutoffs. -/
def simpleCut : Fin 6 → ℕ :=
  ![15*2^251, 2^255, 5*2^253, 3*2^254, 7*2^253, 31*2^251]

def safeErrors (i : Fin 6) : ℕ := 2^30 - (profile i).A

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem block0 : TriangularThree.fast 106 61 142 = 25396708 := by
  decide +kernel

private theorem source0 :
    source (536870912-1) (106*728847584) 61 142 (cap 0) = 27269507625088654 := by
  decide +kernel

private theorem clip0 : check (cap 0) (height 0) 142 20 = true := by
  decide +kernel

private theorem high0 :
    sumTo (fun a => (height 0 a - a) * (1 + 2*536870912*(height 0 a - a - 1))^3) 20 =
      7293006180274152072289278572766431804 := by decide +kernel

private theorem low0 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (142+1) =
      116634718331476853787731881 := by decide +kernel

private theorem charge0 :
    cost (2^30) 728847584 536870912 536870912 142 20 3 0 (height 0) ≤ (budget 0 : ℚ) := by
  rw [cost_eq, high0, low0]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]


private theorem block1 : TriangularThree.fast 107 61 144 = 25987514 := by
  decide +kernel

private theorem source1 :
    source (536870912-1) (107*728802862) 61 144 (cap 1) = 27903880754333883 := by
  decide +kernel

private theorem clip1 : check (cap 1) (height 1) 144 20 = true := by
  decide +kernel

private theorem high1 :
    sumTo (fun a => (height 1 a - a) * (1 + 2*536870912*(height 1 a - a - 1))^3) 20 =
      7773362233953904780381250478632077928 := by decide +kernel

private theorem low1 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (144+1) =
      123354069375935883289569480 := by decide +kernel

private theorem charge1 :
    cost (2^30) 728802862 536870912 536870912 144 20 3 0 (height 1) ≤ (budget 1 : ℚ) := by
  rw [cost_eq, high1, low1]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]


private theorem block2 : TriangularThree.fast 112 64 150 = 32571733 := by
  decide +kernel

private theorem source2 :
    source (536870912-1) (112*728655930) 64 150 (cap 2) = 34973632083651008 := by
  decide +kernel

private theorem clip2 : check (cap 2) (height 2) 150 21 = true := by
  decide +kernel

private theorem high2 :
    sumTo (fun a => (height 2 a - a) * (1 + 2*536870912*(height 2 a - a - 1))^3) 21 =
      9694837989069443737772092324728277865 := by decide +kernel

private theorem low2 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (150+1) =
      145261653222452732362763325 := by decide +kernel

private theorem charge2 :
    cost (2^30) 728655930 536870912 536870912 150 21 3 0 (height 2) ≤ (budget 2 : ℚ) := by
  rw [cost_eq, high2, low2]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]


private theorem block3 : TriangularThree.fast 116 67 156 = 39592148 := by
  decide +kernel

private theorem source3 :
    source (536870912-1) (116*728548366) 67 156 (cap 3) = 42511745340883242 := by
  decide +kernel

private theorem clip3 : check (cap 3) (height 3) 156 22 = true := by
  decide +kernel

private theorem high3 :
    sumTo (fun a => (height 3 a - a) * (1 + 2*536870912*(height 3 a - a - 1))^3) 22 =
      11613491124527706313926456975065877590 := by decide +kernel

private theorem low3 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (156+1) =
      169965336889610437750960086 := by decide +kernel

private theorem charge3 :
    cost (2^30) 728548366 536870912 536870912 156 22 3 0 (height 3) ≤ (budget 3 : ℚ) := by
  rw [cost_eq, high3, low3]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]


private theorem block4 : TriangularThree.fast 120 68 161 = 44562438 := by
  decide +kernel

private theorem source4 :
    source (536870912-1) (120*728447983) 68 161 (cap 4) = 47848553577781977 := by
  decide +kernel

private theorem clip4 : check (cap 4) (height 4) 161 22 = true := by
  decide +kernel

private theorem high4 :
    sumTo (fun a => (height 4 a - a) * (1 + 2*536870912*(height 4 a - a - 1))^3) 22 =
      13528161281990262539916299368287702230 := by decide +kernel

private theorem low4 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (161+1) =
      192852131557626322857505521 := by decide +kernel

private theorem charge4 :
    cost (2^30) 728447983 536870912 536870912 161 22 3 0 (height 4) ≤ (budget 4 : ℚ) := by
  rw [cost_eq, high4, low4]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]


private theorem block5 : TriangularThree.fast 122 70 164 = 49738718 := by
  decide +kernel

private theorem source5 :
    source (536870912-1) (122*728389258) 70 164 (cap 5) = 53406541912948428 := by
  decide +kernel

private theorem clip5 : check (cap 5) (height 5) 164 23 = true := by
  decide +kernel

private theorem high5 :
    sumTo (fun a => (height 5 a - a) * (1 + 2*536870912*(height 5 a - a - 1))^3) 23 =
      14964162168210919373281659370812214680 := by decide +kernel

private theorem low5 :
    sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) (164+1) =
      207649060495157056587707610 := by decide +kernel

private theorem charge5 :
    cost (2^30) 728389258 536870912 536870912 164 23 3 0 (height 5) ≤ (budget 5 : ℚ) := by
  rw [cost_eq, high5, low5]
  apply (StaircaseChargeThreshold.charge_le_iff _ _ _ _ _ _).mpr
  norm_num [StaircaseChargeThreshold.numerator, StaircaseChargeThreshold.denominator, budget]

theorem sound (i : Fin 6) : OutputSound (profile i) (budget i) (cap i) (height i) := by
  fin_cases i
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip0, block0, source0, by decide, charge0⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip1, block1, source1, by decide, charge1⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip2, block2, source2, by decide, charge2⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip3, block3, source3, by decide, charge3⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip4, block4, source4, by decide, charge4⟩
  · exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      clip5, block5, source5, by decide, charge5⟩

/-- The listed budget is the exact ceiling of the certified rational charge. -/
theorem budget_exact (i : Fin 6) :
    budget i = StaircaseChargeThreshold.requiredBudget (2^30) (profile i).A
      536870912 (highMoment i) (lowMoment i) := by
  fin_cases i <;> decide +kernel

/-- This is an exact cutoff for this certificate, not for the true list threshold. -/
theorem charge_field_iff (i : Fin 6) (q : ℕ) :
    cost (2^30) (profile i).A 536870912 536870912 (profile i).v (profile i).c
      3 0 (height i) ≤ (q / 2^128 : ℕ) ↔ fieldCut i ≤ q := by
  have hm :
      sumTo (fun a => (height i a - a) * (1 + 2*536870912*(height i a - a - 1))^3)
        (profile i).c = highMoment i ∧
      sumTo (fun j => j*(1 + 2*536870912*(j-1))^2) ((profile i).v+1) = lowMoment i := by
    fin_cases i
    · exact ⟨high0, low0⟩
    · exact ⟨high1, low1⟩
    · exact ⟨high2, low2⟩
    · exact ⟨high3, low3⟩
    · exact ⟨high4, low4⟩
    · exact ⟨high5, low5⟩
  rw [cost_eq, hm.1, hm.2, StaircaseChargeThreshold.charge_le_field_iff,
    ← budget_exact]
  rfl

theorem fieldCut_le_simpleCut (i : Fin 6) : fieldCut i ≤ simpleCut i := by
  fin_cases i <;> decide

theorem error_counts (i : Fin 6) :
    safeErrors i + 1 = ![344894241, 344938963, 345085895, 345193459, 345293842, 345352567] i := by
  fin_cases i <;> decide

variable {p : ℕ} [Fact p.Prime]

/-- Closed-radius safety on every injected domain, with the actual sponsor budget. -/
theorem safe (i : Fin 6) (hp : fieldCut i ≤ p)
    (D : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2^30)) 0) : Set (Fin (2^30) → ZMod p)))
        ((gridPt (ι := Fin (2^30)) (safeErrors i) : ℝ≥0) : ℝ) ≤
          ((p / 2^128 : ℕ) : ℕ∞) := by
  have hk : prizeDimension (ι := Fin (2^30)) 0 = (profile i).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases i <;> decide
  rw [hk, safeErrors, SponsorRegimeBracketV2.grid_real30 (sound i).An rfl]
  apply ((sound i).all_width D width).trans
  have hb : budget i ≤ p / 2^128 := (Nat.le_div_iff_mul_le (by decide)).mpr hp
  exact_mod_cast hb

/-- Every returned first failure is beyond the profile's closed safe radius. -/
theorem floor_of_answer (i : Fin 6) (hp : fieldCut i ≤ p)
    (D : Fin (2^30) ↪ ZMod p) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2^30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2^30)) 0) width = some e) :
    safeErrors i + 1 ≤ e.val := by
  exact SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le 0)
    (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
    (safe i hp D width) he

/-- Automatically retain the strongest available new or previously certified floor. -/
def adaptiveFloor (p : ℕ) : ℕ :=
  max (StaircaseListBracket.safeErrors p 0 + 1)
    ((Finset.univ.filter fun i : Fin 6 => fieldCut i ≤ p).sup fun i => safeErrors i + 1)

/-- Unconditional operational bracket throughout the sponsor BLS-to-256 regime.
The upper endpoint is inherited; this theorem improves only the lower endpoint. -/
theorem bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2^30)) 0) width = some e ∧
      adaptiveFloor p ≤ e.val ∧ e.val ≤ StaircaseListBracket.ceiling p 0 := by
  obtain ⟨e, he, hl, hu⟩ := StaircaseListBracket.bracket hlo hhi D 0 width
  refine ⟨e, he, max_le hl ?_, hu⟩
  apply Finset.sup_le
  intro i hi
  exact floor_of_answer i (Finset.mem_filter.mp hi).2 D width he

/-- The whole upper half of the field range gains at least 439 errors. -/
theorem upper_band_gain (hp : 2^255 ≤ p) :
    344938963 ≤ adaptiveFloor p := by
  have hcut : fieldCut 1 ≤ p := (fieldCut_le_simpleCut 1).trans hp
  have hsup : safeErrors 1 + 1 ≤
      (Finset.univ.filter fun i : Fin 6 => fieldCut i ≤ p).sup (fun i => safeErrors i + 1) :=
    Finset.le_sup (f := fun i : Fin 6 => safeErrors i + 1)
      (s := Finset.univ.filter fun i : Fin 6 => fieldCut i ≤ p)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (1 : Fin 6), hcut⟩)
  exact (show 344938963 = safeErrors 1 + 1 by decide).le.trans
    (hsup.trans (le_max_right _ _))


/-- Explicit first-failure floors at the six convenient field cutoffs. -/
theorem simple_bracket (i : Fin 6) (hp : simpleCut i ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2^30)) 0) width = some e ∧
      ![344894241, 344938963, 345085895, 345193459, 345293842, 345352567] i ≤ e.val := by
  have hlo : BlsScalarSubgroup.P ≤ simpleCut i := by fin_cases i <;> decide
  obtain ⟨e, he, _, _⟩ := StaircaseListBracket.bracket (hlo.trans hp) hhi D 0 width
  refine ⟨e, he, ?_⟩
  rw [← error_counts]
  exact floor_of_answer i ((fieldCut_le_simpleCut i).trans hp) D width he

/-- The original BLS endpoint is retained, not improved by these six profiles. -/
theorem bls_floor_unchanged : adaptiveFloor BlsScalarSubgroup.P = 344871287 := by
  decide +kernel

#print axioms sound
#print axioms budget_exact
#print axioms charge_field_iff
#print axioms fieldCut_le_simpleCut
#print axioms error_counts
#print axioms safe
#print axioms floor_of_answer
#print axioms bracket
#print axioms upper_band_gain
#print axioms simple_bracket
#print axioms bls_floor_unchanged

end
end ProximityGap.StaircaseHalfAdaptive
