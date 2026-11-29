/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracketV2
import ArkLib.Research.ProximityGap.Frontier.ThirdOrderCappedLists
import ArkLib.Research.ProximityGap.Frontier.SecondOrderSponsorLists

/-! # Sponsor-regime brackets, third version

This file raises every list floor of `SponsorRegimeBracketV2` and keeps every other endpoint
(the list and MCA ceilings and the MCA floors).

* **List floors, `P_BLS ≤ p`.** The capped and truncated order-three bound
  `ThirdOrderCappedLists.bls_production` replaces `ThirdOrderAllWidthLists.bls_production`. The
  first failing list count is at least `344324637`, `590526858`, `753349118`, `859955370` in rate
  order (it was `343717678`, `589792335`, `752465496`, `858958761`).
* **List floors, `2^255 ≤ p`.** `ThirdOrderCappedLists.production_budget`: `344383242`,
  `590607529`, `753414015`, `860010728` (it was `343791977`, `589897483`, `752565292`,
  `859049194`).
* **List floors, `2^224 ≤ p`.** The order-two bound `SecondOrderSponsorLists.production_budget`
  at multiplicities `300, 256, 240, 220`: `340677307`, `583726648`, `745667915`, `852782124` (it
  was `338952193`, `581959681`, `743964673`, `850657281`).
* **List floors, `2^246 ≤ p`.** The same order-two floors at rates `1/2, 1/4, 1/8`. At rate
  `1/16` the capped order-three profile `ThirdOrderCappedLists.production246` (budget `2^118`)
  gives `853449478`. At the budget `2^118` capped order three stays below order two at the other
  three rates. At the budgets `2^120` and `2^122` (`p ≥ 2^248`, `p ≥ 2^250`) it would beat order
  two at more rates (computed in `docs/research/proximity-gap/fourth-order-list-bounds.md`); no
  floor for those classes is formalised here.

The order-three gains come from two kernel-checked facts. Only `⌊W/3⌋` separant stages can have
order three (`TieredSeparantLists.chain_sum_le_tiered`). On the support with `b₃ ≤ c` and jet
degree at most `v` only `c` can, and one origin rank still bounds every site
(`CappedPartitionSupport`). Order four is not used: an order-four stage of jet weight at least
`j₀ = 4, 7, 10, 17` costs more than `2^128` (`FourthOrderListObstruction.order_four_exceeds`).
Order-four profiles of smaller jet degree fit the budget but certify fewer errors than order three
(computed, not formalised).

## Main statements

* `bls_bracket_v3`: for every prime `P_BLS ≤ p < 2^256`, smooth `D : Fin (2^30) ↪ ZMod p`, every
  rate and every positive width, the list answer lies in `[blsListFloor j, listCeiling j]` and
  the MCA answer in `[blsMcaFloor j, mcaCeiling j]`.
* `prime246_bracket_v3`: the same for `2^246 ≤ p < 2^256` with the list floors `listFloor246`
  and the MCA floors `mcaFloor246`.
* `prime224_list_bracket_v3`: the list bracket `[listFloor224 j, listCeiling j]` for every
  prime `2^224 ≤ p < 2^256`.
* `prime255_bracket_v3`: the same for `2^255 ≤ p < 2^256` with the list floors `listFloor255`.
* `bls_field_bracket_v3`, `domain30_bracket_v3`: the BLS field and its explicit smooth domain.
* `improvement_v3`, `gain_v3`, `safe_beyond_johnson_v3`: the endpoint arithmetic.
-/

set_option autoImplicit false

namespace ProximityGap.SponsorRegimeBracketV3

open Code CoreDefinitions ProximityPrize Finset
open scoped NNReal ENNReal BigOperators
open SponsorRegimeBracketV2 (listCeiling mcaCeiling list_ceiling_v2 grid_real30)

/-! ### Endpoints at length `2^30`, in rate order `1/2, 1/4, 1/8, 1/16` -/

/-- Largest list error counts certified safe for every prime `P_BLS ≤ p` (capped and truncated
order three). -/
def blsListSafeErrors : Fin 4 → ℕ := ![344324636, 590526857, 753349117, 859955369]

/-- Lower endpoints for the first failing list count, for every prime `P_BLS ≤ p`. -/
def blsListFloor : Fin 4 → ℕ := ![344324637, 590526858, 753349118, 859955370]

/-- Largest list error counts certified safe for every prime `2^255 ≤ p` (capped and truncated
order three, budget `2^127`). -/
def listSafeErrors255 : Fin 4 → ℕ := ![344383241, 590607528, 753414014, 860010727]

/-- Lower endpoints for the first failing list count, for every prime `2^255 ≤ p`. -/
def listFloor255 : Fin 4 → ℕ := ![344383242, 590607529, 753414015, 860010728]

/-- Largest list error counts certified safe for every prime `2^246 ≤ p`: order two at large
multiplicity (budget `2^96`) at rates `1/2, 1/4, 1/8`, capped order three (budget `2^118`) at
rate `1/16`. -/
def listSafeErrors246 : Fin 4 → ℕ := ![340677306, 583726647, 745667914, 853449477]

/-- Lower endpoints for the first failing list count, for every prime `2^246 ≤ p`. -/
def listFloor246 : Fin 4 → ℕ := ![340677307, 583726648, 745667915, 853449478]

/-- Largest list error counts certified safe for every prime `2^224 ≤ p` (order two at large
multiplicity, budget `2^96`). -/
def listSafeErrors224 : Fin 4 → ℕ := ![340677306, 583726647, 745667914, 852782123]

/-- Lower endpoints for the first failing list count, for every prime `2^224 ≤ p`. -/
def listFloor224 : Fin 4 → ℕ := ![340677307, 583726648, 745667915, 852782124]

theorem blsListFloor_eq (j : Fin 4) : blsListFloor j = blsListSafeErrors j + 1 := by
  fin_cases j <;> rfl

theorem listFloor255_eq (j : Fin 4) : listFloor255 j = listSafeErrors255 j + 1 := by
  fin_cases j <;> rfl

theorem listFloor246_eq (j : Fin 4) : listFloor246 j = listSafeErrors246 j + 1 := by
  fin_cases j <;> rfl

theorem listFloor224_eq (j : Fin 4) : listFloor224 j = listSafeErrors224 j + 1 := by
  fin_cases j <;> rfl

/-- What changed against `SponsorRegimeBracketV2`: every list floor rises, and the floors are
ordered by field size. -/
theorem improvement_v3 (j : Fin 4) :
    SponsorRegimeBracketV2.blsListFloor j < blsListFloor j ∧
    SponsorRegimeBracketV2.listFloor255 j < listFloor255 j ∧
    SponsorRegimeBracket.listFloor j < listFloor224 j ∧
    listFloor224 j ≤ listFloor246 j ∧ listFloor246 j < blsListFloor j ∧
    blsListFloor j < listFloor255 j := by
  fin_cases j <;> decide

/-- The gains in errors over `SponsorRegimeBracketV2` (whose `2^246` list floors were
`SponsorRegimeBracket.listFloor`). -/
theorem gain_v3 (j : Fin 4) :
    blsListFloor j = SponsorRegimeBracketV2.blsListFloor j + ![606959, 734523, 883622, 996609] j ∧
    listFloor255 j = SponsorRegimeBracketV2.listFloor255 j + ![591265, 710046, 848723, 961534] j ∧
    listFloor246 j =
      SponsorRegimeBracket.listFloor j + ![1725114, 1766967, 1703242, 2792197] j ∧
    listFloor224 j =
      SponsorRegimeBracket.listFloor j + ![1725114, 1766967, 1703242, 2124843] j := by
  fin_cases j <;> decide

/-- Every new certified safe count lies beyond the Johnson count at length `n = 2^30`. -/
theorem safe_beyond_johnson_v3 (j : Fin 4) :
    (2 ^ 30 - blsListSafeErrors j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - listSafeErrors255 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - listSafeErrors246 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - listSafeErrors224 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

/-! ### Safety side -/

section Prize

variable {p : ℕ} [Fact p.Prime]

/-- Capped order-three list safety at the four rates, at every width, for `P_BLS ≤ p`. -/
theorem list_safe_bls3 (hlo : BlsScalarSubgroup.P ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (blsListSafeErrors j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := ThirdOrderCappedLists.bls_production hlo j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = (ThirdOrderCappedLists.blsProfiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (blsListSafeErrors j) : ℝ≥0) : ℝ) =
      1 - ((ThirdOrderCappedLists.blsProfiles j).A : ℝ) / 2 ^ 30 :=
    grid_real30 (ThirdOrderCappedLists.bls_sound j).An
      (ThirdOrderCappedLists.bls_errors j).1.symm
  rw [hk, hr]
  exact h

/-- Capped order-three list safety at the four rates, at every width, for `2^255 ≤ p`. -/
theorem list_safe_255_3 (hp : 2 ^ 255 ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors255 j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := ThirdOrderCappedLists.production_budget hp j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = (ThirdOrderCappedLists.profiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors255 j) : ℝ≥0) : ℝ) =
      1 - ((ThirdOrderCappedLists.profiles j).A : ℝ) / 2 ^ 30 :=
    grid_real30 (ThirdOrderCappedLists.sound j).An (ThirdOrderCappedLists.errors j).1.symm
  rw [hk, hr]
  exact h

/-- Order-two list safety at the four rates, at every width, for `2^224 ≤ p`. -/
theorem list_safe_224 (hp : 2 ^ 224 ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors224 j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := SecondOrderSponsorLists.production_budget hp j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j = (SecondOrderSponsorLists.profiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors224 j) : ℝ≥0) : ℝ) =
      1 - ((SecondOrderSponsorLists.profiles j).A : ℝ) / 2 ^ 30 :=
    grid_real30 (SecondOrderSponsorLists.sound j).An (SecondOrderSponsorLists.errors j).1.symm
  rw [hk, hr]
  exact h

/-- List safety at the four rates, at every width, for `2^246 ≤ p`: order two at rates
`1/2, 1/4, 1/8` and the capped order-three profile `ThirdOrderCappedLists.profile246` at rate
`1/16`. -/
theorem list_safe_246 (hp : 2 ^ 246 ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4)
    (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors246 j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h224 := list_safe_224 (le_trans (by decide) hp) D j width
  fin_cases j
  · exact h224
  · exact h224
  · exact h224
  · have h := ThirdOrderCappedLists.production246 hp D width
    have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = ThirdOrderCappedLists.profile246.k := by
      rw [prizeDimension, Fintype.card_fin]
      decide
    have hr : ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors246 3) : ℝ≥0) : ℝ) =
        1 - (ThirdOrderCappedLists.profile246.A : ℝ) / 2 ^ 30 :=
      grid_real30 ThirdOrderCappedLists.sound246.An ThirdOrderCappedLists.errors246.1.symm
    change Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) 3) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors246 3) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞)
    rw [hk, hr]
    exact h

/-- A list floor from a safe count and the V2 ceiling, at every positive width. -/
theorem list_bracket_of_safe (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p)
    [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ) [NeZero width] {a : ℕ}
    (ha : a ≤ 2 ^ 30)
    (hsafe : Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) a : ℝ≥0) : ℝ) ≤ ((p / 2 ^ 128 : ℕ) : ℕ∞)) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      a + 1 ≤ e.val ∧ e.val ≤ listCeiling j := by
  obtain ⟨e, he, hle⟩ := list_ceiling_v2 hhi D j width
  have hfloor := SponsorRegimeBracket.list_floor_of_safe D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
    (by rw [Fintype.card_fin]; exact ha) hsafe he
  exact ⟨e, he, hfloor, hle⟩

/-! ### The consolidated brackets -/

/-- **Sponsor-regime bracket, BLS range, third version.** For every prime `P_BLS ≤ p < 2^256`,
every smooth domain `D : Fin (2^30) ↪ ZMod p`, every prize rate index `j` and every positive
interleaving width, the exact list answer and the exact line-MCA answer both exist, with
`blsListFloor j ≤ e_list ≤ listCeiling j` and `blsMcaFloor j ≤ e_mca ≤ mcaCeiling j`. In rate
order the list brackets are `[344324637, 524288001]`, `[590526858, 796917761]`,
`[753349118, 931135489]`, `[859955370, 1002438657]`; the MCA brackets are those of
`SponsorRegimeBracketV2.bls_bracket_v2`. -/
theorem bls_bracket_v3 (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  refine ⟨?_, (SponsorRegimeBracketV2.bls_bracket_v2 hlo hhi D j width).2⟩
  obtain ⟨e, he, hfloor, hle⟩ := list_bracket_of_safe hhi D j width
    (by fin_cases j <;> decide) (list_safe_bls3 hlo D j width)
  exact ⟨e, he, (blsListFloor_eq j).trans_le hfloor, hle⟩

/-- **Sponsor-regime bracket, every prime above `2^246`, third version.** The list floors
`listFloor246` are order two (`SecondOrderSponsorLists.production_budget`) at rates
`1/2, 1/4, 1/8` and capped order three (`ThirdOrderCappedLists.production246`) at rate `1/16`.
The MCA floors are `SponsorRegimeBracket.mcaFloor246`. In rate order the list brackets are
`[340677307, 524288001]`, `[583726648, 796917761]`, `[745667915, 931135489]`,
`[853449478, 1002438657]`. -/
theorem prime246_bracket_v3 (hlo : 2 ^ 246 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor246 j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.mcaFloor246 j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  refine ⟨?_, (SponsorRegimeBracketV2.prime246_bracket_v2 hlo hhi D j width).2⟩
  obtain ⟨e, he, hfloor, hle⟩ := list_bracket_of_safe hhi D j width
    (by fin_cases j <;> decide) (list_safe_246 hlo D j width)
  exact ⟨e, he, (listFloor246_eq j).trans_le hfloor, hle⟩

/-- **List bracket for every prime above `2^224`.** The order-two floors `listFloor224` and the
ceilings `listCeiling` hold for every prime `2^224 ≤ p < 2^256`. -/
theorem prime224_list_bracket_v3 (hlo : 2 ^ 224 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor224 j ≤ e.val ∧ e.val ≤ listCeiling j := by
  obtain ⟨e, he, hfloor, hle⟩ := list_bracket_of_safe hhi D j width
    (by fin_cases j <;> decide) (list_safe_224 hlo D j width)
  exact ⟨e, he, (listFloor224_eq j).trans_le hfloor, hle⟩

/-- **Sponsor-regime bracket, every prime above `2^255`, third version.** The capped order-three
budget-`2^127` list floors `listFloor255` and the BLS MCA floors. In rate order the list brackets
are `[344383242, 524288001]`, `[590607529, 796917761]`, `[753414015, 931135489]`,
`[860010728, 1002438657]`. -/
theorem prime255_bracket_v3 (hlo : 2 ^ 255 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor255 j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  refine ⟨?_, (SponsorRegimeBracketV2.prime255_bracket_v2 hlo hhi D j width).2⟩
  obtain ⟨e, he, hfloor, hle⟩ := list_bracket_of_safe hhi D j width
    (by fin_cases j <;> decide) (list_safe_255_3 hlo D j width)
  exact ⟨e, he, (listFloor255_eq j).trans_le hfloor, hle⟩

/-- The third-version bracket on the named BLS12-381 scalar field. -/
theorem bls_field_bracket_v3 (D : Fin (2 ^ 30) ↪ ZMod BlsScalarSubgroup.P)
    [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_bracket_v3 le_rfl (by decide) D j width

/-- The hypotheses of `bls_bracket_v3` are satisfiable: on the explicit smooth domain
`SponsorRegimeBracket.domain30` both answers exist and lie in the third-version brackets at every
rate and every positive width. -/
theorem domain30_bracket_v3 (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      blsListFloor j ≤ e.val ∧ e.val ≤ listCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer SponsorRegimeBracket.domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      SponsorRegimeBracket.blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_field_bracket_v3 SponsorRegimeBracket.domain30 j width

end Prize

end ProximityGap.SponsorRegimeBracketV3

#print axioms ProximityGap.SponsorRegimeBracketV3.bls_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.prime246_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.list_safe_246
#print axioms ProximityGap.SponsorRegimeBracketV3.prime224_list_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.prime255_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.bls_field_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.domain30_bracket_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.improvement_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.gain_v3
#print axioms ProximityGap.SponsorRegimeBracketV3.safe_beyond_johnson_v3
