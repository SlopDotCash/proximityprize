/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FlagBlsHalf104
import ArkLib.Research.ProximityGap.Frontier.FlagBlsEighth
import ArkLib.Research.ProximityGap.Frontier.FlagBlsSixteenth
import ArkLib.Research.ProximityGap.Frontier.LowerRateExchange
import ArkLib.Research.ProximityGap.Frontier._S16L26ExtensionFieldFloors

/-! # List floors and brackets on finite fields that need not be prime

The in-tree list floors `FlagBlsHalf104` (rate `1/2`), `LowerRateExchange` row 0 (rate `1/4`),
`FlagBlsEighth` (rate `1/8`) and `FlagBlsSixteenth` (rate `1/16`) rest on
`FlagStaircaseLists.OutputSound.scalar` and `StaircaseLists.OutputSound.scalar`, which are stated
for every field of characteristic `0` or at least `2^30`. Only the interleaving wrappers
`OutputSound.all_width` and the step `SponsorRegimeBracket.list_floor_of_safe` were stated over
`ZMod q`, and their proofs do not use it. This file restates them for any finite field
(`flag_all_width`, `staircase_all_width`, `list_floor_of_safe_field`).

* `field_list_floor`: on every finite field with `ringChar F ≥ 2^30` and `B_j · 2^128 ≤ |F|`
  (`B_j` the profile's literal budget, each below `⌊P_BLS/2^128⌋`), at every interleaving width,
  any first failing list error count is at least `345,008,792 / 591,291,769 / 753,993,936 /
  860,761,853` in rate order. Any injective domain.
* `field_list_bracket`: with `|F| < 2^256` and a smooth domain, the list answer exists and is
  at most the field-generic reserved-fibre ceiling `528,482,305 / 796,917,761 / 931,135,489 /
  1,002,438,657` (`SmoothReservedListBoundary.first_failure_le`).
* `goldilocks4_list_bracket`: the instance `GaloisField (2^64 - 2^32 + 1) 4`.

The list floors need characteristic `≥ 2^30`, which excludes no field the MCA floors of
`_S16L26ExtensionFieldFloors` reach except those of characteristic in `[2^29, 2^30)`.
-/

set_option autoImplicit false

namespace ProximityGap.S16L26ExtensionFieldLists

open ReedSolomon Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem ringChar_ratFunc : ringChar (RatFunc F) = ringChar F := by
  have : CharP (RatFunc F) (ringChar F) :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective (ringChar F)
  exact ringChar.eq (RatFunc F) (ringChar F)

omit [Fintype F] in
/-- `FlagStaircaseLists.OutputSound.all_width` on any field of characteristic at least `2^30`. -/
theorem flag_all_width {p : ThirdOrderCappedLists.CapProfile} {B : ℕ} {W X C H : ℕ → ℕ}
    (h : FlagStaircaseLists.OutputSound p B W X C H) (hchar : 2 ^ 30 ≤ ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2 ^ 30) → F))) (1 - (p.A:ℝ) / 2 ^ 30) ≤ (B:ℕ∞) := by
  let φ := algebraMap F (RatFunc F)
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hchar.trans_eq ringChar_ratFunc.symm)) (dom.trans ⟨φ, φ.injective⟩))

omit [Fintype F] in
/-- `StaircaseLists.OutputSound.all_width` on any field of characteristic at least `2^30`. -/
theorem staircase_all_width {p : ThirdOrderCappedLists.CapProfile} {B : ℕ} {C H : ℕ → ℕ}
    (h : StaircaseLists.OutputSound p B C H) (hchar : 2 ^ 30 ≤ ringChar F)
    (dom : Fin (2 ^ 30) ↪ F) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom p.k : Set (Fin (2 ^ 30) → F))) (1 - (p.A:ℝ) / 2 ^ 30) ≤ (B:ℕ∞) := by
  let φ := algebraMap F (RatFunc F)
  exact (Lambda_interleaved_le_ratFunc dom _ width _).trans
    (h.scalar (Or.inr (hchar.trans_eq ringChar_ratFunc.symm)) (dom.trans ⟨φ, φ.injective⟩))

/-- `SponsorRegimeBracket.list_floor_of_safe` on any finite field. -/
theorem list_floor_of_safe_field {I : Type} [Fintype I] [Nonempty I] (D : I ↪ F)
    {k a width : ℕ} (hk : k ≤ Fintype.card I) (ha : a ≤ Fintype.card I)
    (hsafe : Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D k : Set (I → F)))
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ ((Fintype.card F / 2 ^ 128 : ℕ) : ℕ∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0) k width = some e) :
    a + 1 ≤ e.val := by
  let z : ℝ≥0 := (a : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) hnr.le
  have hc := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0) k width hk
  have hpass : z < (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) := by
    have hcorr := (hc z hz1).mp ((FourRateList128.budget_cast (Fintype.card F) _).mpr hsafe)
    rwa [he] at hcorr
  have hlt : a < e.val := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hnr).mp hpass
  exact Nat.succ_le_of_lt hlt

/-- From a profile bound at agreement `A` to a list floor `2^30 - A + 1`. -/
theorem floor_of_bound (D : Fin (2 ^ 30) ↪ F) (j : Fin 4) {A B width : ℕ} (hA : A ≤ 2 ^ 30)
    (hsafe : Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code D (prizeDimension (ι := Fin (2 ^ 30)) j) : Set (Fin (2 ^ 30) → F)))
      (1 - (A:ℝ) / 2 ^ 30) ≤ (B:ℕ∞))
    (hq : B * 2 ^ 128 ≤ Fintype.card F)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e) :
    2 ^ 30 - A + 1 ≤ e.val := by
  refine list_floor_of_safe_field D
    (by rw [Fintype.card_fin]; exact SponsorRegimeBracket.prizeDimension_le j)
    (by rw [Fintype.card_fin]; omega) ?_ he
  rw [SponsorRegimeBracketV2.grid_real30 hA rfl]
  refine hsafe.trans ?_
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mpr hq

/-- The four list profiles, their literal budgets, and the floors `2^30 - A + 1`. -/
def listBudget : Fin 4 → ℕ :=
  ![FlagBlsHalf104.budget, LowerRateExchange.budget 0, FlagBlsEighth.budget,
    FlagBlsSixteenth.budget]

/-- List floors in rate order `1/2, 1/4, 1/8, 1/16`. -/
def listFloor : Fin 4 → ℕ := ![345008792, 591291769, 753993936, 860761853]

/-- Every budget is at most `limit = ⌊P_BLS / 2^128⌋`. -/
theorem listBudget_le (j : Fin 4) : listBudget j ≤ FieldSizeProjection.limit := by
  fin_cases j
  · exact FlagBlsHalf104.budget_bls
  · show LowerRateExchange.budget 0 ≤ _
    rw [LowerRateExchange.budget_eq]
    rfl
  · exact FlagBlsEighth.budget_bls
  · exact FlagBlsSixteenth.budget_bls

/-- **List floor on every large finite field.** Any injective domain, any width. -/
theorem field_list_floor (D : Fin (2 ^ 30) ↪ F) (j : Fin 4) (hchar : 2 ^ 30 ≤ ringChar F)
    (hq : listBudget j * 2 ^ 128 ≤ Fintype.card F) (width : ℕ)
    {e : Fin (Fintype.card (Fin (2 ^ 30)) + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0)
      (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e) :
    listFloor j ≤ e.val := by
  fin_cases j
  · have hk : prizeDimension (ι := Fin (2 ^ 30)) 0 = FlagBlsHalf104.profile.k := by
      rw [prizeDimension, Fintype.card_fin]; decide
    have h := floor_of_bound D 0 FlagBlsHalf104.sound.An
      (by rw [hk]; exact flag_all_width FlagBlsHalf104.sound hchar D width) hq he
    exact le_of_eq_of_le (by decide) h
  · have hk : prizeDimension (ι := Fin (2 ^ 30)) 1 = (LowerRateExchange.profile 0).k := by
      rw [prizeDimension, Fintype.card_fin]; decide
    have h := floor_of_bound D 1 (LowerRateExchange.sound 0).An
      (by rw [hk]; exact staircase_all_width (LowerRateExchange.sound 0) hchar D width) hq he
    exact le_of_eq_of_le (by decide) h
  · have hk : prizeDimension (ι := Fin (2 ^ 30)) 2 = FlagBlsEighth.profile.k := by
      rw [prizeDimension, Fintype.card_fin]; decide
    have h := floor_of_bound D 2 FlagBlsEighth.sound.An
      (by rw [hk]; exact flag_all_width FlagBlsEighth.sound hchar D width) hq he
    exact le_of_eq_of_le (by decide) h
  · have hk : prizeDimension (ι := Fin (2 ^ 30)) 3 = FlagBlsSixteenth.profile.k := by
      rw [prizeDimension, Fintype.card_fin]; decide
    have h := floor_of_bound D 3 FlagBlsSixteenth.sound.An
      (by rw [hk]; exact flag_all_width FlagBlsSixteenth.sound hchar D width) hq he
    exact le_of_eq_of_le (by decide) h

variable [DecidableEq F]

/-- **List bracket on every large finite field**, every smooth domain and positive width. -/
theorem field_list_bracket (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D] (j : Fin 4)
    (hchar : 2 ^ 30 ≤ ringChar F) (hq : listBudget j * 2 ^ 128 ≤ Fintype.card F)
    (hhi : Fintype.card F < 2 ^ 256) (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      listFloor j ≤ e.val ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j := by
  have hpos : 0 < SmoothPrizeCapacityTable.failureLength j := by fin_cases j <;> decide
  have hlen : SmoothPrizeCapacityTable.failureLength j ≤ Fintype.card (Fin (2 ^ 30)) := by
    rw [Fintype.card_fin]
    fin_cases j <;> decide
  obtain ⟨m, e, -, hn, he, hle⟩ :=
    SmoothReservedListBoundary.first_failure_le D j width hlen hhi
  refine ⟨e, he, field_list_floor D j hchar hq width he, hle.trans_eq ?_⟩
  rw [Fintype.card_fin] at hn
  have hm : m = 2 ^ 30 / SmoothPrizeCapacityTable.failureLength j := by
    rw [hn, Nat.mul_div_cancel _ hpos]
  rw [hm]
  fin_cases j <;> decide

end ProximityGap.S16L26ExtensionFieldLists

namespace ProximityGap.S16L26ExtensionFieldLists.Goldilocks4

open Code CoreDefinitions ProximityPrize S16L26ExtensionFieldFloors.Goldilocks4
open scoped NNReal ENNReal

/-- **Goldilocks⁴ list bracket (extension field, not a prime field).** For every smooth
length-`2^30` domain of `𝔽_{p^4}`, `p = 2^64 - 2^32 + 1`, and every positive width, the first
failing list error count exists and lies in `[345008792, 528482305]`, `[591291769, 796917761]`,
`[753993936, 931135489]`, `[860761853, 1002438657]` at rates `1/2, 1/4, 1/8, 1/16`. -/
theorem goldilocks4_list_bracket (D : Fin (2 ^ 30) ↪ Field4) [ReedSolomon.Smooth D] (j : Fin 4)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      ![345008792, 591291769, 753993936, 860761853] j ≤ e.val ∧
      e.val ≤ ![528482305, 796917761, 931135489, 1002438657] j := by
  obtain ⟨hlo, hhi, -, -⟩ := window
  have hq : listBudget j * 2 ^ 128 ≤ Fintype.card Field4 := by
    rw [card_field4]
    exact (Nat.mul_le_mul_right _ (listBudget_le j)).trans hlo
  exact field_list_bracket D j (by rw [ringChar_field4]; decide) hq
    (by rw [card_field4]; exact hhi) width

end ProximityGap.S16L26ExtensionFieldLists.Goldilocks4

#print axioms ProximityGap.S16L26ExtensionFieldLists.flag_all_width
#print axioms ProximityGap.S16L26ExtensionFieldLists.staircase_all_width
#print axioms ProximityGap.S16L26ExtensionFieldLists.list_floor_of_safe_field
#print axioms ProximityGap.S16L26ExtensionFieldLists.listBudget_le
#print axioms ProximityGap.S16L26ExtensionFieldLists.field_list_floor
#print axioms ProximityGap.S16L26ExtensionFieldLists.field_list_bracket
#print axioms ProximityGap.S16L26ExtensionFieldLists.Goldilocks4.goldilocks4_list_bracket
