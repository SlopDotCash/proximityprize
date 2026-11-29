/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SecondOrderAllWidthLists
import ArkLib.Research.ProximityGap.Frontier.ScaledSquarefreeSafety
import ArkLib.Research.ProximityGap.Frontier.StratifiedSecondOrderProduction
import ArkLib.Research.ProximityGap.Frontier.CarbonListTightFirstOrder
import ArkLib.Research.ProximityGap.Frontier.FourRateList128
import ArkLib.Research.ProximityGap.SmoothReservedListBoundary
import ArkLib.Research.ProximityGap.SmoothReservedMcaBoundary
import ArkLib.Research.ProximityGap.RankReview
import ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCA

/-! # Brackets for both grand challenges at all four rates in the sponsor's regime

Fix a prime `p < 2^256`, a smooth evaluation domain `D : Fin (2^30) ↪ ZMod p`, the prize
tolerance `2^-128` and a prize rate index `j` (rates `1/2, 1/4, 1/8, 1/16`). The finite
support-rank answers `RankReview.listAnswer` and `RankReview.mcaAnswer` are the first failing
error counts of the list and line-MCA challenges at that rate
(`RankReview.listAnswer_correct`, `RankReview.mcaAnswer_correct`). This file brackets both.

* `bls_bracket`: for every prime `BlsScalarSubgroup.P ≤ p < 2^256`, at every rate and every
  positive interleaving width, both answers are `some e`; the list answer lies in
  `[listFloor j, productionReservedCeiling j]` and the MCA answer in
  `[blsMcaFloor j, mcaCeiling j]`.
* `prime246_bracket`: for every prime `2^246 ≤ p < 2^256`, the same with the weaker MCA
  floors `mcaFloor246 j` at rates `1/4, 1/8, 1/16`.
* `bls_field_bracket`: the instance `p = BlsScalarSubgroup.P`.
* `bls_mca_deltaStar`, `prime246_mca_deltaStar`: the same MCA endpoints for the operational
  supremum `MCAThresholdLedger.mcaDeltaStar` of every interleaved code.
* `domain30_bracket`: an explicit smooth domain `domain30` of order `2^30` in the BLS12-381
  scalar field (its order-`2^30` subgroup), on which `bls_field_bracket` applies. This shows
  the hypotheses are satisfiable.
* `safe_beyond_johnson`: every certified safe count `e` satisfies `(n - e)^2 ≤ n (k - 1)`, so
  all lower endpoints lie beyond the Johnson count.

Sources. List safety: `SecondOrderAllWidthLists.production_budget` (order-two hidden-derivative
interpolation, needs `p ≥ 2^222`). MCA safety: `ScaledSquarefreeSafety.uniform_security`
cases 8-11 (order one, needs `p ≥ 2^243, 2^235, 2^246, 2^235`) and, at rates `1/4, 1/8, 1/16`
under `P_BLS ≤ p`, `StratifiedSecondOrderProduction.exact_recovery` with
`SecondOrderPrimeFieldCuts.eps_of_exact` and `BoundarySecurityBudget.count_ratio_le_iff`
(order two, exceptional count at most `⌊P_BLS/2^128⌋ ≤ ⌊p/2^128⌋`). List failure:
`SmoothReservedListBoundary.first_failure_le`. MCA failure: `SmoothReservedMcaBoundary.failure`
with `SmoothReservedMcaBoundary.production_counts`, at width one together with
`epsMCA_interleaved_eq` and `epsMCA_eq_mcaError` for the scalar answer.

In the general theorems the smooth domain is a hypothesis; `ReedSolomon.Smooth` is used only
on the failure side.
-/

set_option autoImplicit false

namespace ProximityGap.SponsorRegimeBracket

open Code CoreDefinitions ProximityPrize
open scoped NNReal ENNReal

/-! ### The bracket endpoints at length `2^30`, in rate order `1/2, 1/4, 1/8, 1/16` -/

/-- Largest list error counts certified safe (order-two interpolation). -/
def listSafeErrors : Fin 4 → ℕ := ![338952192, 581959680, 743964672, 850657280]

/-- Lower endpoints for the first failing list error count. -/
def listFloor : Fin 4 → ℕ := ![338952193, 581959681, 743964673, 850657281]

/-- Largest MCA error counts certified safe for every prime `P_BLS ≤ p`. -/
def blsMcaSafeErrors : Fin 4 → ℕ := ![332922880, 570425344, 734003200, 843055104]

/-- Lower endpoints for the first failing MCA error count, for every prime `P_BLS ≤ p`. -/
def blsMcaFloor : Fin 4 → ℕ := ![332922881, 570425345, 734003201, 843055105]

/-- Largest MCA error counts certified safe for every prime `2^246 ≤ p`. -/
def mcaSafeErrors246 : Fin 4 → ℕ := ![332922880, 570163200, 731119616, 839385088]

/-- Lower endpoints for the first failing MCA error count, for every prime `2^246 ≤ p`. -/
def mcaFloor246 : Fin 4 → ℕ := ![332922881, 570163201, 731119617, 839385089]

/-- Upper endpoints for the first failing MCA error count (reserved-fibre failure). -/
def mcaCeiling : Fin 4 → ℕ := ![528482305, 796917761, 931135489, 1002438657]

/-- The MCA ceilings coincide with the list ceilings of `CarbonListTightFirstOrder`. -/
theorem mcaCeiling_eq : mcaCeiling = CarbonListTightFirstOrder.productionReservedCeiling := by
  funext j
  fin_cases j <;> rfl

theorem listFloor_eq (j : Fin 4) : listFloor j = listSafeErrors j + 1 := by
  fin_cases j <;> rfl

theorem blsMcaFloor_eq (j : Fin 4) : blsMcaFloor j = blsMcaSafeErrors j + 1 := by
  fin_cases j <;> rfl

theorem mcaFloor246_eq (j : Fin 4) : mcaFloor246 j = mcaSafeErrors246 j + 1 := by
  fin_cases j <;> rfl

/-- Every certified safe count `e` lies beyond the Johnson count at length `n = 2^30`: the
Johnson agreement condition `(n - e)^2 > n (k - 1)` fails, where `k = n / 2^(j+1)`. -/
theorem safe_beyond_johnson (j : Fin 4) :
    (2 ^ 30 - listSafeErrors j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - mcaSafeErrors246 j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) ∧
    (2 ^ 30 - blsMcaSafeErrors j) ^ 2 ≤ 2 ^ 30 * (2 ^ 30 / prizeDenominator j - 1) := by
  fin_cases j <;> decide

/-- Squarefree first-order row used at rate index `j`. -/
def sqIndex (j : Fin 4) : Fin 12 := ⟨8 + j.val, by omega⟩

/-- Stratified second-order row used at rate index `j ≠ 0`. -/
def stratIndex (j : Fin 4) : Fin 3 := ⟨j.val - 1, by omega⟩

/-! ### Numerical bookkeeping on the grid of length `2^30` -/

theorem prizeDimension_le (j : Fin 4) : prizeDimension (ι := Fin (2 ^ 30)) j ≤ 2 ^ 30 := by
  rw [prizeDimension, Fintype.card_fin]
  exact Nat.div_le_self _ _

/-- The real radius of `262144 * (4096 - A)` errors at length `2^30` is `1 - A/4096`. -/
theorem grid_real {a A : ℕ} (hA : A ≤ 4096) (ha : a = 262144 * (4096 - A)) :
    ((gridPt (ι := Fin (2 ^ 30)) a : ℝ≥0) : ℝ) = 1 - (A : ℝ) / 4096 := by
  subst ha
  simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, Fintype.card_fin]
  push_cast [Nat.cast_sub hA]
  ring

/-- With `A + a = 2^30`, the agreement count `A` is the closed threshold at `a` errors. -/
theorem grid_threshold {a A : ℕ} (h : A + a = 2 ^ 30) :
    (A : ℝ≥0) ≤ (1 - gridPt (ι := Fin (2 ^ 30)) a) * ((2 ^ 30 : ℕ) : ℝ≥0) := by
  have ha : a ≤ 2 ^ 30 := by rw [← h]; exact Nat.le_add_left a A
  have h1 : gridPt (ι := Fin (2 ^ 30)) a ≤ 1 := gridPt_le_one (by rw [Fintype.card_fin]; exact ha)
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_sub h1, NNReal.coe_one]
  simp only [gridPt, NNReal.coe_div, NNReal.coe_natCast, Fintype.card_fin]
  have hpos : (0 : ℝ) < ((2 ^ 30 : ℕ) : ℝ) := by positivity
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have hc : (A : ℝ) + (a : ℝ) = ((2 ^ 30 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

/-- The prize tolerance as an extended real. -/
theorem threshold_eq : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) = 1 / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have h : (prizeThreshold : ℝ≥0) = 1 / 2 ^ 128 := by norm_num [prizeThreshold]
  rw [h, ENNReal.coe_div (by positivity), ENNReal.coe_one, ENNReal.coe_pow]
  norm_num

/-- The prize tolerance as `ENNReal.ofReal`. -/
theorem ofReal_threshold :
    ENNReal.ofReal (1 / (2 : ℝ) ^ 128) = ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  norm_num [prizeThreshold, ENNReal.ofReal_div_of_pos]

variable {p : ℕ} [Fact p.Prime]

/-! ### From a safe radius to a lower endpoint of the exact answers -/

/-- A list bound within budget at `a` errors puts the first failing list count above `a`.
Stated over an arbitrary finite index type, so that no grid computation is unfolded. -/
theorem list_floor_of_safe {I : Type} [Fintype I] [Nonempty I] (D : I ↪ ZMod p)
    {k a width : ℕ} (hk : k ≤ Fintype.card I) (ha : a ≤ Fintype.card I)
    (hsafe : Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D k : Set (I → ZMod p)))
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ ((p / 2 ^ 128 : ℕ) : ℕ∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.listAnswer D (prizeThreshold : ℝ≥0) k width = some e) :
    a + 1 ≤ e.val := by
  let z : ℝ≥0 := (a : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) hnr.le
  have hc := RankReview.listAnswer_correct D (prizeThreshold : ℝ≥0) k width hk
  have hpass : z < (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) := by
    have hcorr := (hc z hz1).mp ((FourRateList128.budget_cast (Fintype.card (ZMod p)) _).mpr
      (by rw [ZMod.card]; exact hsafe))
    rwa [he] at hcorr
  have hlt : a < e.val := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hnr).mp hpass
  exact Nat.succ_le_of_lt hlt

/-- A line-MCA error within tolerance at `a` errors puts the first failing MCA count above `a`. -/
theorem mca_floor_of_safe {I : Type} [Fintype I] [Nonempty I] [SampleableType (ZMod p)]
    (D : I ↪ ZMod p) {k a : ℕ} (ha : a ≤ Fintype.card I)
    (hsafe : mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
        ((gridPt (ι := I) a : ℝ≥0) : ℝ) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞))
    {e : Fin (Fintype.card I + 1)}
    (he : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e) :
    a + 1 ≤ e.val := by
  let z : ℝ≥0 := (a : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast ha) hnr.le
  have hc := RankReview.mcaAnswer_correct D (prizeThreshold : ℝ≥0) k
  have hpass : z < (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) := by
    have hcorr := (hc z hz1).mp hsafe
    rwa [he] at hcorr
  have hlt : a < e.val := by
    exact_mod_cast (div_lt_div_iff_of_pos_right hnr).mp hpass
  exact Nat.succ_le_of_lt hlt

/-- A failing line-MCA test at `c` errors makes the MCA answer `some e` with `e ≤ c`. -/
theorem mca_le_of_fail {I : Type} [Fintype I] [Nonempty I] [SampleableType (ZMod p)]
    (D : I ↪ ZMod p) {k c : ℕ} (hc : c ≤ Fintype.card I)
    (hfail : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code D k)
        ((gridPt (ι := I) c : ℝ≥0) : ℝ)) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e ∧ e.val ≤ c := by
  let z : ℝ≥0 := (c : ℝ≥0) / (Fintype.card I : ℝ≥0)
  have hnr : 0 < (Fintype.card I : ℝ≥0) := by exact_mod_cast Fintype.card_pos (α := I)
  have hz1 : z ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hc) hnr.le
  have hcorr := RankReview.mcaAnswer_correct D (prizeThreshold : ℝ≥0) k z hz1
  cases ans : RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k with
  | none =>
    rw [ans] at hcorr
    exact (hfail.not_ge (hcorr.mpr trivial)).elim
  | some e =>
    refine ⟨e, rfl, ?_⟩
    rw [ans] at hcorr
    have hle : (e.val : ℝ≥0) / (Fintype.card I : ℝ≥0) ≤ z :=
      le_of_not_gt fun h => hfail.not_ge (hcorr.mpr h)
    exact_mod_cast (div_le_div_iff_of_pos_right hnr).mp hle

/-! ### Failure side: reserved-fibre constructions -/

/-- The list answer exists and is at most the reserved-fibre ceiling, at every positive width. -/
theorem list_ceiling (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j := by
  have hpos : 0 < SmoothPrizeCapacityTable.failureLength j := by fin_cases j <;> decide
  have hlen : SmoothPrizeCapacityTable.failureLength j ≤ Fintype.card (Fin (2 ^ 30)) := by
    rw [Fintype.card_fin]
    fin_cases j <;> decide
  obtain ⟨m, e, -, hn, he, hle⟩ :=
    SmoothReservedListBoundary.first_failure_le D j width hlen (by rwa [ZMod.card])
  refine ⟨e, he, hle.trans_eq ?_⟩
  rw [Fintype.card_fin] at hn
  have hm : m = 2 ^ 30 / SmoothPrizeCapacityTable.failureLength j := by
    rw [hn, Nat.mul_div_cancel _ hpos]
  rw [hm]
  fin_cases j <;> decide

/-- Reserved-fibre line-MCA failure at `mcaCeiling j` errors, at every positive width. -/
theorem mca_fail (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
        Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j)) := by
  have hlen : SmoothPrizeCapacityTable.failureLength j ≤ Fintype.card (Fin (2 ^ 30)) := by
    rw [Fintype.card_fin]
    fin_cases j <;> decide
  have hcount : SmoothReservedMcaBoundary.errorCount (SmoothPrizeCapacityTable.failureLength j)
      (prizeDenominator j) (Fintype.card (Fin (2 ^ 30))) = mcaCeiling j := by
    rw [Fintype.card_fin]
    exact (SmoothReservedMcaBoundary.production_counts j).1
  have hfail := SmoothReservedMcaBoundary.failure D j width hlen (by rwa [ZMod.card]) le_rfl
  rwa [hcount] at hfail

/-- The MCA answer exists and is at most the reserved-fibre ceiling. -/
theorem mca_ceiling [SampleableType (ZMod p)] (hhi : p < 2 ^ 256) (D : Fin (2 ^ 30) ↪ ZMod p)
    [ReedSolomon.Smooth D] (j : Fin 4) :
    ∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧ e.val ≤ mcaCeiling j := by
  have hfail := mca_fail hhi D j 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at hfail
  exact mca_le_of_fail D (by rw [Fintype.card_fin]; fin_cases j <;> decide) hfail

/-! ### Safety side: hidden-derivative interpolation -/

/-- Order-two list safety at the four rates, at every width, for `2^222 ≤ p`. -/
theorem list_safe (hp : 2 ^ 222 ≤ p) (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) (width : ℕ) :
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
        (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
          Set (Fin (2 ^ 30) → ZMod p)))
        ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors j) : ℝ≥0) : ℝ) ≤
      ((p / 2 ^ 128 : ℕ) : ℕ∞) := by
  have h := SecondOrderAllWidthLists.production_budget hp j D width
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j =
      262144 * (SecondOrderAllWidthLists.profiles j).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (listSafeErrors j) : ℝ≥0) : ℝ) =
      1 - ((SecondOrderAllWidthLists.profiles j).A : ℝ) / 4096 :=
    grid_real (by fin_cases j <;> decide) (by fin_cases j <;> decide)
  rw [hk, hr]
  exact h

/-- Order-one (squarefree) MCA safety at the four rates, for `2^246 ≤ p`. -/
theorem mca_safe_squarefree [SampleableType (ZMod p)] (hp : 2 ^ 246 ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (mcaSafeErrors246 j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hk : prizeDimension (ι := Fin (2 ^ 30)) j =
      262144 * (ScaledSquarefreeSafety.cases (sqIndex j)).k := by
    rw [prizeDimension, Fintype.card_fin]
    fin_cases j <;> decide
  have hr : ((gridPt (ι := Fin (2 ^ 30)) (mcaSafeErrors246 j) : ℝ≥0) : ℝ) ≤
      1 - ((ScaledSquarefreeSafety.cases (sqIndex j)).A : ℝ) / 4096 :=
    (grid_real (by fin_cases j <;> decide) (by fin_cases j <;> decide)).le
  have hp' : 2 ^ (128 + (ScaledSquarefreeSafety.cases (sqIndex j)).bits) *
      (262144 * 4096) ^ 2 ≤ p :=
    le_trans (by fin_cases j <;> decide) hp
  have h := ScaledSquarefreeSafety.uniform_security (by decide : 0 < 262144) (sqIndex j) D hr hp'
  rw [hk, ← ofReal_threshold]
  exact h

/-- Order-two (stratified) MCA safety at rates `1/4, 1/8, 1/16`, for `P_BLS ≤ p`. -/
theorem mca_safe_stratified [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (i : Fin 3) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (StratifiedSecondOrderProduction.profiles i).k)
      ((gridPt (ι := Fin (2 ^ 30))
        ((StratifiedSecondOrderProduction.profiles i).errorsPer4096 * 262144) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have hchar : ringChar (ZMod p) = 0 ∨
      max ((StratifiedSecondOrderProduction.profiles i).k - 1)
        (StratifiedSecondOrderProduction.profiles i).v < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by fin_cases i <;> decide) hlo
  have hth := grid_threshold
    (a := (StratifiedSecondOrderProduction.profiles i).errorsPer4096 * 262144)
    (A := (StratifiedSecondOrderProduction.profiles i).A) (by fin_cases i <;> decide)
  have heps := SecondOrderPrimeFieldCuts.eps_of_exact D _ hth
    (fun u w => StratifiedSecondOrderProduction.exact_recovery i D u w hchar)
  rw [epsMCA_eq_mcaError] at heps
  refine heps.trans ?_
  rw [ZMod.card, threshold_eq]
  exact (BoundarySecurityBudget.count_ratio_le_iff (Fact.out : p.Prime).pos (by decide)).mpr
    (Nat.div_le_div_right hlo)

/-- MCA safety at the four rates for `P_BLS ≤ p`: squarefree at rate `1/2`, stratified
second order at the other three rates. -/
theorem mca_safe_bls [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2 ^ 30) ↪ ZMod p) (j : Fin 4) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j))
      ((gridPt (ι := Fin (2 ^ 30)) (blsMcaSafeErrors j) : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  by_cases hj : j = 0
  · subst hj
    have h := mca_safe_squarefree (le_trans (by decide) hlo) D 0
    rwa [show mcaSafeErrors246 0 = blsMcaSafeErrors 0 from rfl] at h
  · have hk : prizeDimension (ι := Fin (2 ^ 30)) j =
        (StratifiedSecondOrderProduction.profiles (stratIndex j)).k := by
      rw [prizeDimension, Fintype.card_fin]
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    have ha : blsMcaSafeErrors j =
        (StratifiedSecondOrderProduction.profiles (stratIndex j)).errorsPer4096 * 262144 := by
      fin_cases j
      · exact absurd rfl hj
      all_goals decide
    rw [hk, ha]
    exact mca_safe_stratified hlo D (stratIndex j)

/-! ### The consolidated brackets -/

/-- **Sponsor-regime bracket, BLS range.** For every prime `P_BLS ≤ p < 2^256`, every smooth
domain `D : Fin (2^30) ↪ ZMod p`, every prize rate index `j` and every positive interleaving
width, the exact list answer and the exact line-MCA answer both exist, with
`listFloor j ≤ e_list ≤ productionReservedCeiling j` and `blsMcaFloor j ≤ e_mca ≤ mcaCeiling j`.
In rate order the list brackets are `[338952193, 528482305]`, `[581959681, 796917761]`,
`[743964673, 931135489]`, `[850657281, 1002438657]` and the MCA brackets are
`[332922881, 528482305]`, `[570425345, 796917761]`, `[734003201, 931135489]`,
`[843055105, 1002438657]`. -/
theorem bls_bracket (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor j ≤ e.val ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have h246 : 2 ^ 246 ≤ p := le_trans (by decide) hlo
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, hle⟩ := list_ceiling hhi D j width
    have hfloor := list_floor_of_safe D (by rw [Fintype.card_fin]; exact prizeDimension_le j)
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (list_safe (le_trans (by decide) h246) D j width) he
    exact ⟨e, he, (listFloor_eq j).trans_le hfloor, hle⟩
  · obtain ⟨e, he, hle⟩ := mca_ceiling hhi D j
    have hfloor := mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (mca_safe_bls hlo D j) he
    exact ⟨e, he, (blsMcaFloor_eq j).trans_le hfloor, hle⟩

/-- **Sponsor-regime bracket, every prime above `2^246`.** The same as `bls_bracket` for every
prime `2^246 ≤ p < 2^256`, with the MCA floors of the squarefree first-order route:
`[332922881, 528482305]`, `[570163201, 796917761]`, `[731119617, 931135489]`,
`[839385089, 1002438657]`. The list brackets are unchanged. -/
theorem prime246_bracket (hlo : 2 ^ 246 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor j ≤ e.val ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      mcaFloor246 j ≤ e.val ∧ e.val ≤ mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he, hle⟩ := list_ceiling hhi D j width
    have hfloor := list_floor_of_safe D (by rw [Fintype.card_fin]; exact prizeDimension_le j)
      (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (list_safe (le_trans (by decide) hlo) D j width) he
    exact ⟨e, he, (listFloor_eq j).trans_le hfloor, hle⟩
  · obtain ⟨e, he, hle⟩ := mca_ceiling hhi D j
    have hfloor := mca_floor_of_safe D (by rw [Fintype.card_fin]; fin_cases j <;> decide)
      (mca_safe_squarefree hlo D j) he
    exact ⟨e, he, (mcaFloor246_eq j).trans_le hfloor, hle⟩

/-- The bracket on the named BLS12-381 scalar field. -/
theorem bls_field_bracket (D : Fin (2 ^ 30) ↪ ZMod BlsScalarSubgroup.P) [ReedSolomon.Smooth D]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j)
        width = some e ∧
      listFloor j ≤ e.val ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) (prizeDimension (ι := Fin (2 ^ 30)) j) =
        some e ∧
      blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_bracket le_rfl (by decide) D j width

/-! ### The operational line-MCA threshold `δ*` -/

/-- **Line-MCA `δ*`, BLS range.** At every positive width, the sponsor's threshold
`MCAThresholdLedger.mcaDeltaStar` (supremum of the radii in `[0, 1]` within tolerance) of the
interleaved code satisfies `blsMcaSafeErrors j / 2^30 ≤ δ* ≤ mcaCeiling j / 2^30`. -/
theorem bls_mca_deltaStar (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    gridPt (ι := Fin (2 ^ 30)) (blsMcaSafeErrors j) ≤
        MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤
        gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  refine ⟨MCAThresholdLedger.le_mcaDeltaStar_of_good _ _
    (gridPt_le_one (by rw [Fintype.card_fin]; fin_cases j <;> decide)) ?_,
    MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ (mca_fail hhi D j width)⟩
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact mca_safe_bls hlo D j

/-- **Line-MCA `δ*`, every prime above `2^246`.** As `bls_mca_deltaStar`, with the lower
endpoint `mcaSafeErrors246 j / 2^30`. -/
theorem prime246_mca_deltaStar (hlo : 2 ^ 246 ≤ p) (hhi : p < 2 ^ 256)
    (D : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth D] (j : Fin 4) (width : ℕ)
    [NeZero width] :
    gridPt (ι := Fin (2 ^ 30)) (mcaSafeErrors246 j) ≤
        MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) j) :
            Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)) ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤
        gridPt (ι := Fin (2 ^ 30)) (mcaCeiling j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  refine ⟨MCAThresholdLedger.le_mcaDeltaStar_of_good _ _
    (gridPt_le_one (by rw [Fintype.card_fin]; fin_cases j <;> decide)) ?_,
    MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ (mca_fail hhi D j width)⟩
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact mca_safe_squarefree hlo D j

/-! ### Non-vacuity: a smooth domain of order `2^30` in the BLS12-381 scalar field -/

open ArkLib.ProximityGap.BinaryPower (binaryPow_eq_pow)

/-- A primitive `2^30`-th root of unity in the BLS12-381 scalar field, `7^((P-1)/2^30)`. -/
abbrev rootOfUnity30 : ZMod BlsScalarSubgroup.P :=
  20094891866007995289136270587723853997043774683345353712639419774914899074390

theorem orderOf_rootOfUnity30 : orderOf rootOfUnity30 = 2 ^ 30 := by
  have hhalf : ¬rootOfUnity30 ^ 2 ^ 29 = 1 := by
    rw [← binaryPow_eq_pow rootOfUnity30]
    decide
  have hfull : rootOfUnity30 ^ 2 ^ (29 + 1) = 1 := by
    rw [← binaryPow_eq_pow rootOfUnity30]
    decide
  exact orderOf_eq_prime_pow hhalf hfull

/-- The unit generating the subgroup of order `2^30`. -/
noncomputable def unit30 : (ZMod BlsScalarSubgroup.P)ˣ := Units.mk0 rootOfUnity30 (by decide)

/-- The multiplicative subgroup of order `2^30`. -/
noncomputable def subgroup30 : Subgroup (ZMod BlsScalarSubgroup.P)ˣ := Subgroup.zpowers unit30

noncomputable instance : Fintype subgroup30 := Fintype.ofFinite _

theorem card_subgroup30 : Fintype.card subgroup30 = 2 ^ 30 := by
  rw [← Nat.card_eq_fintype_card, subgroup30, Nat.card_zpowers, ← orderOf_units, unit30,
    Units.val_mk0]
  exact orderOf_rootOfUnity30

/-- An evaluation domain of order `2^30` in the BLS12-381 scalar field: the subgroup of
order `2^30`, listed along an arbitrary bijection with `Fin (2^30)`. -/
noncomputable def domain30 : Fin (2 ^ 30) ↪ ZMod BlsScalarSubgroup.P :=
  (Fintype.equivFinOfCardEq card_subgroup30).symm.toEmbedding.trans
    (FourRateList128.domain subgroup30)

/-- `domain30` is smooth: its image is the subgroup of order `2^30`. -/
noncomputable instance smooth_domain30 : ReedSolomon.Smooth domain30 where
  H := subgroup30
  a := 1
  h_coset := by
    have himg : Finset.image domain30 Finset.univ =
        Finset.image (FourRateList128.domain subgroup30) Finset.univ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(Fintype.equivFinOfCardEq card_subgroup30).symm i, rfl⟩
      · rintro ⟨h, rfl⟩
        exact ⟨Fintype.equivFinOfCardEq card_subgroup30 h, by simp [domain30]⟩
    rw [himg]
    exact (FourRateList128.smooth_of_two_pow subgroup30 card_subgroup30).h_coset
  h_card_pow2 := ⟨30, Fintype.card_fin _⟩

/-- The hypotheses of `bls_bracket` are satisfiable: on the explicit smooth domain `domain30`
of the BLS12-381 scalar field, both answers exist and lie in the stated brackets at every rate
and every positive width. -/
theorem domain30_bracket (j : Fin 4) (width : ℕ) [NeZero width] :
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.listAnswer domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) width = some e ∧
      listFloor j ≤ e.val ∧ e.val ≤ CarbonListTightFirstOrder.productionReservedCeiling j) ∧
    (∃ e : Fin (Fintype.card (Fin (2 ^ 30)) + 1),
      RankReview.mcaAnswer domain30 (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2 ^ 30)) j) = some e ∧
      blsMcaFloor j ≤ e.val ∧ e.val ≤ mcaCeiling j) :=
  bls_field_bracket domain30 j width

end ProximityGap.SponsorRegimeBracket

#print axioms ProximityGap.SponsorRegimeBracket.bls_bracket
#print axioms ProximityGap.SponsorRegimeBracket.prime246_bracket
#print axioms ProximityGap.SponsorRegimeBracket.bls_field_bracket
#print axioms ProximityGap.SponsorRegimeBracket.bls_mca_deltaStar
#print axioms ProximityGap.SponsorRegimeBracket.prime246_mca_deltaStar
#print axioms ProximityGap.SponsorRegimeBracket.domain30_bracket
#print axioms ProximityGap.SponsorRegimeBracket.safe_beyond_johnson
