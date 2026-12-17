/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._R240GeneralRFoldVariance
import ArkLib.Research.ProximityGap.Frontier._BGKNineBitGap
import ArkLib.Data.CodingTheory.ProximityGap.GeneralizedPaleyRamanujan
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Constant-`K` consumers of the DC energy wall at the production shape
(swarm 2026-12-16, lane 08)

`DCEnergyBoundWithConstant G r K` (`_R240GeneralRFoldVariance`) is
`q · E_r(G) - |G|^{2r} ≤ q · K^r · (2r-1)‼ · |G|^r`.  The in-tree consumer
`eta_sq_le_dcOptimizedWithConstant` turns it into `‖η_b‖² ≤ 2e · K · |G| · r` for `r ≥ log q`.
This file records how much constant the production consumers tolerate, with the orbit
sharpening (the periods of a subgroup are constant on its `|G|` dilates).

## What is proved (all conditional on the stated `DCEnergyBoundWithConstant` hypothesis)

* `eta_mul_left` : `η_{ab} = η_b` for `a ∈ G`, `G` a multiplicative subgroup.
* `card_mul_eta_pow_le_of_dcEnergyBoundWithConstant` :
  `|G| · ‖η_b‖^{2r} ≤ q · K^r · (2r-1)‼ · |G|^r`, a factor `|G|` better than
  `eta_pow_le_of_dcEnergyBoundWithConstant`.
* `eta_sq_le_of_orbit_budget` : if `q · (2r-1)‼ ≤ |G| · C^r` then `‖η_b‖² ≤ C · K · |G|`.
  The constant `K` enters the squared period linearly, at every depth.
* `production_eta_sq_le_depth89` : for `|G| = 2^30` and `q ≤ 3 · 2^158` (both named primes),
  `DCEnergyBoundWithConstant G 89 K` gives `‖η_b‖² ≤ 181 · K · 2^30`.  With `K = 1` this is the
  sharp consumer (`2 log(q/n) ≈ 177.4` and `178.8` at the two primes; the in-tree depth-110
  coefficient is `2e · 110 ≈ 598`).  The loss against constant one is exactly the factor `K`.
* `production_worstCase_of_dcEnergyBoundWithConstant` and the instances
  `production_worstCase_depth7` (`K = 1`), `production_worstCase_depth20` (`K = 1400`),
  `production_worstCase_depth89` (`K = 11000`): each gives
  `WorstCaseIncompleteSumBound ψ G 2^51`, the hypothesis of
  `BGKNineBitGap.rEnergy_le_production_ceiling_sharp`.
* `production_depthFive_ceiling_of_depth20` : the depth-five production ceiling from the
  depth-20 wall with constant `1400`.
* `production_nearRamanujan_of_depth89` : for `|G| = 2^30` and `2^158 ≤ q ≤ 3 · 2^158`,
  `DCEnergyBoundWithConstant G 89 K` gives `GeneralizedPaleyNearRamanujan (2.05 · K) ψ G`,
  i.e. `‖η_b‖² ≤ 2.05 · K · |G| · log(q/|G|)`.  With `K = 1` the constant `2.05` is within
  `2.5%` of the Gaussian extreme-value value `2`; a constant `K > 1` multiplies it by `K`.

## What is NOT proved

No instance of `DCEnergyBoundWithConstant` at the production shape is proved, for any `K`.
These are consumers.  The Paley/BGK core is untouched.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset

namespace ArkLib.ProximityGap.Frontier.S16L08ConstantKPeriodBound

open ArkLib.ProximityGap.SubgroupGaussSumSecondMoment
open ArkLib.ProximityGap.SubgroupGaussSumMoment
open ArkLib.ProximityGap.DCEnergyCorrection
open ArkLib.ProximityGap.InteriorWorstCaseIncompleteSum
open ArkLib.ProximityGap.Frontier.R240GeneralRFoldVariance

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Gauss periods of a multiplicative subgroup are constant on its dilation orbits. -/
theorem eta_mul_left (ψ : AddChar F ℂ) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    {a : F} (ha : a ∈ G) (b : F) : eta ψ G (a * b) = eta ψ G b := by
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  unfold eta
  refine Finset.sum_nbij' (fun y => a * y) (fun y => a⁻¹ * y) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact hmul a ha y hy
  · intro y hy
    exact hmul a⁻¹ (hinv a ha) y hy
  · intro y _
    rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
  · intro y _
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  · intro y _
    congr 1
    ring

/-- **Orbit sharpening.**  One nonzero frequency accounts for `|G|` equal terms of the nonzero
moment sum. -/
theorem card_mul_eta_pow_le_sum (ψ : AddChar F ℂ) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (r : ℕ) {b : F} (hb : b ≠ 0) :
    (G.card : ℝ) * ‖eta ψ G b‖ ^ (2 * r)
      ≤ ∑ c ∈ (Finset.univ : Finset F).erase (0 : F), ‖eta ψ G c‖ ^ (2 * r) := by
  have hinj : Set.InjOn (fun a : F => a * b) (G : Set F) := by
    intro x _ y _ hxy
    exact mul_right_cancel₀ hb hxy
  have hsub : G.image (fun a => a * b) ⊆ (Finset.univ : Finset F).erase 0 := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    simp [ha0, hb]
  have hconst : ∀ a ∈ G, ‖eta ψ G (a * b)‖ ^ (2 * r) = ‖eta ψ G b‖ ^ (2 * r) :=
    fun a ha => by rw [eta_mul_left ψ G hmul hinv h0 ha b]
  calc (G.card : ℝ) * ‖eta ψ G b‖ ^ (2 * r)
      = ∑ c ∈ G.image (fun a => a * b), ‖eta ψ G c‖ ^ (2 * r) := by
        rw [Finset.sum_image hinj, Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ (Finset.univ : Finset F).erase (0 : F), ‖eta ψ G c‖ ^ (2 * r) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => by positivity)

/-- The constant-`K` wall with the orbit factor:
`|G| · ‖η_b‖^{2r} ≤ q · K^r · (2r-1)‼ · |G|^r`. -/
theorem card_mul_eta_pow_le_of_dcEnergyBoundWithConstant
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    {r : ℕ} {K : ℝ} (h : DCEnergyBoundWithConstant G r K) {b : F} (hb : b ≠ 0) :
    (G.card : ℝ) * ‖eta ψ G b‖ ^ (2 * r)
      ≤ (Fintype.card F : ℝ)
          * (K ^ r * ((Nat.doubleFactorial (2 * r - 1) : ℝ) * (G.card : ℝ) ^ r)) :=
  (card_mul_eta_pow_le_sum ψ G hmul hinv h0 r hb).trans
    ((dcEnergyBoundWithConstant_iff_sum_nonzero_moment hψ G r K).mp h)

/-- **Constant-`K` period bound with an explicit budget.**  If `q · (2r-1)‼ ≤ |G| · C^r`, the
constant-`K` wall at depth `r` gives `‖η_b‖² ≤ C · K · |G|`. -/
theorem eta_sq_le_of_orbit_budget
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : 0 < G.card) {r : ℕ} (hr : 1 ≤ r) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hnum : (Fintype.card F : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ)
      ≤ (G.card : ℝ) * C ^ r)
    (h : DCEnergyBoundWithConstant G r K) {b : F} (hb : b ≠ 0) :
    ‖eta ψ G b‖ ^ 2 ≤ C * K * (G.card : ℝ) := by
  have h1 := card_mul_eta_pow_le_of_dcEnergyBoundWithConstant hψ G hmul hinv h0 h hb
  have hn : (0 : ℝ) < (G.card : ℝ) := by exact_mod_cast hG
  have hKn : (0 : ℝ) ≤ K ^ r * (G.card : ℝ) ^ r := by positivity
  have h3 : (G.card : ℝ) * (‖eta ψ G b‖ ^ 2) ^ r
      ≤ (G.card : ℝ) * (C * K * (G.card : ℝ)) ^ r := by
    calc (G.card : ℝ) * (‖eta ψ G b‖ ^ 2) ^ r
        = (G.card : ℝ) * ‖eta ψ G b‖ ^ (2 * r) := by rw [pow_mul]
      _ ≤ (Fintype.card F : ℝ)
            * (K ^ r * ((Nat.doubleFactorial (2 * r - 1) : ℝ) * (G.card : ℝ) ^ r)) := h1
      _ = ((Fintype.card F : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ))
            * (K ^ r * (G.card : ℝ) ^ r) := by ring
      _ ≤ ((G.card : ℝ) * C ^ r) * (K ^ r * (G.card : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_right hnum hKn
      _ = (G.card : ℝ) * (C * K * (G.card : ℝ)) ^ r := by
          rw [mul_pow, mul_pow]
          ring
  have h2 : (‖eta ψ G b‖ ^ 2) ^ r ≤ (C * K * (G.card : ℝ)) ^ r :=
    le_of_mul_le_mul_left h3 hn
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).mp h2

/-! ### Production shape: `|G| = 2^30`, `q ≤ 3 · 2^158` -/

/-- Budget transfer from the bound `q ≤ 3 · 2^158` on the field size. -/
theorem production_budget {G : Finset F} (hG : G.card = 2 ^ 30)
    (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158) {r : ℕ} {C : ℝ}
    (hnum : (3 * 2 ^ 158 : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) ≤ 2 ^ 30 * C ^ r) :
    (Fintype.card F : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) ≤ (G.card : ℝ) * C ^ r := by
  have hd : (0 : ℝ) ≤ (Nat.doubleFactorial (2 * r - 1) : ℝ) := by positivity
  have hcard : (G.card : ℝ) = 2 ^ 30 := by rw [hG]; norm_num
  rw [hcard]
  exact (mul_le_mul_of_nonneg_right hq hd).trans hnum

/-- **Production consumer, general depth.**  A constant-`K` wall at one depth `r` whose budget
constant `C` satisfies `C · K ≤ 2^21` gives the `2^51` worst-case bound that the depth-five
production weld consumes. -/
theorem production_worstCase_of_dcEnergyBoundWithConstant
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    {r : ℕ} (hr : 1 ≤ r) {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hnum : (3 * 2 ^ 158 : ℝ) * (Nat.doubleFactorial (2 * r - 1) : ℝ) ≤ 2 ^ 30 * C ^ r)
    (hCK : C * K ≤ 2 ^ 21)
    (h : DCEnergyBoundWithConstant G r K) :
    WorstCaseIncompleteSumBound ψ G (2 ^ 51) := by
  intro b hb
  have hGpos : 0 < G.card := by rw [hG]; positivity
  have hsq := eta_sq_le_of_orbit_budget hψ G hmul hinv h0 hGpos hr hK hC
    (production_budget hG hq hnum) h hb
  have hcard : (G.card : ℝ) = 2 ^ 30 := by rw [hG]; norm_num
  calc ‖eta ψ G b‖ ^ 2 ≤ C * K * (G.card : ℝ) := hsq
    _ = C * K * 2 ^ 30 := by rw [hcard]
    _ ≤ 2 ^ 21 * 2 ^ 30 := mul_le_mul_of_nonneg_right hCK (by positivity)
    _ = 2 ^ 51 := by norm_num

theorem budget_depth7 :
    (3 * 2 ^ 158 : ℝ) * (Nat.doubleFactorial (2 * 7 - 1) : ℝ) ≤ 2 ^ 30 * (2 ^ 21 : ℝ) ^ 7 := by
  have h : 3 * 2 ^ 158 * Nat.doubleFactorial (2 * 7 - 1) ≤ 2 ^ 30 * (2 ^ 21) ^ 7 := by
    decide +kernel
  exact_mod_cast h

theorem budget_depth20 :
    (3 * 2 ^ 158 : ℝ) * (Nat.doubleFactorial (2 * 20 - 1) : ℝ) ≤ 2 ^ 30 * (1400 : ℝ) ^ 20 := by
  have h : 3 * 2 ^ 158 * Nat.doubleFactorial (2 * 20 - 1) ≤ 2 ^ 30 * 1400 ^ 20 := by
    decide +kernel
  exact_mod_cast h

theorem budget_depth89 :
    (3 * 2 ^ 158 : ℝ) * (Nat.doubleFactorial (2 * 89 - 1) : ℝ) ≤ 2 ^ 30 * (181 : ℝ) ^ 89 := by
  have h : 3 * 2 ^ 158 * Nat.doubleFactorial (2 * 89 - 1) ≤ 2 ^ 30 * 181 ^ 89 := by
    decide +kernel
  exact_mod_cast h

/-- Depth 7, constant one: the in-tree `DCEnergyBound G 7` feeds the `2^51` consumer. -/
theorem production_worstCase_depth7
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    (h : DCEnergyBound G 7) : WorstCaseIncompleteSumBound ψ G (2 ^ 51) :=
  production_worstCase_of_dcEnergyBoundWithConstant hψ G hmul hinv h0 hG hq (r := 7)
    (by norm_num) (K := 1) (C := 2 ^ 21) (by norm_num) (by positivity) budget_depth7
    (by norm_num) (dcEnergyBoundWithConstant_one_of_dcEnergyBound G 7 h)

/-- Depth 20 tolerates the constant `K = 1400`. -/
theorem production_worstCase_depth20
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    (h : DCEnergyBoundWithConstant G 20 1400) : WorstCaseIncompleteSumBound ψ G (2 ^ 51) :=
  production_worstCase_of_dcEnergyBoundWithConstant hψ G hmul hinv h0 hG hq (r := 20)
    (by norm_num) (K := 1400) (C := 1400) (by norm_num) (by norm_num) budget_depth20
    (by norm_num) h

/-- Depth 89 tolerates the constant `K = 11000`. -/
theorem production_worstCase_depth89
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    (h : DCEnergyBoundWithConstant G 89 11000) : WorstCaseIncompleteSumBound ψ G (2 ^ 51) :=
  production_worstCase_of_dcEnergyBoundWithConstant hψ G hmul hinv h0 hG hq (r := 89)
    (by norm_num) (K := 11000) (C := 181) (by norm_num) (by norm_num) budget_depth89
    (by norm_num) h

/-- **Prize-scale period bound with constant `K`.**  At the production shape the depth-89 wall
with constant `K` gives `‖η_b‖² ≤ 181 · K · 2^30`: the loss against constant one is the factor
`K` (a factor `√K` in `‖η_b‖`). -/
theorem production_eta_sq_le_depth89
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    {K : ℝ} (hK : 0 ≤ K) (h : DCEnergyBoundWithConstant G 89 K) {b : F} (hb : b ≠ 0) :
    ‖eta ψ G b‖ ^ 2 ≤ 181 * K * 2 ^ 30 := by
  have hGpos : 0 < G.card := by rw [hG]; positivity
  have hsq := eta_sq_le_of_orbit_budget hψ G hmul hinv h0 hGpos (r := 89) (by norm_num) hK
    (C := 181) (by norm_num) (production_budget hG hq budget_depth89) h hb
  have hcard : (G.card : ℝ) = 2 ^ 30 := by rw [hG]; norm_num
  rwa [hcard] at hsq

/-- The depth-five production collision ceiling from the depth-20 wall with constant `1400`. -/
theorem production_depthFive_ceiling_of_depth20
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    (hq' : (2 : ℝ) ^ 158 ≤ (Fintype.card F : ℝ))
    (h : DCEnergyBoundWithConstant G 20 1400) :
    BGKDepthREnergyLaw.rEnergy G 5
      ≤ G112FiberCollisionVarianceIdentity.productionCollisionCeiling :=
  BGKNineBitGap.rEnergy_le_production_ceiling_sharp hψ G (by positivity) le_rfl
    (production_worstCase_depth20 hψ G hmul hinv h0 hG hq h) hG hq'

/-- `log(q/2^30) ≥ 88.3` for `q ≥ 2^158` (`128 · log 2 > 88.72`). -/
theorem production_log_ratio_ge {G : Finset F} (hG : G.card = 2 ^ 30)
    (hq' : (2 : ℝ) ^ 158 ≤ (Fintype.card F : ℝ)) :
    (883 / 10 : ℝ) ≤ Real.log ((Fintype.card F : ℝ) / (G.card : ℝ)) := by
  have hcard : (G.card : ℝ) = 2 ^ 30 := by rw [hG]; norm_num
  rw [hcard]
  have h1 : (2 : ℝ) ^ 128 ≤ (Fintype.card F : ℝ) / 2 ^ 30 := by
    rw [le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ 128 * 2 ^ 30 = 2 ^ 158 := by norm_num
      _ ≤ (Fintype.card F : ℝ) := hq'
  have h2 : Real.log ((2 : ℝ) ^ 128) ≤ Real.log ((Fintype.card F : ℝ) / 2 ^ 30) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 := Real.log_two_gt_d9
  push_cast at h2
  linarith

/-- **Prize-shape near-Ramanujan bound with constant `K`.**  For `|G| = 2^30` and
`2^158 ≤ q ≤ 3 · 2^158`, the depth-89 constant-`K` wall gives
`‖η_b‖² ≤ 2.05 · K · |G| · log(q/|G|)` for every `b ≠ 0`.  The loss against constant one is
exactly the factor `K`. -/
theorem production_nearRamanujan_of_depth89
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (G : Finset F)
    (hmul : ∀ x ∈ G, ∀ y ∈ G, x * y ∈ G) (hinv : ∀ x ∈ G, x⁻¹ ∈ G) (h0 : (0 : F) ∉ G)
    (hG : G.card = 2 ^ 30) (hq : (Fintype.card F : ℝ) ≤ 3 * 2 ^ 158)
    (hq' : (2 : ℝ) ^ 158 ≤ (Fintype.card F : ℝ))
    {K : ℝ} (hK : 0 ≤ K) (h : DCEnergyBoundWithConstant G 89 K) :
    GeneralizedPaleyRamanujan.GeneralizedPaleyNearRamanujan (205 / 100 * K) ψ G := by
  intro b hb
  have h1 := production_eta_sq_le_depth89 hψ G hmul hinv h0 hG hq hK h hb
  have hL := production_log_ratio_ge hG hq'
  have hcard : (G.card : ℝ) = 2 ^ 30 := by rw [hG]; norm_num
  rw [hcard] at hL ⊢
  have hK30 : (0 : ℝ) ≤ K * 2 ^ 30 := by positivity
  have h2 : K * 2 ^ 30 * (205 / 100 * (883 / 10 : ℝ))
      ≤ K * 2 ^ 30 * (205 / 100 * Real.log ((Fintype.card F : ℝ) / 2 ^ 30)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK30
  have h181 : (181 : ℝ) ≤ 205 / 100 * (883 / 10 : ℝ) := by norm_num
  calc ‖eta ψ G b‖ ^ 2 ≤ 181 * K * 2 ^ 30 := h1
    _ = K * 2 ^ 30 * 181 := by ring
    _ ≤ K * 2 ^ 30 * (205 / 100 * (883 / 10 : ℝ)) := mul_le_mul_of_nonneg_left h181 hK30
    _ ≤ K * 2 ^ 30 * (205 / 100 * Real.log ((Fintype.card F : ℝ) / 2 ^ 30)) := h2
    _ = 205 / 100 * K * 2 ^ 30 * Real.log ((Fintype.card F : ℝ) / 2 ^ 30) := by ring

end ArkLib.ProximityGap.Frontier.S16L08ConstantKPeriodBound

section AxiomAudit

open ArkLib.ProximityGap.Frontier.S16L08ConstantKPeriodBound

#print axioms eta_mul_left
#print axioms card_mul_eta_pow_le_of_dcEnergyBoundWithConstant
#print axioms eta_sq_le_of_orbit_budget
#print axioms production_worstCase_of_dcEnergyBoundWithConstant
#print axioms production_worstCase_depth7
#print axioms production_worstCase_depth20
#print axioms production_worstCase_depth89
#print axioms production_eta_sq_le_depth89
#print axioms production_depthFive_ceiling_of_depth20
#print axioms production_log_ratio_ge
#print axioms production_nearRamanujan_of_depth89

end AxiomAudit
