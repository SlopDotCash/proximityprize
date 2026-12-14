/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.CapacityBoundsProofs
import ArkLib.Extensions.Data.CodingTheory.ProximityGap.CapacityBounds.UniqueDecoding.LossyCurves
import ArkLib.Extensions.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Curve
import ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.CurveBridge
import ArkLib.Data.CodingTheory.ProximityGenerator.Interleaving
import ArkLib.Research.ProximityGap.Frontier.FieldUniformMcaIntervals

/-!
# Unconditional Unique-Decoding CA/MCA Discharges, Curve-MCA Bounds, and `2 ^ 30` Intervals

This module wires the newly integrated unique-decoding curve formalization
(`UniqueDecoding/Curves.lean`, `LossyCurves.lean`) and Johnson power-curve formalization
(`Johnson/CurveProbability.lean`) into `CapacityBounds`, `FieldUniformMcaIntervals`, and
`FineGridProductionMcaIntervals`:

1. **Unconditional discharge of `CodingTheory.bchks25_rs_epsCA_item2_residual` (ABF26 T4.9.2 /
   Issue #87), and R4.10 without residual hypotheses (`rs_epsCA_small_loss_r4_10_unconditional`)**:
   Proves degree-`M` polynomial-curve correlated agreement `rs_epsCA_curves_udr` and unconditionally
   discharges `bchks25_rs_epsCA_item2_residual` across all `0 ≤ δ_fld < δ_int` (including the edge
   case `δ_fld = 0`) over every finite field and every domain. The counting theorem behind it is
   `UniqueDecoding.card_goodCoeffs_le`, already on `main`. The R4.10 statement keeps its parameter
   hypotheses (`δ_min / 3 ≤ δ_fld`, `0 < γ < 1`, the no-floor-crossing condition `hcross`, the
   unique-decoding guard).
2. **Sub-lattice lossy-to-lossless MCA collapse and unconditional lossless UDR `epsMCA`**:
   Proves `lossyMcaError G MC δ loss = mcaError G MC δ` whenever `0 ≤ loss` and `loss · |ι| < 1`.
   Choosing `loss = γ / n` (`0 < γ < 1`) and `δ_int = δ_fld + γ / n` in
   `LossyCurves.lossyMcaError_le` yields unconditional lossless curve-MCA and line-`epsMCA` bounds
   across the unique-decoding range *without* ABF26 Lemma 4.6 or any floor-crossing side condition.
3. **Characteristic-free interleaved degree-`ℓ` curve-MCA polynomial bound**:
   simplifies the closed form of the Johnson power-curve bound already on `main`
   (`ReedSolomon.mcaError_univariatePowers_interleaved_johnson_le`, re-derived here from
   `exists_johnson_curve_exactPowerAgreement_line_mul`) with `johnsonExceptionCount_lt_closed` to
   `mcaError ≤ 342 · ℓ · n / (|F| · ρ · η ^ 3)` for all interleaved RS codes up to Johnson.
4. **Extended `JohnsonBudgetLadder` (`β ∈ {32, 34, 104, 112, 120}`), tightened moderate-field
   smooth failure ceilings (`![15/32, 47/64, 55/64, 119/128]`), and `N = 8192` first-order
   production intervals**:
   adds twenty field-uniform safe rungs for `|F| ≥ 2 ^ (128 + β)`. By exact arithmetic (not a
   Lean statement), the `β = 32` rungs and the rate-`1/2` `β = 34` rung are dominated by the
   unique-decoding bound of item 2 evaluated at `(n - k) / 2 - 1` errors. At
   `|F| ≥ 2 ^ 248` the rate-`1/2` rung reaches the finite-length Johnson floor `314,491,699`
   errors; the rate-`1/4` rung reaches `536,870,912` errors, one short of that floor
   (`536,870,913`). The smooth failure ceilings for `|F| < 2 ^ 181` drop by `4,194,304` to
   `25,165,824` errors against `FieldUniformMcaCeilings.universalFailureRadius`. The `N = 8192`
   slot certificates raise the safe radii of `FineGridProductionMcaIntervals` by one or two steps
   of `1 / 8192` for primes in `BudgetWindow` and for `FourRateListPrime246.K` (exported
   theorems); the private lemmas behind them hold for primes `p ≥ 2 ^ 240` or `p ≥ 2 ^ 243`, with
   no upper endpoint. These radii stay at or below the ones that
   `ScaledSquarefreeSafety.uniform_security` and `ScaledSquarefreeSafety.prime246_production`
   already give on the same fields, and on prime fields `p ≥ 2 ^ 225` rows 0 to 3 of
   `uniform_security` exceed every `β ≥ 104` rung, so on prime fields those rungs are dominated.
   All of these are lower or upper bounds; no threshold is determined.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.CarbonMCAGenCurveIntervals

open Finset Code
open _root_.ProximityGap
open CoreDefinitions ReedSolomon ReedSolomon.HiddenDerivative
open _root_.ProximityGap.JohnsonBudgetLadder _root_.ProximityGap.FieldUniformMcaIntervals
open _root_.ProximityGap.FineGridFirstOrderSecurity
open _root_.ProximityGap.FourRateSmoothMca128 _root_.ProximityGap.FourRateSmoothMcaLift
open scoped NNReal ENNReal ProbabilityTheory

/-! ## §1 Unconditional discharge of `bchks25_rs_epsCA_item2_residual` (T4.9.2) and R4.10 -/

private theorem card_div_le_ofReal {q c : ℕ} {B : ℝ} (hq : 0 < q) (hle : (c : ℝ) ≤ B) :
    ((c : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) ≤ ENNReal.ofReal (B / (q : ℝ)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have heq : ((c : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) = ENNReal.ofReal ((c : ℝ) / (q : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hqR, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hle hqR.le)

/-- **Unconditional degree-`M` Reed–Solomon curve correlated agreement in the UDR.** -/
theorem rs_epsCA_curves_udr
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (domain : ι ↪ F) (k M : ℕ) (δ_fld δ_int : ℝ≥0)
    (h_pos : 0 < δ_fld) (h_lt : δ_fld < δ_int)
    (h_udr : (δ_fld : ℝ) ≤ (1 - (k : ℝ) / Fintype.card ι) / 2 - 1 / Fintype.card ι) :
    epsCA_curves (F := F) (A := F) (ReedSolomon.code domain k : Set (ι → F)) M δ_fld δ_int ≤
      ENNReal.ofReal (M * max
        ((1 - (k : ℝ) / Fintype.card ι - δ_fld) /
          ((δ_fld : ℝ) * (1 - (k : ℝ) / Fintype.card ι - 2 * δ_fld)))
        ((δ_int : ℝ) / (δ_int - δ_fld)) / Fintype.card F) := by
  classical
  rw [epsCA_curves_eq_pmf]
  refine iSup_le fun u => ?_
  by_cases hjp : Code.jointProximity (C := (ReedSolomon.code domain k : Set (ι → F))) (u := u) δ_int
  · rw [ite_eq_left hjp]
    exact bot_le
  · rw [ite_eq_right hjp, prob_uniform_eq_card_filter_div_card]
    have hcard := CodingTheory.UniqueDecoding.card_goodCoeffs_le
      domain k M u δ_fld δ_int h_udr h_pos h_lt hjp
    exact card_div_le_ofReal Fintype.card_pos hcard

private theorem polynomialCurveEval_two {ι F : Type} [Field F] (u : Fin 2 → ι → F) (γ : F) :
    Curve.polynomialCurveEval u γ = u 0 + γ • u 1 := by
  funext i
  rw [CodingTheory.UniqueDecoding.polynomialCurveEval_apply, Fin.sum_univ_two]
  simp [Pi.add_apply, Pi.smul_apply]

private theorem mem_submod_of_relDist_le_zero
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) {w : ι → F} (h0 : δᵣ(w, (C : Set (ι → F))) ≤ (0 : ℝ≥0)) :
    w ∈ C := by
  have hd : Δ₀(w, (C : Set (ι → F))) ≤ ((0 : ℕ) : ℕ∞) := by
    have h := (Code.relDistFromCode_le_iff_distFromCode_le
      (u := w) (C := (C : Set (ι → F))) (δ := 0)).1 h0
    simpa using h
  obtain ⟨c, hc, hwc⟩ := (Code.closeToCode_iff_closeToCodeword_of_minDist
    (u := w) (C := (C : Set (ι → F))) (e := 0)).1 hd
  have heq : w = c := hammingDist_eq_zero.mp (Nat.le_zero.mp hwc)
  exact heq ▸ hc

private theorem zero_fld_card_le_one
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (ι → F)) (u : WordStack F (Fin 2) ι) (δ_int : ℝ≥0)
    (hjp : ¬ Code.jointProximity (C := (C : Set (ι → F))) (u := u) δ_int) :
    (Finset.univ.filter (fun γ : F => δᵣ(u 0 + γ • u 1, (C : Set (ι → F))) ≤ 0)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro γ₁ γ₂ h₁ h₂
  by_contra hne
  have hw₁ : u 0 + γ₁ • u 1 ∈ C := mem_submod_of_relDist_le_zero C (Finset.mem_filter.mp h₁).2
  have hw₂ : u 0 + γ₂ • u 1 ∈ C := mem_submod_of_relDist_le_zero C (Finset.mem_filter.mp h₂).2
  have hd_ne : γ₁ - γ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hsub_eq : (u 0 + γ₁ • u 1) - (u 0 + γ₂ • u 1) = (γ₁ - γ₂) • u 1 := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdu₁ : (γ₁ - γ₂) • u 1 ∈ C := hsub_eq ▸ C.sub_mem hw₁ hw₂
  have hu₁ : u 1 ∈ C := by
    simpa [inv_smul_smul₀ hd_ne] using C.smul_mem (γ₁ - γ₂)⁻¹ hdu₁
  have hu₀ : u 0 ∈ C := by
    have : (u 0 + γ₁ • u 1) - γ₁ • u 1 = u 0 := add_sub_cancel_right _ _
    exact this ▸ C.sub_mem hw₁ (C.smul_mem γ₁ hu₁)
  apply hjp
  rw [← Code.jointAgreement_iff_jointProximity]
  refine ⟨Finset.univ, ?_, u, fun j => ⟨by fin_cases j <;> assumption, fun idx _ => ?_⟩⟩
  · rw [Finset.card_univ]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) tsub_le_self
  · simp

/-- **Unconditional Reed–Solomon affine-line CA bound in the UDR (without the `δ_min / 3` guard).**
Holds for all `0 ≤ δ_fld < δ_int` with `δ_fld ≤ (1 - ρ) / 2 - 1 / n`. -/
theorem rs_epsCA_udr_unconditional
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (domain : ι ↪ F) (k : ℕ) (δ_fld δ_int : ℝ≥0)
    (h_lt : δ_fld < δ_int)
    (h_udr : (δ_fld : ℝ) ≤ (1 - (k : ℝ) / Fintype.card ι) / 2 - 1 / Fintype.card ι) :
    let n : ℝ := Fintype.card ι
    let ρ : ℝ := k / n
    let bound : ℝ :=
      max ((1 - ρ - δ_fld) / (δ_fld * (1 - ρ - 2 * δ_fld) * Fintype.card F))
          ((δ_int : ℝ) / ((δ_int - δ_fld) * Fintype.card F))
    epsCA (F := F) (A := F) (ReedSolomon.code domain k : Set (ι → F)) δ_fld δ_int ≤
      ENNReal.ofReal bound := by
  classical
  dsimp only
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ δ_fld) with rfl | h_pos
  · rw [epsCA_eq_pmf]
    refine iSup_le fun u => ?_
    by_cases hjp :
        Code.jointProximity (C := (ReedSolomon.code domain k : Set (ι → F))) (u := u) δ_int
    · rw [ite_eq_left hjp]
      exact bot_le
    · rw [ite_eq_right hjp, prob_uniform_eq_card_filter_div_card]
      have hc1 := zero_fld_card_le_one (ReedSolomon.code domain k) u δ_int hjp
      refine (card_div_le_ofReal Fintype.card_pos (by exact_mod_cast hc1 : _ ≤ (1 : ℝ))).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hδ_int_R : (0 : ℝ) < δ_int := by exact_mod_cast h_lt
      have heq_t2 : (δ_int : ℝ) / (((δ_int : ℝ) - ((0 : ℝ≥0) : ℝ)) * Fintype.card F) =
          1 / (Fintype.card F : ℝ) := by
        rw [NNReal.coe_zero, sub_zero]
        field_simp [hδ_int_R.ne', hqR.ne']
      rw [← heq_t2]
      exact le_max_right _ _
  · rw [epsCA_eq_pmf]
    refine iSup_le fun u => ?_
    by_cases hjp :
        Code.jointProximity (C := (ReedSolomon.code domain k : Set (ι → F))) (u := u) δ_int
    · rw [ite_eq_left hjp]
      exact bot_le
    · rw [ite_eq_right hjp, prob_uniform_eq_card_filter_div_card]
      have hfilt : (Finset.univ.filter (fun γ : F =>
          δᵣ(u 0 + γ • u 1, (ReedSolomon.code domain k : Set (ι → F))) ≤ δ_fld)) =
          CodingTheory.UniqueDecoding.goodCoeffs domain k u δ_fld := by
        ext γ
        simp only [CodingTheory.UniqueDecoding.goodCoeffs, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rw [polynomialCurveEval_two u γ]
      rw [hfilt]
      have hcard := CodingTheory.UniqueDecoding.card_goodCoeffs_le
        domain k 1 u δ_fld δ_int h_udr h_pos h_lt hjp
      rw [Nat.cast_one, one_mul] at hcard
      refine (card_div_le_ofReal Fintype.card_pos hcard).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← max_div_div_right hqR.le, div_div, div_div]

/-- **Unconditional discharge of `CodingTheory.bchks25_rs_epsCA_item2_residual` (ABF26 T4.9.2).** -/
theorem bchks25_rs_epsCA_item2_holds
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    CodingTheory.bchks25_rs_epsCA_item2_residual (ι := ι) (F := F) :=
  fun domain k δ_fld δ_int _h_dmin h_lt h_udr =>
    rs_epsCA_udr_unconditional domain k δ_fld δ_int h_lt h_udr

/-- **Unconditional ABF26 Remark 4.10 small-loss CA bound (with zero residual hypotheses).** -/
theorem rs_epsCA_small_loss_r4_10_unconditional
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (domain : ι ↪ F) (k : ℕ) (δ_fld γ : ℝ≥0)
    (h_dmin : (Code.minDist ((ReedSolomon.code domain k : Set (ι → F))) : ℝ)
                / Fintype.card ι / 3 ≤ δ_fld)
    (hγ_pos : 0 < γ) (hγ_lt : (γ : ℝ) < 1)
    (hcross : δ_fld * (Fintype.card ι : ℝ≥0) + γ <
        (Nat.floor (δ_fld * (Fintype.card ι : ℝ≥0)) : ℝ≥0) + 1)
    (h_udr : (δ_fld : ℝ) ≤ (1 - (k : ℝ) / Fintype.card ι) / 2 - 1 / Fintype.card ι) :
    let n : ℝ := Fintype.card ι
    let ρ : ℝ := k / n
    let bound : ℝ :=
      max ((1 - ρ - δ_fld) / (δ_fld * (1 - ρ - 2 * δ_fld) * Fintype.card F))
          ((n * δ_fld + γ) / (γ * Fintype.card F))
    epsCA (F := F) (A := F) (ReedSolomon.code domain k : Set (ι → F)) δ_fld δ_fld ≤
      ENNReal.ofReal bound := by
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ_pos
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact CodingTheory.rs_epsCA_small_loss_r4_10 domain k δ_fld γ h_dmin hγ_pos hγ_lt hcross h_udr
    (bchks25_rs_epsCA_item2_holds domain k δ_fld _ h_dmin
      (CodingTheory.r4_10_delta_lt_nearby δ_fld γ hγ_pos) h_udr)
    (by
      dsimp only
      apply le_of_eq
      congr 1
      push_cast
      field_simp [hnR.ne', hγR.ne', hqR.ne']
      ring)

/-! ## §2 Sub-lattice lossy-to-lossless MCA collapse and unconditional lossless UDR `epsMCA` -/

/-- **Sub-lattice lossy-to-lossless MCA equivalence.**
Whenever `0 ≤ loss` and `loss · |ι| < 1`, dropping at most `loss · |ι| < 1` coordinates of a
finite subset `T` forces `T' = T`, so `IsLossyMCA` coincides with lossless `IsMCA`. -/
theorem isLossyMCA_iff_isMCA_of_mul_card_lt_one
    {ι F ℓ S A : Type} [Fintype ι] [Field F] [Fintype ℓ] [Nonempty S] [Fintype S]
    [AddCommMonoid A] [Module F A]
    (G : Generator S ℓ F) (MC : ModuleCode ι F A) (x : S) (U : ℓ → ι → A)
    (δ loss : ℝ) (hloss_nn : 0 ≤ loss) (hloss_lt : loss * Fintype.card ι < 1) :
    IsLossyMCA G MC x U δ loss ↔ IsMCA G MC x U δ := by
  constructor
  · intro h
    exact (isLossyMCA_zero_iff G MC x U δ).mp (h.of_loss_le hloss_nn)
  · rintro ⟨T, hT, hv, j, hj⟩
    refine ⟨T, hT, hv, fun T' hT' hcard => ⟨j, ?_⟩⟩
    have hlt_succ : (T.card : ℝ) < (T'.card : ℝ) + 1 := by linarith
    have hnat_lt : T.card < T'.card + 1 := by exact_mod_cast hlt_succ
    rw [Finset.eq_of_subset_of_card_le hT' (by omega)]
    exact hj

/-- **Lossy MCA error equals lossless MCA error whenever `0 ≤ loss` and `loss · |ι| < 1`.** -/
theorem lossyMcaError_eq_mcaError_of_mul_card_lt_one
    {ι F ℓ S A : Type} [Fintype ι] [Field F] [Fintype ℓ]
    [Nonempty S] [Fintype S] [SampleableType S] [AddCommMonoid A] [Module F A]
    (G : Generator S ℓ F) (MC : ModuleCode ι F A) (δ loss : ℝ)
    (hloss_nn : 0 ≤ loss) (hloss_lt : loss * Fintype.card ι < 1) :
    lossyMcaError G MC δ loss = mcaError G MC δ := by
  unfold lossyMcaError mcaError
  refine iSup_congr fun U => prEvent_congr _ _ _ fun x => ?_
  exact isLossyMCA_iff_isMCA_of_mul_card_lt_one G MC x U δ loss hloss_nn hloss_lt

/-- **Unconditional lossless degree-`M` Reed–Solomon curve MCA bound in the UDR.**
For any `0 < γ < 1`, instantiating `LossyCurves.lossyMcaError_le` at `loss = γ / n` (`loss · n < 1`)
and `δ_int = δ_fld + γ / n` yields the lossless Remark 4.10 curve-MCA bound without any
boundary-crossing guard or external Lemma 4.6 admit, including for interleaved codes. -/
theorem rs_mcaError_powers_udr_unconditional
    {ι κ : Type} [Fintype ι] [Nonempty ι] [Finite κ]
    {F : Type} [Field F] [Fintype F] [SampleableType F]
    (domain : ι ↪ F) (k M : ℕ) (δ_fld γ : ℝ≥0)
    (h_pos : 0 < δ_fld) (hγ_pos : 0 < γ) (hγ_lt : (γ : ℝ) < 1)
    (h_udr : (δ_fld : ℝ) ≤ (1 - (k : ℝ) / Fintype.card ι) / 2 - 1 / Fintype.card ι) :
    let n : ℝ := Fintype.card ι
    let ρ : ℝ := k / n
    mcaError (univariatePowersGenerator F M)
        ((ReedSolomon.code domain k : ModuleCode ι F F) ^⋈ κ) δ_fld ≤
      ENNReal.ofReal (M * max
        ((1 - ρ - δ_fld) / (δ_fld * (1 - ρ - 2 * δ_fld)))
        ((n * δ_fld + γ) / γ) / Fintype.card F) := by
  classical
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ_pos
  let loss : ℝ := (γ : ℝ) / Fintype.card ι
  let δ_int : ℝ≥0 := δ_fld + γ / (Fintype.card ι : ℝ≥0)
  have hloss_pos : 0 < loss := div_pos hγR hnR
  have hloss_mul : loss * Fintype.card ι = (γ : ℝ) := div_mul_cancel₀ (γ : ℝ) hnR.ne'
  have hlt : δ_fld < δ_int := CodingTheory.r4_10_delta_lt_nearby δ_fld γ hγ_pos
  have hstep1 : mcaError (univariatePowersGenerator F M)
      ((ReedSolomon.code domain k : ModuleCode ι F F) ^⋈ κ) δ_fld ≤
      mcaError (univariatePowersGenerator F M) (ReedSolomon.code domain k) δ_fld :=
    mcaError_moduleInterleavedCode_le_of_card_le _ _ _ le_rfl
  have hstep2 : mcaError (univariatePowersGenerator F M) (ReedSolomon.code domain k) δ_fld =
      lossyMcaError (univariatePowersGenerator F M) (ReedSolomon.code domain k) δ_fld loss :=
    (lossyMcaError_eq_mcaError_of_mul_card_lt_one _ _ _ _ hloss_pos.le
      (hloss_mul.trans_lt hγ_lt)).symm
  have hstep3 := CodingTheory.UniqueDecoding.lossyMcaError_le
    domain k M δ_fld δ_int loss h_udr h_pos hlt hloss_pos
  refine hstep1.trans ((hstep2.trans_le hstep3).trans_eq ?_)
  congr 1
  unfold CodingTheory.UniqueDecoding.lossyBound
  have ht2 : (δ_int : ℝ) / ((δ_int : ℝ) - (δ_fld : ℝ)) =
      ((Fintype.card ι : ℝ) * δ_fld + γ) / γ := by
    dsimp [δ_int]
    push_cast
    field_simp [hnR.ne', hγR.ne']
    ring
  have ht3 : (δ_int : ℝ) / loss = ((Fintype.card ι : ℝ) * δ_fld + γ) / γ := by
    dsimp [δ_int, loss]
    push_cast
    field_simp [hnR.ne', hγR.ne']
  rw [ht2, ht3, max_eq_left (le_max_right _ _)]

/-- **Unconditional lossless `epsMCA` Remark 4.10 bound in the UDR (no Lemma 4.6).** -/
theorem rs_epsMCA_udr_unconditional
    {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (domain : ι ↪ F) (k : ℕ) (δ_fld γ : ℝ≥0)
    (h_pos : 0 < δ_fld) (hγ_pos : 0 < γ) (hγ_lt : (γ : ℝ) < 1)
    (h_udr : (δ_fld : ℝ) ≤ (1 - (k : ℝ) / Fintype.card ι) / 2 - 1 / Fintype.card ι) :
    let n : ℝ := Fintype.card ι
    let ρ : ℝ := k / n
    epsMCA (F := F) (A := F) (ReedSolomon.code domain k : Set (ι → F)) δ_fld ≤
      ENNReal.ofReal (max
        ((1 - ρ - δ_fld) / (δ_fld * (1 - ρ - 2 * δ_fld) * Fintype.card F))
        ((n * δ_fld + γ) / (γ * Fintype.card F))) := by
  classical
  let : SampleableType F := SampleableType.ofFintype F
  rw [epsMCA_eq_mcaError]
  have hgen : mcaError (AffineLineGenerator F) (ReedSolomon.code domain k) (δ_fld : ℝ) =
      mcaError (univariatePowersGenerator F 1) (ReedSolomon.code domain k) (δ_fld : ℝ) := by
    unfold mcaError
    refine iSup_congr fun U => prEvent_congr _ _ _ fun z => ?_
    have hword : (fun i => ∑ j : Fin 2, AffineLineGenerator F z j • U j i) =
        (fun i => ∑ j : Fin 2, univariatePowersGenerator F 1 z j • U j i) := by
      funext i
      simp [AffineLineGenerator, univariatePowersGenerator, Fin.sum_univ_two]
    unfold IsMCA
    simp only [hword]
  rw [hgen]
  have h1 : mcaError (univariatePowersGenerator F 1) (ReedSolomon.code domain k) (δ_fld : ℝ) ≤
      ENNReal.ofReal (1 * max
        ((1 - (k : ℝ) / Fintype.card ι - δ_fld) /
          ((δ_fld : ℝ) * (1 - (k : ℝ) / Fintype.card ι - 2 * δ_fld)))
        (((Fintype.card ι : ℝ) * δ_fld + γ) / γ) / Fintype.card F) := by
    have hstep2 : mcaError (univariatePowersGenerator F 1) (ReedSolomon.code domain k) δ_fld =
        lossyMcaError (univariatePowersGenerator F 1) (ReedSolomon.code domain k) δ_fld
          ((γ : ℝ) / Fintype.card ι) :=
      (lossyMcaError_eq_mcaError_of_mul_card_lt_one _ _ _ _
        (div_pos (by exact_mod_cast hγ_pos) (by exact_mod_cast Fintype.card_pos)).le
        ((div_mul_cancel₀ (γ : ℝ) (by exact_mod_cast Fintype.card_ne_zero)).trans_lt hγ_lt)).symm
    have hstep3 := CodingTheory.UniqueDecoding.lossyMcaError_le
      domain k 1 δ_fld (δ_fld + γ / (Fintype.card ι : ℝ≥0)) ((γ : ℝ) / Fintype.card ι)
      h_udr h_pos (CodingTheory.r4_10_delta_lt_nearby δ_fld γ hγ_pos)
      (div_pos (by exact_mod_cast hγ_pos) (by exact_mod_cast Fintype.card_pos))
    refine (hstep2.trans_le hstep3).trans_eq ?_
    congr 1
    have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hγR : (0 : ℝ) < γ := by exact_mod_cast hγ_pos
    unfold CodingTheory.UniqueDecoding.lossyBound
    have ht2 : ((δ_fld + γ / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ) /
        (((δ_fld + γ / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ) - (δ_fld : ℝ)) =
        ((Fintype.card ι : ℝ) * δ_fld + γ) / γ := by
      push_cast; field_simp [hnR.ne', hγR.ne']; ring
    have ht3 : ((δ_fld + γ / (Fintype.card ι : ℝ≥0) : ℝ≥0) : ℝ) /
        ((γ : ℝ) / Fintype.card ι) = ((Fintype.card ι : ℝ) * δ_fld + γ) / γ := by
      push_cast; field_simp [hnR.ne', hγR.ne']
    rw [ht2, ht3, max_eq_left (le_max_right _ _), Nat.cast_one]
  refine h1.trans_eq ?_
  congr 1
  rw [one_mul, ← max_div_div_right (Nat.cast_nonneg _), div_div, div_div]

/-! ## §3 Characteristic-free interleaved curve-MCA polynomial bound up to Johnson -/

private theorem mcaError_mono_radius
    {ι F ℓ S A : Type} [Fintype ι] [Field F] [Fintype ℓ]
    [Nonempty S] [Fintype S] [SampleableType S] [AddCommMonoid A] [Module F A]
    (G : Generator S ℓ F) (MC : ModuleCode ι F A) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    mcaError G MC r₁ ≤ mcaError G MC r₂ := by
  refine iSup_mono fun _ => prEvent_mono _ _ _ fun _ h => ?_
  obtain ⟨T, hT, hv, hj⟩ := h
  refine ⟨T, ?_, hv, hj⟩
  have : (Fintype.card ι : ℝ) * (1 - r₂) ≤ (Fintype.card ι : ℝ) * (1 - r₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact this.trans hT

private theorem powers_interleaved_johnson_le
    {ι κ : Type} [Fintype ι] [Finite κ]
    {F : Type} [Field F] [Fintype F] [SampleableType F]
    (domain : ι ↪ F) {d ℓ : ℕ} {eta : ℝ}
    (hd1 : 1 ≤ d) (hdn2 : d ≤ Fintype.card ι - 2) (heta : 0 < eta) (hℓ : 0 < ℓ)
    (ha : johnsonAgreement (Fintype.card ι) d eta ≤ 1) :
    mcaError (univariatePowersGenerator F ℓ)
        ((ReedSolomon.code domain (d + 1) : ModuleCode ι F F) ^⋈ κ)
        (1 - johnsonAgreement (Fintype.card ι) d eta) ≤
      min 1 (ENNReal.ofReal (ℓ * johnsonExceptionCount (Fintype.card ι) d
        ⌈johnsonAgreement (Fintype.card ι) d eta * Fintype.card ι⌉₊ eta /
          (Fintype.card F : ℝ))) := by
  classical
  set n := Fintype.card ι
  set A := ⌈johnsonAgreement n d eta * n⌉₊
  have hAn : A ≤ n := Nat.ceil_le.mpr (by nlinarith [Nat.cast_nonneg n (α := ℝ)])
  refine (mcaError_moduleInterleavedCode_le_of_card_le _ _ _ le_rfl).trans ?_
  refine le_min (mcaError_le_one _ _ _) ?_
  refine ProximityGap.mcaError_powers_le_of_exactPowerAgreement (d + 1) domain ℓ A _ _ ?_
    (fun values => ?_)
  · rw [show (n : ℝ) * (1 - (1 - johnsonAgreement n d eta)) = johnsonAgreement n d eta * n by ring]
  · let e := (Fintype.equivFin ι).symm
    obtain ⟨ex, hcard, hgood⟩ := exists_johnson_curve_exactPowerAgreement_line_mul
      (e.toEmbedding.trans domain) (fun t => values t ∘ e) hd1 hdn2 heta hℓ (Nat.le_ceil _) hAn
    refine ⟨ex, hcard, fun z hz P hP hA => ?_⟩
    apply ProximityGap.hasExactPowerAgreement_of_comp_equiv e domain values z P
    apply hgood z hz P hP
    change A ≤ (polynomialAgreementSet (e.toEmbedding.trans domain)
      (powerBatchedWord values z ∘ e) P).card
    rwa [ProximityGap.polynomialAgreementSet_card_comp_equiv]

/-- **Characteristic-free interleaved degree-`ℓ` curve-MCA polynomial bound up to Johnson.**
Wires the Johnson power-curve exact-agreement theorem to give
`mcaError ≤ 342 · ℓ · n / (|F| · ρ · η ^ 3)` over *every* finite field `F` and *every*
injective domain `D : ι ↪ F` (`2 ≤ k ≤ n - 1`). -/
theorem interleaved_powers_johnson_poly_bound
    {ι κ : Type} [Fintype ι] [Finite κ]
    {F : Type} [Field F] [Fintype F] [SampleableType F]
    (domain : ι ↪ F) {k ℓ : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ Fintype.card ι) (hℓ : 0 < ℓ)
    {δ η : ℝ≥0} (hη : 0 < η)
    (hδ : (δ : ℝ) ≤ 1 - Real.sqrt (((k - 1 : ℕ) : ℝ) / Fintype.card ι) - (η : ℝ)) :
    let n : ℝ := Fintype.card ι
    let ρ : ℝ := (k : ℝ) / n
    mcaError (univariatePowersGenerator F ℓ)
        ((ReedSolomon.code domain k : ModuleCode ι F F) ^⋈ κ) (δ : ℝ) ≤
      ENNReal.ofReal (342 * (ℓ : ℝ) * n / (Fintype.card F * ρ * (η : ℝ) ^ 3)) := by
  let nNat := Fintype.card ι
  let d := k - 1
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hdn2 : d ≤ nNat - 2 := by dsimp [d, nNat]; omega
  have hnR : (0 : ℝ) < nNat := by exact_mod_cast (show 0 < nNat by omega)
  have hηR : (0 : ℝ) < η := by exact_mod_cast hη
  have hδ_nn : (0 : ℝ) ≤ δ := δ.coe_nonneg
  have ha_le : johnsonAgreement nNat d (η : ℝ) ≤ 1 := by
    unfold johnsonAgreement johnsonRhoMinus
    linarith [hδ, hδ_nn]
  have hr_le : (δ : ℝ) ≤ 1 - johnsonAgreement nNat d (η : ℝ) := by
    unfold johnsonAgreement johnsonRhoMinus
    change (δ : ℝ) ≤ 1 - (Real.sqrt (((k - 1 : ℕ) : ℝ) / Fintype.card ι) + (η : ℝ))
    linarith [hδ]
  have hk_eq : k = d + 1 := by dsimp [d]; omega
  rw [hk_eq]
  refine (mcaError_mono_radius _ _ hr_le).trans ?_
  refine (powers_interleaved_johnson_le
    domain hd1 hdn2 hηR hℓ ha_le).trans ?_
  refine (min_le_right _ _).trans (ENNReal.ofReal_le_ofReal ?_)
  have hclosed := (johnsonExceptionCount_lt_closed hd1 hdn2 hηR (Nat.le_ceil _)).le
  have hη_le_one : (η : ℝ) ≤ 1 := by
    unfold johnsonAgreement at ha_le
    linarith [Real.sqrt_nonneg (johnsonRhoMinus nNat d), ha_le]
  have h1_le_inv : 1 ≤ 1 / (η : ℝ) := (le_div_iff₀ hηR).mpr (by linarith)
  have hsqrt_le_1 : Real.sqrt (johnsonRhoMinus nNat d) ≤ 1 :=
    Real.sqrt_le_one.mpr (johnsonRhoMinus_lt_one (by omega)).le
  have hceil_le :
      (⌈Real.sqrt (johnsonRhoMinus nNat d) / (2 * (η : ℝ))⌉₊ : ℝ) ≤ 3 / (2 * (η : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one
      (div_nonneg (Real.sqrt_nonneg (johnsonRhoMinus nNat d))
        (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ)))
    have hdiv_le : Real.sqrt (johnsonRhoMinus nNat d) / (2 * (η : ℝ)) ≤ 1 / (2 * (η : ℝ)) :=
      div_le_div_of_nonneg_right hsqrt_le_1 (by positivity)
    linarith [h1_le_inv, show 3 / (2 * (η : ℝ)) - 1 / (2 * (η : ℝ)) = 1 / (η : ℝ) by ring]
  have hM_le : (johnsonM nNat d (η : ℝ) : ℝ) ≤ 3 / (η : ℝ) := by
    unfold johnsonM
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · linarith [hceil_le, one_div_pos.mpr hηR,
        show 3 / (2 * (η : ℝ)) = (3 / 2) * (1 / (η : ℝ)) by ring,
        show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring]
    · rw [Nat.cast_ofNat]
      have : (3 : ℝ) * 1 ≤ 3 * (1 / (η : ℝ)) :=
        mul_le_mul_of_nonneg_left h1_le_inv (by norm_num)
      linarith [show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring]
  have hT_le : johnsonT nNat d (η : ℝ) ≤ 4 / (η : ℝ) := by
    unfold johnsonT
    linarith [hM_le, h1_le_inv,
      show 3 / (η : ℝ) = 3 * (1 / (η : ℝ)) by ring,
      show 4 / (η : ℝ) = 4 * (1 / (η : ℝ)) by ring]
  have hT_nn : 0 ≤ johnsonT nNat d (η : ℝ) := by unfold johnsonT; positivity
  have hrho_ge : (((d + 1 : ℕ) : ℝ) / nNat) / 2 ≤ johnsonRhoMinus nNat d := by
    unfold johnsonRhoMinus
    have hk2d : ((d + 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (show d + 1 ≤ 2 * d by omega)
    rw [div_div, div_le_div_iff₀ (by positivity) hnR]
    nlinarith
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) / nNat := by positivity
  have hmain : johnsonExceptionCount nNat d ⌈johnsonAgreement nNat d (η : ℝ) * nNat⌉₊ (η : ℝ) ≤
      342 * (nNat : ℝ) / ((((d + 1 : ℕ) : ℝ) / nNat) * (η : ℝ) ^ 3) := by
    calc johnsonExceptionCount nNat d ⌈johnsonAgreement nNat d (η : ℝ) * nNat⌉₊ (η : ℝ)
        ≤ (8 / 3 : ℝ) * nNat * johnsonT nNat d (η : ℝ) ^ 3 / johnsonRhoMinus nNat d := hclosed
      _ ≤ (8 / 3 : ℝ) * nNat * (4 / (η : ℝ)) ^ 3 / ((((d + 1 : ℕ) : ℝ) / nNat) / 2) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT_nn hT_le 3) (by positivity))
            (by positivity) hrho_ge
      _ = (1024 / 3 : ℝ) * nNat / ((((d + 1 : ℕ) : ℝ) / nNat) * (η : ℝ) ^ 3) := by
          field_simp [hηR.ne', hkR.ne']; ring
      _ ≤ 342 * (nNat : ℝ) / ((((d + 1 : ℕ) : ℝ) / nNat) * (η : ℝ) ^ 3) := by
          gcongr; norm_num
  calc (ℓ : ℝ) * johnsonExceptionCount nNat d ⌈johnsonAgreement nNat d (η : ℝ) * nNat⌉₊ (η : ℝ) /
        (Fintype.card F : ℝ)
      ≤ (ℓ : ℝ) * (342 * (nNat : ℝ) / ((((d + 1 : ℕ) : ℝ) / nNat) * (η : ℝ) ^ 3)) /
        (Fintype.card F : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)) hqR.le
    _ = 342 * (ℓ : ℝ) * nNat / (Fintype.card F * (((d + 1 : ℕ) : ℝ) / nNat) * (η : ℝ) ^ 3) := by
        field_simp [hqR.ne', hkR.ne', hηR.ne']

/-! ## §4 Extended `JohnsonBudgetLadder`, moderate-field ceilings, and `N = 8192` intervals -/

/-- Twenty new weighted-Johnson rungs at `n = 2 ^ 30` for exponents `β ∈ {32, 34, 104, 112, 120}`,
extending `JohnsonBudgetLadder.productionRungs` (`β ∈ {36..96}`) to `|F| ≥ 2 ^ 160` and
`|F| ≥ 2 ^ 248`. At `β = 120` the rate-`1/2` rung is safe through the finite-length Johnson floor
`314,491,699` errors and the rate-`1/4` rung through `536,870,912` errors, one short of that
floor (`536,870,913`). The `β = 32` rungs are below the unique-decoding radius. -/
def extendedRungs : List Rung := [
  ⟨536870912, 858993459, 1, 1, 2, 32⟩, ⟨268435456, 728610524, 1, 1, 3, 32⟩,
  ⟨134217728, 640115318, 1, 1, 6, 32⟩, ⟨67108864, 581610155, 1, 2, 2, 32⟩,
  ⟨536870912, 843611250, 1, 1, 4, 34⟩, ⟨268435456, 671088640, 1, 2, 4, 34⟩,
  ⟨134217728, 529806818, 1, 2, 8, 34⟩, ⟨67108864, 418139844, 1, 3, 7, 34⟩,
  ⟨536870912, 759250137, 11944379, 16891900, 183913844561528, 104⟩,
  ⟨268435456, 536870927, 11744051, 23488099, 229871500543297, 104⟩,
  ⟨134217728, 379625077, 10136240, 28669613, 307632666451301, 104⟩,
  ⟨67108864, 268435468, 9586980, 38347917, 367641060734727, 104⟩,
  ⟨536870912, 759250127, 55969312, 79152557, 4038186263487913, 112⟩,
  ⟨268435456, 536870914, 49213166, 98426329, 16146257277589092, 112⟩,
  ⟨134217728, 379625064, 55306542, 156430521, 9158643373662578, 112⟩,
  ⟨67108864, 268435458, 28521267, 114085066, 8134629332056527, 112⟩,
  ⟨536870912, 759250125, 212945207, 301149997, 58455031724584469, 120⟩,
  ⟨268435456, 536870912, 147639500, 295278998, 145316183311550258, 120⟩,
  ⟨134217728, 379625063, 69303286, 196019292, 54660965653084350, 120⟩,
  ⟨67108864, 268435458, 28521267, 114085066, 8134629332056527, 120⟩]

/-- Kernel verification of all twenty `extendedRungs` at `n = 2 ^ 30`. -/
theorem extendedRungs_valid : ∀ r ∈ extendedRungs, r.Valid (2 ^ 30) := by
  intro r hr
  simp only [extendedRungs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem threshold_eq_prize :
    ENNReal.ofReal (1 / (2 : ℝ) ^ 128) = ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  norm_num [prizeThreshold, ENNReal.ofReal_div_of_pos]

/-- Every rung in `extendedRungs` bounds `mcaDeltaStar` from below over *every* finite field with
`|F| ≥ 2 ^ (128 + β)` and *every* injective `2 ^ 30`-point domain. -/
theorem extendedRung_le_mcaDeltaStar
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (dom : Fin (2 ^ 30) ↪ F) {r : Rung} (hr : r ∈ extendedRungs)
    (hF : 2 ^ (128 + r.β) ≤ Fintype.card F) (width : ℕ) [NeZero width] :
    rungRadius r ≤ MCAThresholdLedger.mcaDeltaStar (F := F)
      ((ReedSolomon.code dom r.k : Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width))
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType F := SampleableType.ofFintype F
  have hval := extendedRungs_valid r hr
  have hA : r.A ≤ 2 ^ 30 := hval.2.2.1
  have hcoe : ((rungRadius r : ℝ≥0) : ℝ) = 1 - (r.A : ℝ) / 2 ^ 30 := by
    rw [rungRadius, NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub hA]
    push_cast; field_simp; norm_num
  apply MCAThresholdLedger.le_mcaDeltaStar_of_good
  · rw [← NNReal.coe_le_coe, hcoe]
    have : (0 : ℝ) ≤ (r.A : ℝ) / 2 ^ 30 := by positivity
    norm_num; linarith
  · rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, ← threshold_eq_prize]
    exact hval.secure hF dom (by rw [hcoe]; norm_num)

/-- **Johnson-range lower bounds at `|F| ≥ 2 ^ 248` (`β = 120`).**
Over *every* finite field `F` with `|F| ≥ 2 ^ 248` (including binary extension fields `GF(2^256)`
and the scalar fields of BLS12-381, BN254, Pasta) and *every* injective `2 ^ 30`-point domain,
`mcaDeltaStar ≥ 314,491,699 / 2 ^ 30` at rate `1/2`, which is the finite-length Johnson floor, and
`mcaDeltaStar ≥ 1 / 2 = 536,870,912 / 2 ^ 30` at rate `1/4`, one error short of the finite-length
Johnson floor `536,870,913`. These are lower bounds only; on the prime fields among these,
`ScaledSquarefreeSafety.uniform_security` gives larger radii. -/
theorem johnson_floor_attained_at_248
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (dom : Fin (2 ^ 30) ↪ F) (hF : 2 ^ 248 ≤ Fintype.card F) (width : ℕ) [NeZero width] :
    ((314491699 : ℕ) : ℝ≥0) / 2 ^ 30 ≤ MCAThresholdLedger.mcaDeltaStar (F := F)
        ((ReedSolomon.code dom 536870912 : Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width))
        ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      (1 / 2 : ℝ≥0) ≤ MCAThresholdLedger.mcaDeltaStar (F := F)
        ((ReedSolomon.code dom 268435456 : Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width))
        ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  have h1 := extendedRung_le_mcaDeltaStar dom
    (r := ⟨536870912, 759250125, 212945207, 301149997, 58455031724584469, 120⟩)
    (by simp [extendedRungs]) hF width
  have h2 := extendedRung_le_mcaDeltaStar dom
    (r := ⟨268435456, 536870912, 147639500, 295278998, 145316183311550258, 120⟩)
    (by simp [extendedRungs]) hF width
  refine ⟨?_, ?_⟩
  · simpa [rungRadius] using h1
  · refine le_trans ?_ h2
    rw [← NNReal.coe_le_coe]
    norm_num [rungRadius]

/-- Tighter smooth power-map failure radii for moderate fields `|F| < 2 ^ 181` (`β ≤ 52`),
strictly improving `FieldUniformMcaCeilings.universalFailureRadius` at all four sponsor rates. -/
noncomputable def moderateFailureRadius : Fin 4 → ℝ≥0 := ![15 / 32, 47 / 64, 55 / 64, 119 / 128]

/-- `moderateFailureRadius` strictly improves `universalFailureRadius` at all four rates. -/
theorem moderateFailureRadius_lt_universal (j : Fin 4) :
    moderateFailureRadius j < FieldUniformMcaCeilings.universalFailureRadius j := by
  rw [← NNReal.coe_lt_coe]
  fin_cases j <;> norm_num [moderateFailureRadius, FieldUniformMcaCeilings.universalFailureRadius]

private theorem power_bad_moderate
    {I F : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field F] [Fintype F] [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] {m h d U : ℕ} (hm : 0 < m)
    (hd : 0 < d) (hd32 : d ≤ 32) (ht : d + 2 ≤ h)
    (hn : Fintype.card I = m * h) (hp : ∃ b : ℕ, h = 2 ^ b)
    (hq : 1024 + 2 * h < Fintype.card F) (hU : Fintype.card F / 2 ^ 128 ≤ U)
    (hnum : h * (2 * U + 1) < h.choose (d + 2))
    {δ : ℝ≥0} (hδ : ((h - (d + 2) : ℕ) : ℝ≥0) / (h : ℝ≥0) ≤ δ) :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := F) (ReedSolomon.code D (d * m) : Set (I → F)) δ := by
  classical
  obtain ⟨V, hV, _, _, ⟨sm⟩, hlift⟩ := SmoothPowerMcaDescent.exists_smooth_base D hm hn hp
  let := sm
  have hpos : 0 < h := by omega
  let : Nonempty V := Fintype.card_pos_iff.mp (by simpa [hV] using hpos)
  let E := Function.Embedding.subtype (· ∈ V)
  let q := Fintype.card F
  let B := q / 2 ^ 128
  have hB : B * 2 ^ 128 ≤ q := Nat.div_mul_le_self q (2 ^ 128)
  have hlin : d * (2 * B + 1) < q - h := by
    have h₁ : d * (2 * B + 1) ≤ 32 * (2 * B + 1) := Nat.mul_le_mul_right _ hd32
    omega
  have hroom : d * (2 * B + 1 + 1).choose 2 < (q - h) * (2 * B + 1 + 1 - B) := by
    have he : (2 * B + 1 + 1).choose 2 = (B + 1) * (2 * B + 1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      apply Nat.div_eq_of_eq_mul_left (by decide)
      ring
    rw [he, show 2 * B + 1 + 1 - B = B + 2 by omega]
    calc d * ((B + 1) * (2 * B + 1)) = d * (2 * B + 1) * (B + 1) := by ring
      _ ≤ (q - h) * (B + 1) := Nat.mul_le_mul_right _ hlin.le
      _ < (q - h) * (B + 2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hr : (1 - δ) * (h : ℝ≥0) ≤ d + 2 := by
    have hn' : (0 : ℝ≥0) < h := by exact_mod_cast hpos
    rw [div_le_iff₀ hn', Nat.cast_tsub, tsub_le_iff_right] at hδ
    rw [tsub_mul, one_mul, tsub_le_iff_right]
    simpa [add_comm] using hδ
  have hc : Fintype.card V = h := by simpa using hV
  have hlower : h * (2 * B + 1) < h.choose (d + 2) :=
    (Nat.mul_le_mul_left h (by omega : 2 * B + 1 ≤ 2 * U + 1)).trans_lt hnum
  apply lt_of_lt_of_le _ (hlift d hd δ)
  apply SmoothDeepMcaThreshold.lt_epsMCA_of_product E (k := d) (a := 0) (t := d + 2)
    (B := B) (L := 2 * B + 1) hd rfl (hc ▸ ht) ?_ (hc ▸ hroom) _
    (prize_band q Fintype.card_pos).2 δ
  · simpa only [hc, Nat.cast_add, Nat.cast_ofNat] using hr
  · simpa [hc] using hlower

/-- **Sharpened moderate-field smooth two-sided intervals (`2 ^ 160 ≤ |F| < 2 ^ 181`).**
Combines `extendedRungs` / `productionRungs` (`β ∈ {32..52}`) with `moderateFailureRadius`,
lowering the smooth failure ceilings at `n = 2 ^ 30` by `4,194,304` to `25,165,824` errors across
all four sponsor rates. -/
theorem moderate_field_smooth_interval
    {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (dom : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth dom] {r : Rung}
    (hr : r ∈ extendedRungs ∨ r ∈ productionRungs)
    (j : Fin 4) (hj : prizeDimension (ι := Fin (2 ^ 30)) j = r.k)
    (hlo : 2 ^ (128 + r.β) ≤ Fintype.card F) (hhi : Fintype.card F < 2 ^ 181)
    (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width)
    rungRadius r ≤ MCAThresholdLedger.mcaDeltaStar (F := F) C ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := F) C ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤
        moderateFailureRadius j := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [hj]
    rcases hr with hext | hprod
    · exact extendedRung_le_mcaDeltaStar dom hext hlo width
    · exact rung_le_mcaDeltaStar dom hprod hlo width
  · apply MCAThresholdLedger.mcaDeltaStar_le_of_bad
    rw [epsMCA_interleaved_eq]
    have hq_gt : 2048 < Fintype.card F :=
      lt_of_lt_of_le (lt_of_lt_of_le (by decide : 2048 < 2 ^ 128)
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 128 r.β))) hlo
    have hU : Fintype.card F / 2 ^ 128 ≤ 2 ^ 53 - 1 := by
      have := Nat.div_lt_of_lt_mul (show Fintype.card F < 2 ^ 128 * 2 ^ 53 by
        rw [← pow_add]; exact hhi)
      omega
    let hVec : Fin 4 → ℕ := ![64, 128, 128, 256]
    let dVec : Fin 4 → ℕ := ![32, 32, 16, 16]
    let sVec : Fin 4 → ℕ := ![16777216, 8388608, 8388608, 4194304]
    have hdim : prizeDimension (ι := Fin (2 ^ 30)) j = dVec j * sVec j := by
      simp only [prizeDimension, prizeDenominator, Fintype.card_fin]
      fin_cases j <;> decide
    rw [hdim]
    apply power_bad_moderate dom (h := hVec j) (U := 2 ^ 53 - 1)
    · fin_cases j <;> decide
    · fin_cases j <;> decide
    · fin_cases j <;> decide
    · fin_cases j <;> decide
    · rw [Fintype.card_fin]; fin_cases j <;> decide
    · fin_cases j
      · exact ⟨6, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨7, rfl⟩
      · exact ⟨8, rfl⟩
    · fin_cases j <;> simp [hVec] <;> omega
    · exact hU
    · fin_cases j <;> simp only [dVec, hVec, Nat.choose_eq_descFactorial_div_factorial] <;> decide
    · fin_cases j <;> norm_num [hVec, dVec, moderateFailureRadius]

/-- Four `N = 8192` first-order slot certificates. The private lemmas `rates_8192_wide` and
`rates_8192_p55` use the first two (`K = 2 ^ 52`, rates `1/4` and `1/16`, primes
`p ≥ 2 ^ 180 · n ^ 2`) and the last two (`K = 2 ^ 55`, rates `1/2` and `1/4`, primes
`p ≥ 2 ^ 183 · n ^ 2`); the exported interval theorems are for primes in `BudgetWindow` and for
`FourRateListPrime246.K`. -/
theorem slot_certificates_8192 :
    rowSlots 8192 780 359 1463 1066918 < columnSlots 2048 3843 780 359 1463 1066918 ∧
    rowSlots 8192 640 416 2235 1755813 < columnSlots 512 1789 640 416 2235 1755813 ∧
    rowSlots 8192 1250 388 1724 3005835 < columnSlots 4096 5653 1250 388 1724 3005835 ∧
    rowSlots 8192 1250 575 2344 2923538 < columnSlots 2048 3842 1250 575 2344 2923538 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Raised `N = 8192` safe radii, used for primes in `BudgetWindow` (private lemma: `2 ^ 240 ≤ p`
at rates `1/4` and `1/16`). -/
noncomputable def safeRadius8192Wide : Fin 4 → ℝ≥0 :=
  ![1269 / 4096, 4349 / 8192, 2788 / 4096, 6403 / 8192]

/-- Raised `N = 8192` safe radii, used for `FourRateListPrime246.K` (private lemma: `2 ^ 243 ≤ p`
at rates `1/2` and `1/4`). No exported `N = 8192` theorem here concerns BLS12-381 or Pasta, whose
scalar fields lie above `BudgetWindow`. -/
noncomputable def safeRadius8192Prime246 : Fin 4 → ℝ≥0 :=
  ![2539 / 8192, 2175 / 4096, 2788 / 4096, 6403 / 8192]

/-- `safeRadius8192Wide` dominates `FineGridProductionMcaIntervals.safeRadius`, with strict
improvement at rates `1/4` and `1/16`; `safeRadius8192Prime246`, which equals `safeRadius8192Wide`
at rates `1/8` and `1/16`, also improves rate `1/2` strictly and exceeds `safeRadius8192Wide` at
rate `1/4`. -/
theorem safeRadius8192_improves :
    (∀ j : Fin 4, FineGridProductionMcaIntervals.safeRadius j ≤ safeRadius8192Wide j) ∧
    FineGridProductionMcaIntervals.safeRadius 1 < safeRadius8192Wide 1 ∧
    FineGridProductionMcaIntervals.safeRadius 3 < safeRadius8192Wide 3 ∧
    FineGridProductionMcaIntervals.safeRadius 0 < safeRadius8192Prime246 0 ∧
    safeRadius8192Wide 1 < safeRadius8192Prime246 1 := by
  refine ⟨fun j => ?_, ?_, ?_, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe]
    fin_cases j <;> norm_num [safeRadius8192Wide, FineGridProductionMcaIntervals.safeRadius]
  all_goals
    rw [← NNReal.coe_lt_coe]
    norm_num [safeRadius8192Wide, safeRadius8192Prime246,
      FineGridProductionMcaIntervals.safeRadius]

private theorem rates_8192_wide {b p : ℕ} [Fact p.Prime] [SampleableType (ZMod p)]
    (hb : 0 < b) (hp : 2 ^ 128 * 2 ^ 52 * (b * 8192) ^ 2 ≤ p)
    (dom : Fin (b * 8192) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code dom (b * 2048)) (4349 / 8192) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 128) ∧
    mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code dom (b * 512)) (6403 / 8192) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 128) := by
  obtain ⟨h₁, h₂, -, -⟩ := slot_certificates_8192
  refine ⟨?_, ?_⟩
  · exact security_of_slots (K := 2 ^ 52) (Θ := 6144 / 1795) (ρ := 1 / 4) (T := 158168220) hb
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [stageStaircase]) (by decide) (by norm_num)
      h₁ hp dom (by norm_num)
  · exact security_of_slots (K := 2 ^ 52) (Θ := 7680 / 1277) (ρ := 1 / 16) (T := 339629264) hb
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [stageStaircase]) (by decide) (by norm_num)
      h₂ hp dom (by norm_num)

private theorem rates_8192_p55 {b p : ℕ} [Fact p.Prime] [SampleableType (ZMod p)]
    (hb : 0 < b) (hp : 2 ^ 128 * 2 ^ 55 * (b * 8192) ^ 2 ≤ p)
    (dom : Fin (b * 8192) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code dom (b * 4096)) (2539 / 8192) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 128) ∧
    mcaError (AffineLineGenerator (ZMod p)) (ReedSolomon.code dom (b * 2048)) (2175 / 4096) ≤
      ENNReal.ofReal (1 / (2 : ℝ) ^ 128) := by
  obtain ⟨-, -, h₃, h₄⟩ := slot_certificates_8192
  refine ⟨?_, ?_⟩
  · exact security_of_slots (K := 2 ^ 55) (Θ := 4096 / 1557) (ρ := 1 / 2) (T := 221190846) hb
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [stageStaircase]) (by decide) (by norm_num)
      h₃ hp dom (by norm_num)
  · exact security_of_slots (K := 2 ^ 55) (Θ := 1024 / 299) (ρ := 1 / 4) (T := 649428000) hb
      (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [stageStaircase]) (by decide) (by norm_num)
      h₄ hp dom (by norm_num)

/-- The three message lengths at `n = 2 ^ 30` that the `N = 8192` certificates use, written as
the products `b * k` of `rates_8192_wide` and `rates_8192_p55` at `b = 2 ^ 17`.

The proof rewrites with the equation lemma of `prizeDimension` and with `Fintype.card_fin`, so
the kernel only evaluates `2 ^ 30 / 2 ^ (j + 1)`. Do not unfold `prizeDimension` definitionally
at a numeral index instead (for instance `simp only [prizeDimension]` after the index is fixed):
the kernel then has to check `prizeDimension 1 ≡ Fintype.card (Fin (2 ^ 30)) / prizeDenominator 1`,
and its `Nat.div` literal extension evaluates `Fintype.card (Fin (2 ^ 30))` by enumerating
`List.finRange (2 ^ 30)`. That is what ran the first version of this module out of memory. -/
private theorem prizeDimension_8192 :
    prizeDimension (ι := Fin (2 ^ 30)) 0 = 2 ^ 17 * 4096 ∧
      prizeDimension (ι := Fin (2 ^ 30)) 1 = 2 ^ 17 * 2048 ∧
      prizeDimension (ι := Fin (2 ^ 30)) 3 = 2 ^ 17 * 512 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [prizeDimension, Fintype.card_fin] <;> rfl

-- Eliminate the four indices before specializing to a code of length 2^30.
-- In particular the kernel need never compare two presentations of the
-- dimension by unfolding the cardinality of the whole domain.
private theorem four_rates (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : P 3) (j : Fin 4) : P j := by
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
/-- **Sharper `BudgetWindow` two-sided intervals at `n = 2 ^ 30` (`N = 8192` lower endpoints).**
Sharper than `FineGridProductionMcaIntervals.endpoints` at rates `1/4` and `1/16`.
`ScaledSquarefreeSafety.uniform_security` already gives larger safe radii at those two rates on
every `BudgetWindow` prime. -/
theorem budgetWindow_8192_endpoints
    {p : ℕ} [Fact p.Prime] (dom : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth dom]
    (hw : BudgetWindow (Fintype.card (ZMod p))) (j : Fin 4) (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)
    epsMCA (F := ZMod p) C (safeRadius8192Wide j) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := ZMod p) C (failureRadius j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  dsimp only
  refine ⟨?_, (FineGridProductionMcaIntervals.endpoints dom hw j width).2⟩
  have hlo := hw.1
  rw [ZMod.card] at hlo
  have hp52 : 2 ^ 128 * 2 ^ 52 * ((2 ^ 17) * 8192) ^ 2 ≤ p := calc
    _ ≤ lowerBudget * 2 ^ 128 := by decide
    _ ≤ p := (Nat.le_div_iff_mul_le (by decide)).mp hlo
  have h := rates_8192_wide (b := 2 ^ 17) (by decide) hp52 dom
  refine four_rates (fun r => epsMCA (F := ZMod p)
    ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) r) :
      Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
    (safeRadius8192Wide r) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞)) ?_ ?_ ?_ ?_ j
  · rw [show safeRadius8192Wide 0 = FineGridProductionMcaIntervals.safeRadius 0 by
      norm_num [safeRadius8192Wide, FineGridProductionMcaIntervals.safeRadius]]
    exact (FineGridProductionMcaIntervals.endpoints dom hw 0 width).1
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 1) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Wide 1) ≤ _
    rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, ← threshold_eq_prize]
    have hrad : ((safeRadius8192Wide 1 : ℝ≥0) : ℝ) = 4349 / 8192 := by
      norm_num [safeRadius8192Wide]
    rw [hrad, prizeDimension_8192.2.1]
    exact h.1
  · rw [show safeRadius8192Wide 2 = FineGridProductionMcaIntervals.safeRadius 2 by
      norm_num [safeRadius8192Wide, FineGridProductionMcaIntervals.safeRadius]]
    exact (FineGridProductionMcaIntervals.endpoints dom hw 2 width).1
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 3) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Wide 3) ≤ _
    rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, ← threshold_eq_prize]
    have hrad : ((safeRadius8192Wide 3 : ℝ≥0) : ℝ) = 6403 / 8192 := by
      norm_num [safeRadius8192Wide]
    rw [hrad, prizeDimension_8192.2.2]
    exact h.2

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem endpoints_8192_p55
    {p : ℕ} [Fact p.Prime] (dom : Fin (2 ^ 30) ↪ ZMod p) [ReedSolomon.Smooth dom]
    (hw : BudgetWindow (Fintype.card (ZMod p)))
    (hp55 : 2 ^ 128 * 2 ^ 55 * ((2 ^ 17) * 8192) ^ 2 ≤ p)
    (j : Fin 4) (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width)
    epsMCA (F := ZMod p) C (safeRadius8192Prime246 j) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := ZMod p) C (failureRadius j) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  dsimp only
  refine ⟨?_, (FineGridProductionMcaIntervals.endpoints dom hw j width).2⟩
  have h := rates_8192_p55 (b := 2 ^ 17) (by decide) hp55 dom
  refine four_rates (fun r => epsMCA (F := ZMod p)
    ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) r) :
      Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
    (safeRadius8192Prime246 r) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞)) ?_ ?_ ?_ ?_ j
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 0) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Prime246 0) ≤ _
    rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, ← threshold_eq_prize]
    have hrad : ((safeRadius8192Prime246 0 : ℝ≥0) : ℝ) = 2539 / 8192 := by
      norm_num [safeRadius8192Prime246]
    rw [hrad, prizeDimension_8192.1]
    exact h.1
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 1) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Prime246 1) ≤ _
    rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError, ← threshold_eq_prize]
    have hrad : ((safeRadius8192Prime246 1 : ℝ≥0) : ℝ) = 2175 / 4096 := by
      norm_num [safeRadius8192Prime246]
    rw [hrad, prizeDimension_8192.2.1]
    exact h.2
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 2) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Prime246 2) ≤ _
    rw [show safeRadius8192Prime246 2 = safeRadius8192Wide 2 by
      norm_num [safeRadius8192Prime246, safeRadius8192Wide]]
    exact (budgetWindow_8192_endpoints dom hw 2 width).1
  · change epsMCA (F := ZMod p)
        ((ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) 3) :
          Set (Fin (2 ^ 30) → ZMod p)) ^⋈ (Fin width))
        (safeRadius8192Prime246 3) ≤ _
    rw [show safeRadius8192Prime246 3 = safeRadius8192Wide 3 by
      norm_num [safeRadius8192Prime246, safeRadius8192Wide]]
    exact (budgetWindow_8192_endpoints dom hw 3 width).1

/-- **Sharper `FourRateListPrime246.K` two-sided operational intervals at `n = 2 ^ 30`.**
Sharper than `FineGridProductionMcaIntervals.prime246_intervals` at rates `1/2`, `1/4` and `1/16`.
`ScaledSquarefreeSafety.prime246_production` already gives equal or larger safe radii at every
rate. -/
theorem prime246_8192_intervals
    (dom : Fin (2 ^ 30) ↪ FourRateListPrime246.K) [ReedSolomon.Smooth dom]
    (j : Fin 4) (width : ℕ) [NeZero width] :
    let C := (ReedSolomon.code dom (prizeDimension (ι := Fin (2 ^ 30)) j) :
      Set (Fin (2 ^ 30) → FourRateListPrime246.K)) ^⋈ (Fin width)
    safeRadius8192Prime246 j ≤ MCAThresholdLedger.mcaDeltaStar (F := FourRateListPrime246.K)
        C ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ∧
      MCAThresholdLedger.mcaDeltaStar (F := FourRateListPrime246.K)
        C ((prizeThreshold : ℝ≥0) : ℝ≥0∞) ≤ failureRadius j := by
  have hp55 : 2 ^ 128 * 2 ^ 55 * ((2 ^ 17) * 8192) ^ 2 ≤ FourRateListPrime246.P := by
    dsimp [FourRateListPrime246.P]; decide
  have hp := endpoints_8192_p55 (p := FourRateListPrime246.P) dom prime246_window hp55 j width
  exact ⟨MCAThresholdLedger.le_mcaDeltaStar_of_good _ _ (by
    rw [← NNReal.coe_le_coe]
    fin_cases j <;> norm_num [safeRadius8192Prime246]) hp.1,
    MCAThresholdLedger.mcaDeltaStar_le_of_bad _ _ hp.2⟩

#print axioms rs_epsCA_curves_udr
#print axioms rs_epsCA_udr_unconditional
#print axioms bchks25_rs_epsCA_item2_holds
#print axioms rs_epsCA_small_loss_r4_10_unconditional
#print axioms isLossyMCA_iff_isMCA_of_mul_card_lt_one
#print axioms lossyMcaError_eq_mcaError_of_mul_card_lt_one
#print axioms rs_mcaError_powers_udr_unconditional
#print axioms rs_epsMCA_udr_unconditional
#print axioms interleaved_powers_johnson_poly_bound
#print axioms extendedRungs_valid
#print axioms extendedRung_le_mcaDeltaStar
#print axioms johnson_floor_attained_at_248
#print axioms moderateFailureRadius_lt_universal
#print axioms moderate_field_smooth_interval
#print axioms slot_certificates_8192
#print axioms safeRadius8192_improves
#print axioms budgetWindow_8192_endpoints
#print axioms prime246_8192_intervals

end ArkLib.ProximityGap.Frontier.CarbonMCAGenCurveIntervals
