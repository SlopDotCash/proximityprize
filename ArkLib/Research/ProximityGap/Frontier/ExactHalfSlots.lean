/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SponsorTieredMca

/-! # Half-rate line MCA with the full BLS scalar budget

At length `2^30` the profile uses multiplicity 51400, derivative cap 15938,
jet degree 70922 and height 1421351904. We sum the 70923 terms on each side
by verifying polynomial differences, pairing adjacent terms where the tent
contains a floor. The exception count is charged against `⌊P / 2^128⌋`.
-/
set_option autoImplicit false
namespace ProximityGap.ExactHalfSlots
open FineGridFirstOrderSecurity
open private step pair cumulative even_div odd_div
  from ArkLib.Research.ProximityGap.Frontier.HalfMcaSlots

private def rows (i : ℕ) : ℕ :=
  1073741824 * cappedTent (51400-(i-15938)) (min i 15938+1) * (1421351905-i)

private def cols (i : ℕ) : ℕ :=
  (min i 15938+1) * ((51400*740777515-536870912*i) * (1421351905-i))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- Normalizing the five polynomial differences includes fourth powers of large integers.
/-- The exact half-rate interpolation surplus is positive. -/
private theorem slots :
    rowSlots (2^30) 51400 15938 70922 1421351904 <
    columnSlots 536870912 740777515 51400 15938 70922 1421351904 := by
  have r := step rows (fun i => 3221225472*i^4 - 6104880711548796928*i^3 +
      470669281997142022422528*i^2 + 470675386877856792444928*i) 0 15939 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (show i ≤ 15938 by omega),
      Nat.sub_zero, ite_eq_left (by omega)]
    push_cast [Nat.cast_sub (show i ≤ 51400 by omega),
      Nat.cast_sub (show i ≤ 1421351905 by omega)]
    ring)
  have s := step rows (fun i => 68457483730944*i^3 - 145958540543407524151296*i^2 +
      15004141330045471027051364352*i) 15939 19524 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_right (by omega)]
    have he : cappedTent (51400-(i-15938)) (15938+1) = 15939*(51400-i) := by
      unfold cappedTent
      split
      · rw [show 51400-(i-15938)+1-(15938+1) = 51400-i by omega]
      · have hi' : i = 35462 := by omega
        subst i
        decide
    unfold cappedTent at he
    rw [he]
    push_cast [Nat.cast_sub (show i ≤ 51400 by omega), Nat.cast_sub (show i ≤ 1421351905 by omega)]
    ring)
  have t := pair rows (fun i => -12884901888*i^4 + 12209562909709172736*i^3 -
      583777559396323034136576*i^2 + 9304288344987449773208371200*i) 35463 15938 (by
    intro i h
    have he : cappedTent (51400-(35463+2*i-15938)) (min (35463+2*i) 15938+1) =
        (15938-i)^2 := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 51400-(35463+2*i-15938)+1 = 2*(15938-i) by omega, even_div]
    have ho : cappedTent (51400-(35463+2*i+1-15938)) (min (35463+2*i+1) 15938+1) =
        (15937-i)*(15938-i) := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 51400-(35463+2*i+1-15938)+1 = 2*(15937-i)+1 by omega, odd_div,
        show 15937-i+1 = 15938-i by omega]
    unfold rows
    rw [he, ho]
    push_cast [Nat.cast_sub (show i ≤ 15938 by omega), Nat.cast_sub (show i ≤ 15937 by omega),
      Nat.cast_sub (show 35463+2*i ≤ 1421351905 by omega),
      Nat.cast_sub (show 35463+2*i ≤ 1421351904 by omega)]
    ring)
  have z := step rows (fun _ => 0) 67339 3584 (by
    intro i hi h
    unfold rows cappedTent
    rw [show 51400-(i-15938) = 0 by omega, min_eq_right (by omega), ite_eq_right (by omega)]
    norm_num)
  have u := step cols (fun i => 1610612736*i^4 - 3052482278971975264*i^3 +
      324716066107785106917264*i^2 + 324719118590065689505264*i) 0 15939 (by
    intro i hi h
    unfold cols
    rw [min_eq_left (by omega)]
    push_cast [Nat.cast_sub (show 536870912*i ≤ 51400*740777515 by omega),
      Nat.cast_sub (show i ≤ 1421351905 by omega)]
    ring)
  have v := step cols (fun i => 34228741865472*i^3 - 72980272592473026998448*i^2 +
      10351371735656583225706472976*i) 15939 54984 (by
    intro i hi h
    unfold cols
    rw [min_eq_right (by omega)]
    push_cast [Nat.cast_sub (show 536870912*i ≤ 51400*740777515 by omega),
      Nat.cast_sub (show i ≤ 1421351905 by omega)]
    ring)
  change cumulative rows 70923 < cumulative cols 70923
  have zero (f : ℕ → ℕ) : cumulative f 0 = 0 := by simp [cumulative]
  norm_num only [zero] at r s t z u v
  -- The columns exceed the rows by 63202016346183792.
  omega

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open ReedSolomon ReedSolomon.HiddenDerivative ReedSolomon.FirstOrder
open ScaledSquarefreeSafety
open private envelope_scaled from ArkLib.Research.ProximityGap.Frontier.ScaledSquarefreeSafety
open scoped NNReal ENNReal

private abbrev budget : ℕ := BlsScalarSubgroup.P / 2^128

/-- At scale one the squarefree envelope fits the exact integer budget. -/
private theorem envelope :
    finiteLengthMcaEnvelope (agreementIncidenceRatio (2^30) (536870912-1) 740777515)
      (2^30) (536870912-1) 70922 15938 1421351904 ≤ (budget : ℝ) := by
  have h := envelope_scaled (b := 1) (N := 1073741824) (k := 536870912) (A := 740777515)
    (v := 70922) (M := 15938) (h := 1421351904) (θ := 536870912 / 203906603)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  simp only [one_mul, Nat.cast_one, one_pow] at h
  refine h.trans ?_
  rw [show budget = 154095187621958656428822154526901524485 by decide]
  norm_num [charge]

/-- Half-rate affine-line MCA is safe at 332964309 errors on every injective grid
of length `2^30` over a prime field of size at least the BLS scalar modulus. -/
theorem safety {p : ℕ} [Fact p.Prime] [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2^30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2^30)) 0))
      ((gridPt (ι := Fin (2^30)) 332964309 : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hk : prizeDimension (ι := Fin (2^30)) 0 = 536870912 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (536870912-1) 15938 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have hline : LineExactAgreementBound D 536870912 740777515 (budget : ℝ) := by
    apply lineExactAgreementBound_of_exactCorrelatedPair
    intro f g
    obtain ⟨cert⟩ := exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount
      (k := 536870912) (D := 536870912-1) (by decide) (by decide) D f g
      (scaled_slots (b := 1) (by decide) slots)
    obtain ⟨E, he, hg⟩ :=
      Squarefree.exists_baseExceptional_retainedSquarefreeLineAgreement_of_certificate
        D f g _ cert (by decide) (by decide) (by decide) (by decide) (by decide) hchar
    rw [Squarefree.retainedSquarefreeLineAgreementEnvelope_eq_finiteLengthMcaEnvelope] at he
    exact ⟨E, he.trans envelope, hg⟩
  have threshold : 740777515 ≤ ⌈(Fintype.card (Fin (2^30)) : ℝ) *
      (1 - ((gridPt (ι := Fin (2^30)) 332964309 : ℝ≥0) : ℝ))⌉₊ := by
    rw [← Nat.ceil_natCast (R := ℝ) 740777515]
    apply Nat.ceil_mono
    norm_num [gridPt]
  rw [hk, ← ofReal_threshold]
  refine (mcaError_affineLine_le_of_exactAgreement D _ hline _ threshold).trans ?_
  rw [ZMod.card]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_div_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos)
    (by norm_num : (0 : ℝ) < 2^128)).mpr
  rw [one_mul]
  exact_mod_cast (Nat.div_mul_le_self BlsScalarSubgroup.P (2^128)).trans hlo

#print axioms slots
#print axioms envelope
#print axioms safety

end ProximityGap.ExactHalfSlots
