/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.HalfMcaSlots
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracket
import ArkLib.Research.ProximityGap.Frontier.McaPoleProduction

/-! # Retaining the location-degree slots in half-rate MCA

The previous `ExactHalfSlots` proof used `m*A-k*t` location coefficients
for each derivative exponent. The canonical support actually has
`m*A-(k-1)*t+b`. Its extra `t+b` coefficients yield one more safe error.
All numerical sums are proved by polynomial telescoping, following
`HalfMcaSlots`, and the conclusion reaches `RankReview.mcaAnswer`.
-/
set_option autoImplicit false
namespace ProximityGap.HalfMcaDegreeSlots
open FineGridFirstOrderSecurity
open private cumulative even_div odd_div
  from ArkLib.Research.ProximityGap.Frontier.HalfMcaSlots

open ReedSolomon.HiddenDerivative Finset
open private row_le from ArkLib.Research.ProximityGap.Frontier.FineGridFirstOrderSecurity

/-- Exact scalar slots when all the location-degree ranges are nonnegative. -/
def exactColumns (D A m M v H : ℕ) : ℕ :=
  ∑ t ∈ range (v+1), ((min t M+1)*(m*A-D*t) +
    min t M*(min t M+1)/2)*(H+1-t)

/-- Collapse the derivative-exponent sum, retaining its triangular contribution. -/
theorem exactColumns_eq {D A m M v H : ℕ} (hv : D*v ≤ m*A) :
    exactColumns D A m M v H =
      firstOrderCurveShiftedHeightSlotCount D A m M v 1 H := by
  unfold exactColumns firstOrderCurveShiftedHeightSlotCount
  apply sum_congr rfl
  intro t ht
  have hdt : D*t ≤ m*A := (Nat.mul_le_mul_left D (by simpa using (mem_range.mp ht))).trans hv
  simp only [one_mul]
  rw [← sum_mul]
  congr 1
  have he (j : ℕ) : m*A+j-D*t = (m*A-D*t)+j := by omega
  simp_rw [he]
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_comm (min t M+1) (min t M)]

/-- Transfer the explicit tent bound and exact column count to the primitive constructor. -/
theorem exact_slots {n k A m M v H : ℕ}
    (hs : rowSlots n m M v H < exactColumns (k-1) A m M v H)
    (hv : (k-1)*v ≤ m*A) :
    firstOrderCurveShiftedRowSlotBound (k-1) A m M v n 1 H <
      firstOrderCurveShiftedHeightSlotCount (k-1) A m M v 1 H := by
  have hr := row_le 1 n (k-1) A m M v H
  simp only [one_mul] at hr
  exact hr.trans_lt (hs.trans_eq (exactColumns_eq hv))

private theorem triangular (w : ℕ) :
    2 * ((w*(w+1)/2 : ℕ) : ℤ) = (w:ℤ)*(w+1) := by
  have hh := sum_range_id_mul_two (w+1)
  rw [sum_range_id] at hh
  simp only [Nat.add_sub_cancel] at hh
  rw [Nat.mul_comm (w+1) w] at hh
  exact_mod_cast (by omega : 2*(w*(w+1)/2) = w*(w+1))

private theorem step (f : ℕ → ℕ) (P : ℤ → ℤ) (a n : ℕ)
    (h : ∀ i : ℕ, a ≤ i → i < a+n → 24 * (f i : ℤ) = P (i+1) - P i) :
    24 * (cumulative f (a+n) : ℤ) =
    24 * (cumulative f a : ℤ) + P (↑(a+n)) - P a := by
  unfold cumulative
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, sum_range_succ, Nat.cast_add, mul_add,
      ih (fun i hi hi' => h i hi (by omega)), h (a+n) (by omega) (by omega),
      Nat.cast_succ]
    ring

private theorem pair (f : ℕ → ℕ) (P : ℤ → ℤ) (a n : ℕ)
    (h : ∀ i : ℕ, i < n →
      24 * ((f (a+2*i) : ℤ) + f (a+2*i+1)) = P (i+1) - P i) :
    24 * (cumulative f (a+2*n) : ℤ) =
    24 * (cumulative f a : ℤ) + P n - P 0 := by
  unfold cumulative
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a+2*(n+1) = a+2*n+1+1 by omega, sum_range_succ, sum_range_succ,
      Nat.cast_add, Nat.cast_add]
    have hh := ih (fun i hi => h i (by omega))
    have hh' := h n (by omega)
    rw [Nat.cast_succ]
    linarith

private def rows (i : ℕ) : ℕ :=
  1073741824 * cappedTent (51944-(i-16107)) (min i 16107+1) * (1390811769-i)

private def cols (i : ℕ) : ℕ :=
  ((min i 16107+1) * (51944*740777514-536870911*i) +
    min i 16107 * (min i 16107+1) / 2) * (1390811769-i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
-- Normalizing the five polynomial differences includes fourth powers of large integers.
/-- The exact half-rate interpolation surplus is positive. -/
private theorem slots :
    rowSlots (2^30) 51944 16107 71672 1390811768 <
    exactColumns 536870911 740777514 51944 16107 71672 1390811768 := by
  have r := step rows (fun i => 6442450944*i^4 - 11947428325351227392*i^3 + 930861059289969510580224*i^2 + 930873006718301304258560*i) 0 16108 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_left (by omega), Nat.sub_eq_zero_of_le (show i ≤ 16107 by omega),
      Nat.sub_zero, ite_eq_left (by omega)]
    push_cast [Nat.cast_sub (show i ≤ 51944 by omega),
      Nat.cast_sub (show i ≤ 1390811769 by omega)]
    ring)
  have s := step rows (fun i => 138366666407936*i^3 - 288673763300911356051456*i^2 + 29988908559849027847541751808*i) 16108 19730 (by
    intro i hi h
    unfold rows cappedTent
    rw [min_eq_right (by omega)]
    have he : cappedTent (51944-(i-16107)) (16107+1) = 16108*(51944-i) := by
      unfold cappedTent
      split
      · rw [show 51944-(i-16107)+1-(16107+1) = 51944-i by omega]
      · have hi' : i = 35837 := by omega
        subst i
        decide
    unfold cappedTent at he
    rw [he]
    push_cast [Nat.cast_sub (show i ≤ 51944 by omega), Nat.cast_sub (show i ≤ 1390811769 by omega)]
    ring)
  have t := pair rows (fun i => -25769803776*i^4 + 23894455449217400832*i^3 - 1154581787754299312308224*i^2 + 18596922110385471674722025472*i) 35838 16107 (by
    intro i h
    have he : cappedTent (51944-(35838+2*i-16107)) (min (35838+2*i) 16107+1) =
        (16107-i)^2 := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 51944-(35838+2*i-16107)+1 = 2*(16107-i) by omega, even_div]
    have ho : cappedTent (51944-(35838+2*i+1-16107)) (min (35838+2*i+1) 16107+1) =
        (16106-i)*(16107-i) := by
      unfold cappedTent
      rw [min_eq_right (by omega), ite_eq_right (by omega),
        show 51944-(35838+2*i+1-16107)+1 = 2*(16106-i)+1 by omega, odd_div,
        show 16106-i+1 = 16107-i by omega]
    unfold rows
    rw [he, ho]
    push_cast [Nat.cast_sub (show i ≤ 16107 by omega), Nat.cast_sub (show i ≤ 16106 by omega),
      Nat.cast_sub (show 35838+2*i ≤ 1390811769 by omega),
      Nat.cast_sub (show 35838+2*i ≤ 1390811768 by omega)]
    ring)
  have z := step rows (fun _ => 0) 68052 3621 (by
    intro i hi h
    unfold rows cappedTent
    rw [show 51944-(i-16107) = 0 by omega, min_eq_right (by omega), ite_eq_right (by omega)]
    norm_num)
  have u := step cols (fun i => 3221225463*i^4 - 5973798879782146766*i^3 + 642203671280510288515785*i^2 + 642209645079393291888014*i) 0 16108 (by
    intro i hi h
    have ht := triangular i
    push_cast at ht
    unfold cols
    rw [min_eq_left (by omega)]
    push_cast [Nat.cast_sub (show 536870911*i ≤ 51944*740777514 by omega),
      Nat.cast_sub (show i ≤ 1390811769 by omega)]
    linear_combination 12 * (1390811769 - (i : ℤ)) * ht)
  have v := step cols (fun i => 69183333075104*i^3 - 144338928719604462574392*i^2 + 20689377817231852981795495624*i) 16108 55565 (by
    intro i hi h
    unfold cols
    rw [min_eq_right (by omega)]
    push_cast [Nat.cast_sub (show 536870911*i ≤ 51944*740777514 by omega),
      Nat.cast_sub (show i ≤ 1390811769 by omega)]
    ring)
  change cumulative rows 71673 < cumulative cols 71673
  have zero (f : ℕ → ℕ) : cumulative f 0 = 0 := by simp [cumulative]
  norm_num only [zero] at r s t z u v
  -- Exact surplus: 61775447661395851 scalar coefficient slots.
  omega

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket
open ReedSolomon ReedSolomon.HiddenDerivative ReedSolomon.FirstOrder
open ScaledSquarefreeSafety
open private envelope_scaled from ArkLib.Research.ProximityGap.Frontier.ScaledSquarefreeSafety
open scoped NNReal ENNReal

private abbrev budget : ℕ := BlsScalarSubgroup.P / 2^128

/-- At scale one the squarefree envelope fits the exact integer budget. -/
private theorem envelope :
    finiteLengthMcaEnvelope (agreementIncidenceRatio (2^30) (536870912-1) 740777514)
      (2^30) (536870912-1) 71672 16107 1390811768 ≤ (budget : ℝ) := by
  have h := envelope_scaled (b := 1) (N := 1073741824) (k := 536870912) (A := 740777514)
    (v := 71672) (M := 16107) (h := 1390811768) (θ := 536870912 / 203906602)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
  simp only [one_mul, Nat.cast_one, one_pow] at h
  refine h.trans ?_
  rw [show budget = 154095187621958656428822154526901524485 by decide]
  norm_num [charge]

/-- Half-rate affine-line MCA is safe at 332964310 errors on every injective grid
of length `2^30` over a prime field of size at least the BLS scalar modulus. -/
theorem safety {p : ℕ} [Fact p.Prime] [SampleableType (ZMod p)] (hlo : BlsScalarSubgroup.P ≤ p)
    (D : Fin (2^30) ↪ ZMod p) :
    mcaError (AffineLineGenerator (ZMod p))
      (ReedSolomon.code D (prizeDimension (ι := Fin (2^30)) 0))
      ((gridPt (ι := Fin (2^30)) 332964310 : ℝ≥0) : ℝ) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hk : prizeDimension (ι := Fin (2^30)) 0 = 536870912 := by
    rw [prizeDimension, Fintype.card_fin]
    decide
  have hchar : ringChar (ZMod p) = 0 ∨ max (536870912-1) 16107 < ringChar (ZMod p) := by
    right
    rw [ZMod.ringChar_zmod_n]
    exact lt_of_lt_of_le (by decide) hlo
  have hline : LineExactAgreementBound D 536870912 740777514 (budget : ℝ) := by
    apply lineExactAgreementBound_of_exactCorrelatedPair
    intro f g
    obtain ⟨cert⟩ := exists_finite_firstOrder_symbolic_certificate_of_heightSlotCount
      (k := 536870912) (D := 536870912-1) (by decide) (by decide) D f g
      (exact_slots (k := 536870912) slots (by decide))
    obtain ⟨E, he, hg⟩ :=
      Squarefree.exists_baseExceptional_retainedSquarefreeLineAgreement_of_certificate
        D f g _ cert (by decide) (by decide) (by decide) (by decide) (by decide) hchar
    rw [Squarefree.retainedSquarefreeLineAgreementEnvelope_eq_finiteLengthMcaEnvelope] at he
    exact ⟨E, he.trans envelope, hg⟩
  have threshold : 740777514 ≤ ⌈(Fintype.card (Fin (2^30)) : ℝ) *
      (1 - ((gridPt (ι := Fin (2^30)) 332964310 : ℝ≥0) : ℝ))⌉₊ := by
    rw [← Nat.ceil_natCast (R := ℝ) 740777514]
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

/-- The safe count persists at every positive interleaving width. -/
theorem interleaved_safety {p : ℕ} [Fact p.Prime]
    (hlo : BlsScalarSubgroup.P ≤ p) (D : Fin (2^30) ↪ ZMod p)
    (width : ℕ) [NeZero width] :
    epsMCA (F := ZMod p)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2^30)) 0) :
        Set (Fin (2^30) → ZMod p)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2^30)) 332964310) ≤
      ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError]
  exact safety hlo D

/-- The first failing MCA count on each sponsor-regime smooth domain is at least
332964311. The upper endpoint comes from the existing weighted-mask construction. -/
theorem production {p : ℕ} [Fact p.Prime]
    (hlo : BlsScalarSubgroup.P ≤ p) (hhi : p < 2^256)
    (D : Fin (2^30) ↪ ZMod p) [ReedSolomon.Smooth D] :
    ∃ e : Fin (Fintype.card (Fin (2^30)) + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := Fin (2^30)) 0) = some e ∧
      332964311 ≤ e.val ∧ e.val ≤ 520093680 := by
  let : SampleableType (ZMod p) := SampleableType.ofFintype _
  have fail := McaPoleFailure.production_all D (by simp) (by rwa [ZMod.card]) 1
  rw [epsMCA_interleaved_eq, epsMCA_eq_mcaError] at fail
  obtain ⟨e, he, hle⟩ := mca_le_of_fail D (by rw [Fintype.card_fin]; decide) fail
  exact ⟨e, he, mca_floor_of_safe D (by rw [Fintype.card_fin]; decide)
    (safety hlo D) he, hle⟩

#print axioms exactColumns_eq
#print axioms exact_slots
#print axioms interleaved_safety
#print axioms production
#print axioms slots
#print axioms envelope
#print axioms safety

end ProximityGap.HalfMcaDegreeSlots
