/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import ArkLib.Research.ProximityGap.Frontier.SponsorRegimeBracket
import ArkLib.Research.ProximityGap.Frontier.McaListProjection
import ArkLib.Research.ProximityGap.Frontier.QuadraticHasseQuarterSafety
import ArkLib.Research.ProximityGap.Frontier.SecondPrimePlanarQuartet

/-!
# Operational quarter-rate bounds at the second named prime

The smooth-domain upper bound transports the explicit four-cubic line.
The lower bound uses the Hasse population certificate on an arbitrary grid.
-/

noncomputable section
namespace ProximityGap.SecondPrimeQuarterAnswer

open Code CoreDefinitions ProximityPrize SponsorRegimeBracket Finset
open scoped NNReal ENNReal

/-- An injective enumeration of the roots of unity is a smooth domain
whenever its length is a power of two. -/
@[instance_reducible] def smooth_roots {F I : Type} [Field F] [DecidableEq F] [Fintype I]
    (D : I ↪ F) {e : ℕ} (hn : Fintype.card I = 2 ^ e)
    (h : ∀ i, D i ^ (2 ^ e) = 1) : ReedSolomon.Smooth D := by
  classical
  let n := 2 ^ e
  have hn0 : 0 < n := by unfold n; positivity
  let _ : NeZero n := ⟨hn0.ne'⟩
  have hne (i : I) : D i ≠ 0 := by
    intro h0
    have he : D i ^ n = 1 := h i
    rw [h0, zero_pow hn0.ne'] at he
    exact zero_ne_one he
  let H := rootsOfUnity n F
  let f (i : I) : H := ⟨Units.mk0 (D i) (hne i), (mem_rootsOfUnity _ _).mpr (by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact h i)⟩
  have hi : Function.Injective f := fun i j hij =>
    D.injective (congrArg (fun x : H => ((x : Fˣ) : F)) hij)
  let _ := Fintype.ofFinite H
  have he : Fintype.card I = Fintype.card H := by
    refine le_antisymm (Fintype.card_le_of_injective f hi) ?_
    rw [hn, ← Nat.card_eq_fintype_card]
    exact card_rootsOfUnity F n
  have hs := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, he⟩).2
  refine ⟨H, 1, ?_, e, hn⟩
  ext x
  simp only [coe_image, coe_univ, Set.image_univ, Units.val_one, one_mul, Set.mem_range,
    Set.mem_image]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨f i, (f i).property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := hs ⟨u, hu⟩
    exact ⟨i, congrArg (fun y : H => ((y : Fˣ) : F)) hi⟩

/-- Transport a line failure to a new smooth coset and use a grid-specific
safety estimate to bracket the exact operational answer. -/
theorem bracket_of_smooth_witness {I J : Type} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] {p : ℕ} [Fact p.Prime] [SampleableType (ZMod p)]
    (D : I ↪ ZMod p) (E : J ↪ ZMod p)
    [ReedSolomon.Smooth D] [ReedSolomon.Smooth E]
    (hn : Fintype.card I = Fintype.card J) {k lo hi : ℕ}
    (hl : lo ≤ Fintype.card I) (hh : hi ≤ Fintype.card I)
    (hs : epsMCA (F := ZMod p) (ReedSolomon.code D k : Set (I → ZMod p))
      (gridPt (ι := I) lo) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞))
    (hf : ((prizeThreshold : ℝ≥0) : ℝ≥0∞) <
      epsMCA (F := ZMod p) (ReedSolomon.code E k : Set (J → ZMod p)) (gridPt (ι := J) hi)) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) k = some e ∧ lo + 1 ≤ e.val ∧
        e.val ≤ hi := by
  classical
  rw [epsMCA_eq_mcaError] at hs hf
  have he : gridPt (ι := I) hi = gridPt (ι := J) hi := by simp only [gridPt, hn]
  obtain ⟨e, h, hup⟩ := mca_le_of_fail D (k := k) hh (by
    rw [SmoothDomainMcaEquivalence.mcaError_eq _ D E hn, he]
    exact hf)
  exact ⟨e, h, mca_floor_of_safe D hl hs h, hup⟩

open ArkLib.ProximityGap.PrizeShapePrimeP30Second (prime_P orderOf_g)
open ArkLib.ProximityGap.Frontier
open SecondPrimeSmoothSeed (dom N)

abbrev p₂ := ArkLib.ProximityGap.PrizeShapePrimeP30Second.P

local instance : Fact p₂.Prime := ⟨prime_P⟩

/-- Safety through 530,085,876 errors on every grid over P2. -/
theorem quarter_safe {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ ZMod p₂) (hn : Fintype.card I = N) :
    epsMCA (F := ZMod p₂) (ReedSolomon.code D 268435456 : Set (I → ZMod p₂))
      (gridPt (ι := I) 530085876) ≤ ((prizeThreshold : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hs := (QuadraticHasseQuarterSafety.quarter_safety D hn
    (by rw [ZMod.card]; decide) (by rw [ZMod.ringChar_zmod_n]; decide) 1).1
  rw [epsMCA_interleaved_eq] at hs
  rw [threshold_eq, gridPt, hn]
  norm_num only [N, Nat.cast_pow, Nat.cast_ofNat] at hs ⊢
  exact hs

/-- The exact operational answer exists on every smooth P2 domain of size 2^30.
The witness uses a single line with four noncollinear cubic heads. -/
theorem quarter_answer {I : Type} [Fintype I] [Nonempty I]
    (D : I ↪ ZMod p₂) [ReedSolomon.Smooth D] (hn : Fintype.card I = N) :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.mcaAnswer D (prizeThreshold : ℝ≥0) 268435456 = some e ∧
        530085877 ≤ e.val ∧ e.val ≤ 553648129 := by
  classical
  let _ : SampleableType (ZMod p₂) := SampleableType.ofFintype _
  have hr (i : Fin N) : dom i ^ (2 ^ 30) = 1 := by
    let z := ArkLib.ProximityGap.PrizeShapePrimeP30Second.g
    have hz : z ^ (2 ^ 30) = 1 := by
      have h := pow_orderOf_eq_one ArkLib.ProximityGap.PrizeShapePrimeP30Second.g
      rwa [orderOf_g] at h
    change (z ^ (i : ℕ)) ^ (2 ^ 30) = 1
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  let _ : ReedSolomon.Smooth dom := smooth_roots dom (Fintype.card_fin _) hr
  refine bracket_of_smooth_witness D dom (lo := 530085876) (hi := 553648129)
    (hn.trans (Fintype.card_fin _).symm) (by rw [hn]; decide) (by rw [hn]; decide)
    (quarter_safe D hn) ?_
  have hf := (SecondPrimePlanarQuartet.quarter 1).1
  rw [epsMCA_interleaved_eq] at hf
  rw [threshold_eq, gridPt, Fintype.card_fin]
  norm_num only [N, Nat.cast_pow, Nat.cast_ofNat] at hf ⊢
  exact hf

/-- Equality of the full scalar and interleaved maximum list sizes, including
radii at which the common value is unknown. -/
theorem quarter_lambda {I κ : Type} [Fintype I] [Nonempty I] [Finite κ] [Nonempty κ]
    (D : I ↪ ZMod p₂) (hn : Fintype.card I = N) {δ : ℝ}
    (hδ : δ * (2 ^ 30 : ℝ) < 667696123) :
    let C := (ReedSolomon.code D 268435456 : Set (I → ZMod p₂))
    Lambda (interleavedCodeSet (κ := κ) C) δ = Lambda C δ := by
  classical
  let _ := Fintype.ofFinite κ
  have hm := lt_of_le_of_lt (quarter_safe D hn)
    (show ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < 1 by norm_num [prizeThreshold])
  apply McaListProjection.rs_lambda_eq D (k := 268435456) (E := 667696122) (L := 530085876)
    (by rw [hn]; decide) (by rw [hn]; decide) (by rw [hn]; decide) hm
  rw [hn]
  norm_num [N] at hδ ⊢
  exact hδ

end ProximityGap.SecondPrimeQuarterAnswer

#print axioms ProximityGap.SecondPrimeQuarterAnswer.smooth_roots
#print axioms ProximityGap.SecondPrimeQuarterAnswer.bracket_of_smooth_witness
#print axioms ProximityGap.SecondPrimeQuarterAnswer.quarter_answer
#print axioms ProximityGap.SecondPrimeQuarterAnswer.quarter_lambda
