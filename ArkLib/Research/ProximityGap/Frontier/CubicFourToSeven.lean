/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.EightCubics
import ArkLib.Research.ProximityGap.Frontier.FourRateList128
import ArkLib.Research.ProximityGap.Frontier.HitFrequency

/-!
# Sixteen-site cubic list decoding for budgets four through seven

Record a hit as +1 and a miss as −1. At eight agreements each pair of
distinct words has inner product at most −4. Five rows would sum to a vector
with squared length at most zero, but every entry of that sum is odd.
At seven agreements the smooth-domain construction supplies eight words.
-/

namespace ProximityGap.CubicFourToSeven

open Code GrandChallenges Finset
open scoped NNReal ENNReal

variable {F I : Type} [Field F] [Fintype I]

/-- At most four words fit in any eight-error ball on sixteen distinct sites. -/
theorem safe (D : I ↪ F) (hn : Fintype.card I = 16) (m : ℕ) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 4 : Set (I → F))) (8 / 16) ≤ 4 := by
  classical
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; decide)
  apply Lambda_le_of_forall_finset_card_le (n := 4)
  intro y T hT
  by_contra! hcard
  obtain ⟨S, hS, h5⟩ := exists_subset_card_eq (show 5 ≤ T.card from hcard)
  have close (w) (hw : w ∈ S) := mem_closeCodewordsRel_iff.mp (hT w (hS hw))
  have hits (w) (hw : w ∈ S) : 8 ≤ agree w y := by
    have hd := (close w hw).2
    rw [relHammingDist_coe, hammingDist_comm, hn, div_le_iff₀ (by norm_num)] at hd
    norm_num at hd
    have total : agree w y + hammingDist w y = 16 := agree_add_hammingDist.trans hn
    omega
  let v (w : I → Fin m → F) (i : I) : ℤ := 2 * (if w i = y i then 1 else 0) - 1
  have dot : ∀ a ∈ S, ∀ b ∈ S, ∑ i, v a i * v b i ≤ -4 + if b = a then 20 else 0 := by
    intro a ha b hb
    by_cases eq : b = a
    · subst b
      have unit (i : I) : v a i * v a i = 1 := by unfold v; split <;> decide
      norm_num [unit, hn]
    simp only [eq, ↓reduceIte]
    have overlap := ReedSolomon.Interleaved.agree_lt_of_mem_interleavedCodeSet
      (close a ha).1 (close b hb).1 (Ne.symm eq)
    have one (i : I) : v a i * v b i ≤
        1 - 2 * (if a i = y i then 1 else 0) - 2 * (if b i = y i then 1 else 0) +
          4 * (if a i = b i then 1 else 0) := by
      unfold v
      split_ifs <;> first | decide | grind
    apply (sum_le_sum (s := univ) fun i _ => one i).trans
    have aa := hits a ha
    have bb := hits b hb
    unfold agree at aa bb overlap
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, sum_const,
      card_univ, hn, nsmul_eq_mul]
    omega
  have upper := HitFrequency.col_moment S univ v (-4) 20 dot
  norm_num [h5] at upper
  apply (not_lt_of_ge upper)
  refine sum_pos (fun i _ => sq_pos_of_ne_zero ?_) univ_nonempty
  simp only [v, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, h5, nsmul_eq_mul]
  omega

/-- Eight errors are safe and nine are unsafe throughout this integer budget
interval on every smooth domain of length sixteen and at every positive width. -/
noncomputable def resolution [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (lo : 4 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 7)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 4 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨8, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 8 : ℝ) = 8 / 16 by norm_num [gridPt, hn]]
    exact (safe D hn m).trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (8 + 1) : ℝ) = 9 / 16 by norm_num [gridPt, hn]] at h
    have bad : (8 : ℕ∞) ≤ 7 := (EightCubics.smooth D hn m).trans
      (h.trans (by exact_mod_cast hi))
    exact (by decide : ¬ (8 : ℕ∞) ≤ 7) bad

#print axioms safe
#print axioms resolution

end ProximityGap.CubicFourToSeven
