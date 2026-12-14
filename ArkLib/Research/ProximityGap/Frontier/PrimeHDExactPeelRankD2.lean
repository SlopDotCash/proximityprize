/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/ExactPeelRankD2.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelOrderTwo

/-!
# Exact order-two contact rank on a box over an arbitrary field
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
open scoped BigOperators

noncomputable section

/-! #### Exact `J -> J + 1` Four-Interval Counting Theorem for `D = 2` Region III -/

private def ilenZ (a b : ℤ) : ℤ := max 0 (b - a + 1)

private theorem ediv2_bounds (x : ℤ) : 2 * Int.ediv x 2 ≤ x ∧ x ≤ 2 * Int.ediv x 2 + 1 := by
  have h1 : 2 * Int.ediv x 2 + Int.emod x 2 = x := Int.mul_ediv_add_emod x 2
  have h2 : 0 ≤ Int.emod x 2 := Int.emod_nonneg x (by decide)
  have h3 : Int.emod x 2 < 2 := Int.emod_lt_of_pos x (by decide)
  omega

private theorem ilenZ_zero_if (a b : ℤ) (h : b < a) : ilenZ a b = 0 := by
  dsimp only [ilenZ]; omega

private theorem card_filter_Icc_int (s : ℕ) (a b : ℤ) (ha : 0 ≤ a) (hb : b ≤ s) :
    (((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b).card : ℤ) =
      ilenZ a b := by
  dsimp only [ilenZ]
  by_cases hle : a ≤ b
  · have hnat :
        ((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b) =
        (Finset.range ((b - a + 1).toNat)).image (fun i => a.toNat + i) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · intro ⟨_, h1, h2⟩
        exact ⟨x - a.toNat, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hnat, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    omega
  · have hemp : ((Finset.range (s + 1)).filter fun x : ℕ => a ≤ (x : ℤ) ∧ (x : ℤ) ≤ b) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; simp only [Finset.mem_filter] at hx; omega
    rw [hemp, Finset.card_empty]; omega

private theorem d2_step_le_sub1 (s lo Tmax J : ℤ)
    (hloJ : lo ≤ J) (hJ : J < 2 * s)
    (hc2 : Tmax + s + 2 * lo ≤ 3 * J + 3) :
    ilenZ 0 (min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2)) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2)))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + s - J - 2)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + s - J + 1)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  by_cases hts : Tmax ≤ s + 1
  · have hA2 : min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2) =
        Int.ediv (Tmax + s - J - 2) 2 := by omega
    have hR2 : max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2) =
        Int.ediv (Tmax + s - J + 1) 2 := by omega
    rw [hA2, hR2]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
          min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
      rw [hRh, hRloH]
      by_cases hsr : 2 * s ≤ 4 * Tmax + 2 * lo - 3 * J - 4
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = s := by omega
        rw [this]; dsimp only [ilenZ]; omega
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [this]; dsimp only [ilenZ]; omega
  · have hA2 : min (Int.ediv (2*s - J - 1) 2) (Int.ediv (Tmax + s - J - 2) 2) =
        Int.ediv (2*s - J - 1) 2 := by omega
    have hR2 : max (Int.ediv (2*Tmax - J) 2) (Int.ediv (Tmax + s - J + 1) 2) =
        Int.ediv (2*Tmax - J) 2 := by omega
    rw [hA2, hR2]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
          min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
      rw [hRh, hRloH]
      by_cases hsr : 2 * s ≤ 4 * Tmax + 2 * lo - 3 * J - 4
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = s := by omega
        rw [this]; dsimp only [ilenZ]; omega
      · have : min s (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [this]; dsimp only [ilenZ]; omega

private theorem d2_step_le_sub2 (s lo Tmax J : ℤ)
    (hloJ : lo ≤ J) (hJ : J < 2 * s) (hsJ : s ≤ J + 1) (hc2 : 3 * J + 3 < Tmax + s + 2 * lo) :
    ilenZ 0 (min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3)) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) +
    ilenZ (max (Tmax + 1) (3*J + 4 - Tmax - 2*lo))
          (min s (Int.ediv (Tmax + 2*lo - 1) 2)) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  by_cases hA : 2 * (Tmax + s + lo - 2*J - 3) ≤ 2 * s - J - 1
  · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
        Tmax + s + lo - 2*J - 3 := by omega
    rw [hAm]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))) = 0 := by
        apply ilenZ_zero_if; omega
      have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
      have hRm : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
          max 0 (Tmax + s + lo - 2*J - 1) := by omega
      rw [hRh, hRlo0, hRhiL, hRm, add_zero]
      by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
      · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
        rw [hm4]; dsimp only [ilenZ]; omega
      · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
        rw [hm4]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      rw [hRh]
      by_cases h5 : 2 * Tmax + 2 * lo ≤ 3 * J + 3
      · have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
        have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
            Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
        rw [hRhiL, hm5]
        by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
        · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
          rw [hm4]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
        · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
          rw [hm4]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
      · have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
        have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = min s Tmax := by omega
        rw [hRhiL, hm5]
        by_cases hst : s ≤ Tmax
        · have hRhi0 : ilenZ (Tmax + 1) (min s (Int.ediv (Tmax + 2*lo - 1) 2)) = 0 := by
            apply ilenZ_zero_if; omega
          have hst' : min s Tmax = s := by omega
          rw [hRhi0, hst', add_zero]
          by_cases hRm : 2 * (Tmax + s + lo - 2*J - 1) ≤ 2 * Tmax - J
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                Int.ediv (2*Tmax - J) 2 := by omega
            rw [this]; dsimp only [ilenZ]; omega
          · have : max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)) =
                max 0 (Tmax + s + lo - 2*J - 1) := by omega
            rw [this]; dsimp only [ilenZ]; omega
        · have hst' : min s Tmax = Tmax := by omega
          have hRm0 : ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
              (s + J + 1 - Tmax - lo) = 0 := by apply ilenZ_zero_if; omega
          rw [hst', hRm0, zero_add]
          by_cases h4 : 2 * s ≤ Tmax + 2 * lo - 1
          · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
            rw [hm4]; dsimp only [ilenZ]; omega
          · have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = Int.ediv (Tmax + 2*lo - 1) 2 := by omega
            rw [hm4]; dsimp only [ilenZ]; omega
  · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
        Int.ediv (2*s - J - 1) 2 := by omega
    have hRhiL : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
    have hm5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = min s Tmax := by omega
    have hm4 : min s (Int.ediv (Tmax + 2*lo - 1) 2) = s := by omega
    have hRem0 : ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2) (Tmax + s + lo - 2*J - 1)))
        (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) = 0 := by apply ilenZ_zero_if; omega
    rw [hAm, hRhiL, hm5, hm4, hRem0, zero_add]
    by_cases hst : s ≤ Tmax
    · have hst' : min s Tmax = s := by omega
      rw [hst']; dsimp only [ilenZ]; omega
    · have hst' : min s Tmax = Tmax := by omega
      rw [hst']; dsimp only [ilenZ]; omega

private theorem d2_step_gt_case (s lo Tmax J : ℤ)
    (hlo : 1 ≤ lo) (hT : 0 ≤ Tmax) (hloJ : lo ≤ J) (hTJ : Tmax ≤ J)
    (hsJ : J + 1 < s) :
    ilenZ (s - J - 1) (min (Int.ediv (2*s - J - 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3))) =
    ilenZ (max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))))
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) +
    ilenZ (Int.ediv (J + 2) 2) (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) +
    ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
          (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + 2*s - 2*J - 3)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + 2*s - 2*J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  by_cases hc2 : Tmax + 2 * lo ≤ 2 * J + 2
  · have hA : min (Int.ediv (2*s - J - 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        Int.ediv (Tmax + 2*s - 2*J - 3) 2 := by omega
    have hR : max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))) =
        Int.ediv (Tmax + 2*s - 2*J) 2 := by omega
    have hRhi0 : ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
        (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) = 0 := by apply ilenZ_zero_if; omega
    rw [hA, hR, hRhi0, add_zero]
    by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
      have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
          (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = 0 := by apply ilenZ_zero_if; omega
      rw [hRh, hRlo0, add_zero]; dsimp only [ilenZ]; omega
    · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
      have hRloH : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
          Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
      rw [hRh, hRloH]; dsimp only [ilenZ]; omega
  · have hA1 : max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3) =
        Tmax + s + lo - 2*J - 3 := by omega
    have hR : max 0 (max (Int.ediv (2*Tmax - J) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))) =
        Tmax + s + lo - 2*J - 1 := by omega
    have hRhiH : min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2) = J + 1 := by omega
    have hRhiL : max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)) =
        max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) := by omega
    rw [hA1, hR, hRhiH, hRhiL]
    by_cases hA2 : 2 * (Tmax + s + lo - 2*J - 3) ≤ 2 * s - J - 1
    · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
          Tmax + s + lo - 2*J - 3 := by omega
      rw [hAm]
      by_cases h3 : 2 * Tmax + lo ≤ 2 * J + 2
      · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = Tmax + s - J - 1 := by omega
        have hRlo0 : ilenZ (Int.ediv (J + 2) 2)
            (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) = 0 := by apply ilenZ_zero_if; omega
        have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
        rw [hRh, hRlo0, hRhiL2, add_zero]; dsimp only [ilenZ]; omega
      · have hRh : min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) = s + J + 1 - Tmax - lo := by omega
        rw [hRh]
        by_cases h5 : 2 * Tmax + 2 * lo ≤ 3 * J + 3
        · have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = 3*J + 4 - Tmax - 2*lo := by omega
          have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) =
              Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2 := by omega
          rw [hRhiL2, hm5]; dsimp only [ilenZ]; omega
        · have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
          have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = Tmax := by omega
          rw [hRhiL2, hm5]; dsimp only [ilenZ]; omega
    · have hAm : min (Int.ediv (2*s - J - 1) 2) (Tmax + s + lo - 2*J - 3) =
          Int.ediv (2*s - J - 1) 2 := by omega
      have hRhiL2 : max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) = Tmax + 1 := by omega
      have hm5 : min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) = Tmax := by omega
      have hRem0 : ilenZ (Tmax + s + lo - 2*J - 1)
          (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) = 0 := by apply ilenZ_zero_if; omega
      rw [hAm, hRhiL2, hm5, hRem0, zero_add]; dsimp only [ilenZ]; omega

private theorem d2_step_ilen_all (s lo Tmax J : ℤ)
    (hlo : 1 ≤ lo) (hT : 0 ≤ Tmax) (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    let add_lo := max 0 (s - J - 1)
    let add_hi := min (Int.ediv (2*s - J - 1) 2)
      (max (Int.ediv (Tmax + s - J - 2) 2) (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)))
    let rem_lo := max 0 (max (Int.ediv (2*Tmax - J) 2) (max (Int.ediv (Tmax + s - J + 1) 2)
      (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1))))
    let rem_hi := min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo))
    let rlo_lo := Int.ediv (J + 2) 2
    let rlo_hi := min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2))
    let rhi_lo := max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo))
    let rhi_hi := min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2))
    ilenZ add_lo add_hi = ilenZ rem_lo rem_hi + ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi := by
  have := ediv2_bounds (2*s - J - 1)
  have := ediv2_bounds (Tmax + s - J - 2)
  have := ediv2_bounds (Tmax + 2*s - 2*J - 3)
  have := ediv2_bounds (2*Tmax - J)
  have := ediv2_bounds (Tmax + s - J + 1)
  have := ediv2_bounds (Tmax + 2*s - 2*J)
  have := ediv2_bounds (J + 2)
  have := ediv2_bounds (4*Tmax + 2*lo - 3*J - 4)
  have := ediv2_bounds (Tmax + 2*lo - 1)
  dsimp only
  by_cases hsJ : s ≤ J + 1
  · have h1 : max 0 (s - J - 1) = 0 := by omega
    have h2 : max (Int.ediv (Tmax + s - J - 2) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) := by omega
    have h3 : max (Int.ediv (Tmax + s - J + 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1)) =
        max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) := by omega
    have h4 : min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) =
        min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) := by omega
    rw [h1, h2, h3, h4]
    by_cases hc2 : Tmax + s + 2 * lo ≤ 3 * J + 3
    · have hA : max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) =
          Int.ediv (Tmax + s - J - 2) 2 := by omega
      have hR : max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) =
          Int.ediv (Tmax + s - J + 1) 2 := by omega
      have hRhi0 : ilenZ (max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)))
          (min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2))) = 0 := by apply ilenZ_zero_if; omega
      rw [hA, hR, hRhi0, add_zero]
      exact d2_step_le_sub1 s lo Tmax J hloJ hJ hc2
    · have hA : max (Int.ediv (Tmax + s - J - 2) 2) (Tmax + s + lo - 2*J - 3) =
          Tmax + s + lo - 2*J - 3 := by omega
      have hR : max (Int.ediv (Tmax + s - J + 1) 2) (Tmax + s + lo - 2*J - 1) =
          Tmax + s + lo - 2*J - 1 := by omega
      have hRhiL : max (Tmax + 1) (max (Int.ediv (J + 2) 2) (3*J + 4 - Tmax - 2*lo)) =
          max (Tmax + 1) (3*J + 4 - Tmax - 2*lo) := by omega
      have hRhiH : min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) =
          min s (Int.ediv (Tmax + 2*lo - 1) 2) := by omega
      rw [hA, hR, hRhiL, hRhiH]
      exact d2_step_le_sub2 s lo Tmax J hloJ hJ hsJ (by omega)
  · have h1 : max 0 (s - J - 1) = s - J - 1 := by omega
    have h2 : max (Int.ediv (Tmax + s - J - 2) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3)) =
        max (Int.ediv (Tmax + 2*s - 2*J - 3) 2) (Tmax + s + lo - 2*J - 3) := by omega
    have h3 : max (Int.ediv (Tmax + s - J + 1) 2)
        (max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1)) =
        max (Int.ediv (Tmax + 2*s - 2*J) 2) (Tmax + s + lo - 2*J - 1) := by omega
    have h4 : min s (min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo)) =
        min (Tmax + s - J - 1) (s + J + 1 - Tmax - lo) := by omega
    have h5 : min s (min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2)) =
        min Tmax (Int.ediv (4*Tmax + 2*lo - 3*J - 4) 2) := by omega
    have h6 : min s (min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2)) =
        min (J + 1) (Int.ediv (Tmax + 2*lo - 1) 2) := by omega
    rw [h1, h2, h3, h4, h5, h6]
    exact d2_step_gt_case s lo Tmax J hlo hT hloJ hTJ (by omega)

private theorem valD2_mono_J (J lo : ℕ) (e : Fin 3 →₀ ℕ) :
    valD2 J (J - lo) e ≤ valD2 (J + 1) (J + 1 - lo) e := by
  unfold valD2
  refine le_min (min_le_left _ _) (le_min ?_ (le_min ?_ ?_))
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by omega)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by omega)))

private theorem valD2_lt_iff (J k M : ℕ) (e : Fin 3 →₀ ℕ) :
    valD2 J k e < M ↔
      jetIdx e + 3 * e 0 < M ∨ (J + jetIdx e + 4 * e 0) / 2 < M ∨
      J + e 0 + e 2 < M ∨ jetIdx e + e 0 + k < M := by
  unfold valD2
  simp only [min_lt_iff]

private theorem valD2_ge_iff (J k M : ℕ) (e : Fin 3 →₀ ℕ) :
    M ≤ valD2 J k e ↔
      M ≤ jetIdx e + 3 * e 0 ∧ M ≤ (J + jetIdx e + 4 * e 0) / 2 ∧
      M ≤ J + e 0 + e 2 ∧ M ≤ jetIdx e + e 0 + k := by
  unfold valD2
  simp only [le_min_iff]

/-- Parametric `nonLeadSetD2` holding `(s, Tmax, lo)` fixed while varying `J` (so `k = J - lo`,
`m = Tmax + s - lo`). -/
private def HparamD2 (s Tmax lo J : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  nonLeadSetD2 (Tmax + s - lo) J s (J - lo)

private def pdParamD2 (s Tmax lo J : ℕ) : ℕ :=
  peelDefect0 2 (Tmax + s - lo) J s (J - lo)

private theorem HparamD2_add_card (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo (J + 1) \ HparamD2 s Tmax lo J).card : ℤ) =
      ilenZ (max 0 ((s : ℤ) - J - 1))
        (min (Int.ediv (2*(s:ℤ) - J - 1) 2)
          (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
            (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))) := by
  have hs : 1 ≤ s := by omega
  have hM0 : Tmax + s - lo + J - (J - lo) = Tmax + s := by omega
  have hM1 : Tmax + s - lo + (J + 1) - (J + 1 - lo) = Tmax + s := by omega
  have hlo0 : J - (J - lo) = lo := by omega
  have hlo1 : (J + 1) - (J + 1 - lo) = lo := by omega
  let add_lo : ℤ := max 0 ((s : ℤ) - J - 1)
  let add_hi : ℤ := min (Int.ediv (2*(s:ℤ) - J - 1) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))
  have hbij : (HparamD2 s Tmax lo (J + 1) \ HparamD2 s Tmax lo J).card =
      ((Finset.range (s + 1)).filter fun e0 : ℕ =>
        add_lo ≤ (e0 : ℤ) ∧ (e0 : ℤ) ≤ add_hi).card := by
    have hdiv1 := ediv2_bounds (2*(s:ℤ) - J - 1)
    have hdiv2 := ediv2_bounds ((Tmax:ℤ) + s - J - 2)
    have hdiv3 := ediv2_bounds ((Tmax:ℤ) + 2*s - 2*J - 3)
    refine Finset.card_bij (fun e _ => e 0) ?_ ?_ ?_
    · intro e he
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he
      have hgr : e 0 + e 1 + e 2 = s := by
        have := he.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hJeq : jetIdx e = J + 1 := by
        by_contra hne
        have hleJ : jetIdx e ≤ J := by omega
        have hvm := valD2_mono_J J lo e
        exact he.2 ⟨⟨he.1.1.1, he.1.1.2.1, hleJ⟩, lt_of_le_of_lt hvm he.1.2⟩
      have hlt := (valD2_lt_iff (J + 1) (J + 1 - lo) (Tmax + s) e).mp he.1.2
      clear he
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp only [add_lo, add_hi]
      refine ⟨by omega, by omega, le_min (by omega) ?_⟩
      rcases hlt with h1 | h2 | h3 | h4
      · exact le_max_of_le_left (by omega)
      · exact le_max_of_le_left (by omega)
      · exact le_max_of_le_right (le_max_of_le_left (by omega))
      · exact le_max_of_le_right (le_max_of_le_right (by omega))
    · intro e1 he1 e2 he2 h0
      have hJ1 : jetIdx e1 = J + 1 ∧ grade e1 = s := by
        simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
          mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he1
        refine ⟨?_, he1.1.1.1⟩
        by_contra hne
        have hvm := valD2_mono_J J lo e1
        exact he1.2 ⟨⟨he1.1.1.1, he1.1.1.2.1, by omega⟩, lt_of_le_of_lt hvm he1.1.2⟩
      have hJ2 : jetIdx e2 = J + 1 ∧ grade e2 = s := by
        simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
          mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he2
        refine ⟨?_, he2.1.1.1⟩
        by_contra hne
        have hvm := valD2_mono_J J lo e2
        exact he2.2 ⟨⟨he2.1.1.1, he2.1.1.2.1, by omega⟩, lt_of_le_of_lt hvm he2.1.2⟩
      have hg1 : e1 0 + e1 1 + e1 2 = s := by
        have := hJ1.2; simp [grade, Fin.sum_univ_three] at this; omega
      have hg2 : e2 0 + e2 1 + e2 2 = s := by
        have := hJ2.2; simp [grade, Fin.sum_univ_three] at this; omega
      have hj1 : e1 1 + 2 * e1 2 = J + 1 := by
        have := hJ1.1; simp [jetIdx, Fin.sum_univ_three] at this; omega
      have hj2 : e2 1 + 2 * e2 2 = J + 1 := by
        have := hJ2.1; simp [jetIdx, Fin.sum_univ_three] at this; omega
      ext i; fin_cases i
      · exact h0
      · change e1 1 = e2 1; omega
      · change e1 2 = e2 2; omega
    · intro e0 he0
      simp only [Finset.mem_filter, Finset.mem_range] at he0
      dsimp only [add_lo, add_hi] at he0
      have he0_lo : (s : ℤ) - J - 1 ≤ e0 := (le_max_right _ _).trans he0.2.1
      have he0_cap : (e0 : ℤ) ≤ Int.ediv (2*(s:ℤ) - J - 1) 2 := he0.2.2.trans (min_le_left _ _)
      have he0_max : (e0 : ℤ) ≤ max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
          (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)) :=
        he0.2.2.trans (min_le_right _ _)
      let e2 := J + 1 + e0 - s
      let e1 := s - e0 - e2
      let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e0, e1, e2]
      have he0' : e 0 = e0 := rfl
      have he1' : e 1 = e1 := rfl
      have he2' : e 2 = e2 := rfl
      have hgr : grade e = s := by
        have : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three]
        rw [this, he0', he1', he2']; dsimp only [e1, e2]; omega
      have hji : jetIdx e = J + 1 := by
        have : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        rw [this, he1', he2']; dsimp only [e1, e2]; omega
      refine ⟨e, ?_, he0'⟩
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1, hgr, hji]
      refine ⟨⟨⟨trivial, by omega, le_refl _⟩, ?_⟩, fun h => by omega⟩
      rw [valD2_lt_iff, hji, he0', he2']
      have hbr : (e0 : ℤ) ≤ Int.ediv ((Tmax:ℤ) + s - J - 2) 2 ∨
          (e0 : ℤ) ≤ Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2 ∨
          (e0 : ℤ) ≤ (Tmax:ℤ) + s + lo - 2*J - 3 := by omega
      rcases hbr with h1 | h2 | h3
      · right; left; omega
      · right; right; left; dsimp only [e2]; omega
      · right; right; right; omega
  rw [hbij]
  have := ediv2_bounds (2*(s:ℤ) - J - 1)
  exact card_filter_Icc_int s add_lo add_hi (by dsimp only [add_lo]; omega)
    (by dsimp only [add_hi]; omega)

private theorem remSet_elem_spec (s Tmax lo J x0 x1 x2 : ℕ)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J)
    (hgr : x0 + x1 + x2 = s) (hlo_e : lo ≤ x1 + 2 * x2) (hhi_e : x1 + 2 * x2 ≤ J)
    (hg1 : Tmax + s ≤ x1 + 2 * x2 + 3 * x0)
    (hg2 : Tmax + s ≤ (J + 1 + (x1 + 2 * x2) + 4 * x0) / 2)
    (hg3 : Tmax + s ≤ J + 1 + x0 + x2)
    (hg4 : Tmax + s ≤ x1 + 2 * x2 + x0 + (J + 1 - lo))
    (hlt : x1 + 2 * x2 + 3 * x0 < Tmax + s ∨
           (J + (x1 + 2 * x2) + 4 * x0) / 2 < Tmax + s ∨
           J + x0 + x2 < Tmax + s ∨
           x1 + 2 * x2 + x0 + (J - lo) < Tmax + s) :
    (x2 : ℤ) = max (2*(Tmax:ℤ) + s - J - 1 - 3*x0)
      (max ((Tmax:ℤ) + s - J - 1 - x0) ((Tmax:ℤ) + lo - J - 1)) ∧
    x0 ≤ s ∧
    2*(Tmax:ℤ) - J ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + s - J + 1 ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + 2*s - 2*J ≤ 2*x0 + 1 ∧
    (Tmax:ℤ) + s + lo - 2*J - 1 ≤ x0 ∧
    (x0 : ℤ) ≤ (Tmax:ℤ) + s - J - 1 ∧
    (x0 : ℤ) ≤ (s:ℤ) + J + 1 - Tmax - lo := by
  have hg2' : 2 * (Tmax + s) ≤ J + 1 + (x1 + 2 * x2) + 4 * x0 := by omega
  have hx2 : (x2 : ℤ) = max (2*(Tmax:ℤ) + s - J - 1 - 3*x0)
      (max ((Tmax:ℤ) + s - J - 1 - x0) ((Tmax:ℤ) + lo - J - 1)) := by
    rcases hlt with hl1 | hl2 | hl3 | hl4 <;> omega
  refine ⟨hx2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem HparamD2_rem_card (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo J \ HparamD2 s Tmax lo (J + 1)).card : ℤ) =
      ilenZ
        (max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
          (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
            (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1)))))
        (min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))) := by
  have hs : 1 ≤ s := by omega
  have hM0 : Tmax + s - lo + J - (J - lo) = Tmax + s := by omega
  have hM1 : Tmax + s - lo + (J + 1) - (J + 1 - lo) = Tmax + s := by omega
  have hlo0 : J - (J - lo) = lo := by omega
  have hlo1 : (J + 1) - (J + 1 - lo) = lo := by omega
  let rem_lo : ℤ := max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1))))
  let rem_hi : ℤ := min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))
  have hbij : (HparamD2 s Tmax lo J \ HparamD2 s Tmax lo (J + 1)).card =
      ((Finset.range (s + 1)).filter fun e0 : ℕ =>
        rem_lo ≤ (e0 : ℤ) ∧ (e0 : ℤ) ≤ rem_hi).card := by
    have hdiv1 := ediv2_bounds (2*(Tmax:ℤ) - J)
    have hdiv2 := ediv2_bounds ((Tmax:ℤ) + s - J + 1)
    have hdiv3 := ediv2_bounds ((Tmax:ℤ) + 2*s - 2*J)
    refine Finset.card_bij (fun e _ => e 0) ?_ ?_ ?_
    · intro e he
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he
      have hgr : e 0 + e 1 + e 2 = s := by
        have := he.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hge : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e := by
        by_contra hlt
        exact he.2 ⟨⟨he.1.1.1, he.1.1.2.1, by omega⟩, by omega⟩
      obtain ⟨hg1, hg2, hg3, hg4⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e).mp hge
      have hlt := (valD2_lt_iff J (J - lo) (Tmax + s) e).mp he.1.2
      have hlo_e := he.1.1.2.1
      have hhi_e := he.1.1.2.2
      rw [hji] at hlo_e hhi_e hg1 hg2 hg4 hlt
      obtain ⟨_, hs0, h1, h2, h3, h4, hb1, hb2⟩ :=
        remSet_elem_spec s Tmax lo J (e 0) (e 1) (e 2) hloJ hTJ
          hgr hlo_e hhi_e hg1 hg2 hg3 hg4 hlt
      have hrl1 : Int.ediv (2*(Tmax:ℤ) - J) 2 ≤ e 0 := by omega
      have hrl2 : Int.ediv ((Tmax:ℤ) + s - J + 1) 2 ≤ e 0 := by omega
      have hrl3 : Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2 ≤ e 0 := by omega
      simp only [Finset.mem_filter, Finset.mem_range]
      dsimp only [rem_lo, rem_hi]
      refine ⟨Nat.lt_succ_of_le hs0, ?_, ?_⟩
      · exact max_le (Int.natCast_nonneg _) (max_le hrl1 (max_le hrl2 (max_le hrl3 h4)))
      · exact le_min (Int.ofNat_le.mpr hs0) (le_min hb1 hb2)
    · intro e1 he1 e2 he2 h0
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1] at he1 he2
      have hg1 : e1 0 + e1 1 + e1 2 = s := by
        have := he1.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hg2 : e2 0 + e2 1 + e2 2 = s := by
        have := he2.1.1.1; simp [grade, Fin.sum_univ_three] at this; omega
      have hj1 : jetIdx e1 = e1 1 + 2 * e1 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hj2 : jetIdx e2 = e2 1 + 2 * e2 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hge1 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e1 := by
        by_contra hlt; exact he1.2 ⟨⟨he1.1.1.1, he1.1.1.2.1, by omega⟩, by omega⟩
      have hge2 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e2 := by
        by_contra hlt; exact he2.2 ⟨⟨he2.1.1.1, he2.1.1.2.1, by omega⟩, by omega⟩
      obtain ⟨ha1, hb1, hc1, hd1⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e1).mp hge1
      obtain ⟨ha2, hb2, hc2, hd2⟩ := (valD2_ge_iff (J + 1) (J + 1 - lo) (Tmax + s) e2).mp hge2
      have hlt1 := (valD2_lt_iff J (J - lo) (Tmax + s) e1).mp he1.1.2
      have hlt2 := (valD2_lt_iff J (J - lo) (Tmax + s) e2).mp he2.1.2
      have hlo1' := he1.1.1.2.1; have hhi1' := he1.1.1.2.2
      have hlo2' := he2.1.1.2.1; have hhi2' := he2.1.1.2.2
      rw [hj1] at hlo1' hhi1' ha1 hb1 hd1 hlt1
      rw [hj2] at hlo2' hhi2' ha2 hb2 hd2 hlt2
      have hx2_1 := (remSet_elem_spec s Tmax lo J (e1 0) (e1 1) (e1 2) hloJ hTJ
        hg1 hlo1' hhi1' ha1 hb1 hc1 hd1 hlt1).1
      have hx2_2 := (remSet_elem_spec s Tmax lo J (e2 0) (e2 1) (e2 2) hloJ hTJ
        hg2 hlo2' hhi2' ha2 hb2 hc2 hd2 hlt2).1
      have he2_eq : e1 2 = e2 2 := by rw [h0] at hx2_1; omega
      ext i; fin_cases i
      · exact h0
      · change e1 1 = e2 1; omega
      · exact he2_eq
    · intro e0 he0
      simp only [Finset.mem_filter, Finset.mem_range] at he0
      dsimp only [rem_lo, rem_hi] at he0
      have hrl1 : Int.ediv (2*(Tmax:ℤ) - J) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans he0.2.1)
      have hrl2 : Int.ediv ((Tmax:ℤ) + s - J + 1) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1))
      have hrl3 : Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2 ≤ e0 :=
        (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1)))
      have hrl4 : (Tmax:ℤ) + s + lo - 2*J - 1 ≤ e0 :=
        (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans he0.2.1)))
      have hrh1 : (e0 : ℤ) ≤ (Tmax:ℤ) + s - J - 1 :=
        he0.2.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hrh2 : (e0 : ℤ) ≤ (s:ℤ) + J + 1 - Tmax - lo :=
        he0.2.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      let aZ : ℤ := 2 * (Tmax : ℤ) + s - J - 1 - 3 * e0
      let bZ : ℤ := (Tmax : ℤ) + s - J - 1 - e0
      let cZ : ℤ := (Tmax : ℤ) + lo - J - 1
      let e2Z : ℤ := max aZ (max bZ cZ)
      have he2_nn : 0 ≤ e2Z := by dsimp only [e2Z, bZ]; omega
      let e2 := e2Z.toNat
      have he2_cast : (e2 : ℤ) = e2Z := Int.toNat_of_nonneg he2_nn
      have he02_le : e0 + e2 ≤ s := by dsimp only [e2Z, aZ, bZ, cZ] at he2_cast; omega
      let e1 := s - e0 - e2
      let e : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![e0, e1, e2]
      have he0' : e 0 = e0 := rfl
      have he1' : e 1 = e1 := rfl
      have he2' : e 2 = e2 := rfl
      have hgr : grade e = s := by
        have : grade e = e 0 + e 1 + e 2 := by simp [grade, Fin.sum_univ_three]
        rw [this, he0', he1', he2']; dsimp only [e1]; omega
      have hji : jetIdx e = e1 + 2 * e2 := by
        have : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        rw [this, he1', he2']
      refine ⟨e, ?_, he0'⟩
      simp only [HparamD2, nonLeadSetD2, Finset.mem_sdiff, Finset.mem_filter,
        mem_blockDomExp, hM0, hM1, hlo0, hlo1, hgr, hji]
      have he2_eq : (e2 : ℤ) = aZ ∨ (e2 : ℤ) = bZ ∨ (e2 : ℤ) = cZ := by
        rw [he2_cast]; dsimp only [e2Z]; omega
      refine ⟨⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩
      · dsimp only [e1, e2Z, cZ] at he2_cast ⊢; omega
      · dsimp only [e1, e2Z, aZ, bZ, cZ] at he2_cast ⊢; omega
      · rw [valD2_lt_iff, hji, he0', he2']
        rcases he2_eq with hm | hm | hm
        · right; left; dsimp only [e1, aZ] at hm ⊢; omega
        · right; right; left; dsimp only [bZ] at hm; omega
        · right; right; right; dsimp only [e1, cZ] at hm ⊢; omega
      · intro h
        have hlt1 := h.2
        have hge1 : Tmax + s ≤ valD2 (J + 1) (J + 1 - lo) e := by
          rw [valD2_ge_iff, hji, he0', he2']
          dsimp only [e1, e2Z, aZ, bZ, cZ] at he2_cast ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩
        omega
  rw [hbij]
  exact card_filter_Icc_int s rem_lo rem_hi (by dsimp only [rem_lo]; omega)
    (by dsimp only [rem_hi]; omega)

private theorem pdParamD2_step (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) :
    (pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ) =
      ilenZ (Int.ediv ((J : ℤ) + 2) 2)
        (min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))) +
      ilenZ (max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo)))
        (min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))) := by
  let rlo_lo : ℤ := Int.ediv ((J : ℤ) + 2) 2
  let rlo_hi : ℤ := min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))
  let rhi_lo : ℤ := max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo))
  let rhi_hi : ℤ := min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))
  let term (J' sr : ℕ) : ℕ :=
    if J' + 1 ≤ 2 * sr then
      peelDefect 1 sr (2 * sr - J' - 1) (J' + 1 - Tmax) (initL1 2 Tmax lo sr)
    else 0
  have hpd_eq (J' : ℕ) (hloJ' : lo ≤ J') (hTJ' : Tmax ≤ J') :
      pdParamD2 s Tmax lo J' = ∑ sr ∈ Finset.range (s + 1), term J' sr := by
    unfold pdParamD2 peelDefect0
    have hT_eq : Tmax + s - lo + J' - s - (J' - lo) = Tmax := by omega
    have hlo_eq : J' - (J' - lo) = lo := by omega
    rw [hT_eq, hlo_eq]
    by_cases hJ' : J' < 2 * s
    · rw [ite_eq_left hJ']
      let R := min s ((2 * s - J' - 1) / 2) + 1
      have hRle : R ≤ s + 1 := by dsimp only [R]; omega
      calc
        ∑ r ∈ Finset.range R,
            peelDefect 1 (s - r) (2 * (s - r) - J' - 1) (J' + 1 - Tmax) (initL1 2 Tmax lo (s - r))
          = ∑ r ∈ Finset.range R, term J' (s - r) := by
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrR : r < R := Finset.mem_range.mp hr
            have h2r : 2 * r ≤ 2 * s - J' - 1 := by
              have hd : r ≤ (2 * s - J' - 1) / 2 := by dsimp only [R] at hrR; omega
              have := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hd; omega
            dsimp only [term]; rw [ite_eq_left (by omega)]
        _ = ∑ r ∈ Finset.range (s + 1), term J' (s - r) := by
            refine Finset.sum_subset (Finset.range_mono hRle) fun r hr1 hr2 => ?_
            have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr1)
            have hgt : ¬ (J' + 1 ≤ 2 * (s - r)) := by
              intro hle
              have hd : r ≤ (2 * s - J' - 1) / 2 :=
                (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
              exact hr2 (Finset.mem_range.mpr (by dsimp only [R]; omega))
            dsimp only [term]; rw [ite_eq_right hgt]
        _ = ∑ sr ∈ Finset.range (s + 1), term J' sr := by
            refine Finset.sum_bij (fun r _ => s - r)
              (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega))
              (fun r1 hr1 r2 hr2 h => by
                have := Finset.mem_range.mp hr1; have := Finset.mem_range.mp hr2; omega)
              (fun sr hsr => ⟨s - sr, Finset.mem_range.mpr (by have := Finset.mem_range.mp hsr; omega),
                by have := Finset.mem_range.mp hsr; omega⟩)
              (fun _ _ => rfl)
    · rw [ite_eq_right hJ']
      symm; refine Finset.sum_eq_zero fun sr hsr => ?_
      have := Finset.mem_range.mp hsr
      dsimp only [term]; rw [ite_eq_right (by omega)]
  rw [hpd_eq J hloJ hTJ, hpd_eq (J + 1) (by omega) (by omega)]
  have hstep_sr (sr : ℕ) (hsr : sr ≤ s) :
      term (J + 1) sr ≤ term J sr ∧
      term J sr ≤ term (J + 1) sr + 1 ∧
      (term (J + 1) sr < term J sr ↔
        ((rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi) ∨
         (rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi))) := by
    have hdivJ := ediv2_bounds ((J:ℤ) + 2)
    have hdivL := ediv2_bounds (4*(Tmax:ℤ) + 2*lo - 3*J - 4)
    have hdivH := ediv2_bounds ((Tmax:ℤ) + 2*lo - 1)
    dsimp only [term, peelDefect, rlo_lo, rlo_hi, rhi_lo, rhi_hi]
    set L1 := initL1 2 Tmax lo sr
    have hL1_iff (V : ℕ) : L1 ≤ V ↔ lo ≤ sr + V ∧ Tmax + 2 * lo ≤ 2 * sr + 3 * V :=
      initL1_le_iff 2 Tmax lo sr V
    have hL1_ge : J + 2 - Tmax ≤ L1 ↔
        (sr + J + 2 ≤ Tmax + lo ∨ 2 * sr + 3 * J + 4 ≤ 4 * Tmax + 2 * lo) := by
      have hnot : J + 2 - Tmax ≤ L1 ↔ ¬ (L1 ≤ J + 1 - Tmax) := by omega
      rw [hnot, hL1_iff]; omega
    have hL1_hi : (1 ≤ L1 ∧ J + 2 ≤ sr + L1) ↔
        (2 * sr < Tmax + 2 * lo ∧ 3 * J + 4 ≤ Tmax + 2 * lo + sr) := by
      by_cases h1 : sr < J + 2
      · have hnot : J + 2 ≤ sr + L1 ↔ ¬ (L1 ≤ J + 1 - sr) := by omega
        have hnz : 1 ≤ L1 ↔ ¬ (L1 ≤ 0) := by omega
        rw [hnot, hnz, hL1_iff, hL1_iff]; omega
      · have hnz : 1 ≤ L1 ↔ ¬ (L1 ≤ 0) := by omega
        rw [hnz, hL1_iff]; omega
    by_cases hL0 : L1 = 0
    · have hno_lo : ¬ (J + 2 - Tmax ≤ L1) := by omega
      have hno_hi : ¬ (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by omega
      rw [hL1_ge] at hno_lo; rw [hL1_hi] at hno_hi
      simp only [hL0, ↓reduceIte]
      have h0_eq :
          (if J + 1 + 1 ≤ 2 * sr then 0 else 0) = 0 ∧
          (if J + 1 ≤ 2 * sr then 0 else 0) = 0 := by simp
      rw [h0_eq.1, h0_eq.2]
      refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
      exfalso
      rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
    · have hL1_pos : 1 ≤ L1 := by omega
      simp only [hL0, ↓reduceIte]
      by_cases h2sr : J + 1 ≤ 2 * sr
      · rw [ite_eq_left h2sr]
        have hB1 : 2 * sr - J - 1 + (J + 1 - Tmax) = 2 * sr - Tmax := by omega
        rw [hB1]
        by_cases h2sr2 : J + 2 ≤ 2 * sr
        · rw [ite_eq_left h2sr2]
          have hB2 : 2 * sr - (J + 1) - 1 + (J + 1 + 1 - Tmax) = 2 * sr - Tmax := by omega
          rw [hB2]
          by_cases hsrJ : sr ≤ J + 1
          · have hm1 : min sr (2 * sr - J - 1) = 2 * sr - J - 1 := by omega
            have hm2 : min sr (2 * sr - (J + 1) - 1) = 2 * sr - J - 2 := by omega
            rw [hm1, hm2]
            by_cases hsrT : sr ≤ Tmax
            · have hminB : min sr (2 * sr - Tmax) = 2 * sr - Tmax := by omega
              rw [hminB]
              have hiff_lt :
                  (2 * sr - J - 2 + 1 - if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) <
                  (2 * sr - J - 1 + 1 - if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) ↔
                  J + 2 - Tmax ≤ L1 := by
                split_ifs <;> omega
              refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
              rw [hiff_lt, hL1_ge]
              constructor
              · intro h; left; exact ⟨by omega, by omega⟩
              · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
            · have hminB : min sr (2 * sr - Tmax) = sr := by omega
              rw [hminB]
              have hiff_lt :
                  (2 * sr - J - 2 + 1 - if L1 ≤ sr then sr + 1 - L1 else 0) <
                  (2 * sr - J - 1 + 1 - if L1 ≤ sr then sr + 1 - L1 else 0) ↔
                  (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by
                split_ifs <;> omega
              refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, ?_⟩
              rw [hiff_lt, hL1_hi]
              constructor
              · intro h; right; exact ⟨by omega, by omega⟩
              · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
          · have hm1 : min sr (2 * sr - J - 1) = sr := by omega
            have hm2 : min sr (2 * sr - (J + 1) - 1) = sr := by omega
            rw [hm1, hm2]
            refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
            exfalso; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
        · rw [ite_eq_right h2sr2]
          have h2eq : 2 * sr = J + 1 := by omega
          have hm0 : min sr (2 * sr - J - 1) = 0 := by omega
          rw [hm0]
          by_cases hsrT : sr ≤ Tmax
          · have hminB : min sr (2 * sr - Tmax) = 2 * sr - Tmax := by omega
            rw [hminB]
            have hiff_lt :
                0 < 0 + 1 - (if L1 ≤ 2 * sr - Tmax then 2 * sr - Tmax + 1 - L1 else 0) ↔
                J + 2 - Tmax ≤ L1 := by
              split_ifs <;> omega
            refine ⟨Nat.zero_le _, by split_ifs <;> omega, ?_⟩
            rw [hiff_lt, hL1_ge]
            constructor
            · intro h; left; exact ⟨by omega, by omega⟩
            · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
          · have hminB : min sr (2 * sr - Tmax) = sr := by omega
            rw [hminB]
            have hiff_lt :
                0 < 0 + 1 - (if L1 ≤ sr then sr + 1 - L1 else 0) ↔
                (1 ≤ L1 ∧ J + 2 ≤ sr + L1) := by
              split_ifs <;> omega
            refine ⟨Nat.zero_le _, by split_ifs <;> omega, ?_⟩
            rw [hiff_lt, hL1_hi]
            constructor
            · intro h; right; exact ⟨by omega, by omega⟩
            · intro h; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      · rw [ite_eq_right h2sr, ite_eq_right (by omega)]
        refine ⟨le_refl _, by omega, ⟨fun h => by omega, fun h => ?_⟩⟩
        exfalso; rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  let Slo := (Finset.range (s + 1)).filter fun sr : ℕ => rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi
  let Shi := (Finset.range (s + 1)).filter fun sr : ℕ => rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
  have hnat : ∑ sr ∈ Finset.range (s + 1), term J sr =
      (∑ sr ∈ Finset.range (s + 1), term (J + 1) sr) + Slo.card + Shi.card := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sr hsr => ?_
    have hsr_le : sr ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr)
    obtain ⟨h1, h2, h3⟩ := hstep_sr sr hsr_le
    have hnot_both : ¬ ((rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi) ∧
        (rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi)) := by
      intro ⟨a, b⟩; dsimp only [rlo_hi, rhi_lo] at a b; omega
    by_cases c1 : rlo_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rlo_hi
    · by_cases c2 : rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
      · exact absurd ⟨c1, c2⟩ hnot_both
      · rw [ite_eq_left c1, ite_eq_right c2]
        have := h3.mpr (Or.inl c1); omega
    · by_cases c2 : rhi_lo ≤ (sr : ℤ) ∧ (sr : ℤ) ≤ rhi_hi
      · rw [ite_eq_right c1, ite_eq_left c2]
        have := h3.mpr (Or.inr c2); omega
      · rw [ite_eq_right c1, ite_eq_right c2]
        have : ¬ (term (J + 1) sr < term J sr) := fun h => by
          rcases h3.mp h with h1' | h2'
          · exact c1 h1'
          · exact c2 h2'
        omega
  have hcast_eq :
      ((∑ sr ∈ Finset.range (s + 1), term J sr : ℕ) : ℤ) -
        ((∑ sr ∈ Finset.range (s + 1), term (J + 1) sr : ℕ) : ℤ) =
      (Slo.card : ℤ) + (Shi.card : ℤ) := by
    have hz := congrArg (Int.ofNat) hnat
    omega
  rw [hcast_eq]
  have := ediv2_bounds ((J:ℤ) + 2)
  have hlo_c : (Slo.card : ℤ) = ilenZ rlo_lo rlo_hi :=
    card_filter_Icc_int s rlo_lo rlo_hi (by dsimp only [rlo_lo]; omega)
      (by dsimp only [rlo_hi]; omega)
  have hhi_c : (Shi.card : ℤ) = ilenZ rhi_lo rhi_hi :=
    card_filter_Icc_int s rhi_lo rhi_hi (by dsimp only [rhi_lo]; omega)
      (by dsimp only [rhi_hi]; omega)
  rw [hlo_c, hhi_c]

private theorem HparamD2_step (s Tmax lo J : ℕ)
    (hlo : 1 ≤ lo) (hT : 1 ≤ Tmax) (hlo_le : lo ≤ Tmax + s)
    (hloJ : lo ≤ J) (hTJ : Tmax ≤ J) (hJ : J < 2 * s) :
    ((HparamD2 s Tmax lo (J + 1)).card : ℤ) - ((HparamD2 s Tmax lo J).card : ℤ) =
      ((pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ)) := by
  let H0 := HparamD2 s Tmax lo J
  let H1 := HparamD2 s Tmax lo (J + 1)
  have hdiff_H : (H1.card : ℤ) - (H0.card : ℤ) =
      ((H1 \ H0).card : ℤ) - ((H0 \ H1).card : ℤ) := by
    have h1 := Finset.card_sdiff_add_card_inter H1 H0
    have h2 := Finset.card_sdiff_add_card_inter H0 H1
    rw [Finset.inter_comm] at h2
    omega
  let add_lo : ℤ := max 0 ((s : ℤ) - J - 1)
  let add_hi : ℤ := min (Int.ediv (2*(s:ℤ) - J - 1) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J - 2) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J - 3) 2) ((Tmax:ℤ) + s + lo - 2*J - 3)))
  let rem_lo : ℤ := max 0 (max (Int.ediv (2*(Tmax:ℤ) - J) 2)
    (max (Int.ediv ((Tmax:ℤ) + s - J + 1) 2)
      (max (Int.ediv ((Tmax:ℤ) + 2*s - 2*J) 2) ((Tmax:ℤ) + s + lo - 2*J - 1))))
  let rem_hi : ℤ := min (s : ℤ) (min ((Tmax:ℤ) + s - J - 1) ((s:ℤ) + J + 1 - Tmax - lo))
  let rlo_lo : ℤ := Int.ediv ((J : ℤ) + 2) 2
  let rlo_hi : ℤ := min (s : ℤ) (min (Tmax : ℤ) (Int.ediv (4*(Tmax:ℤ) + 2*lo - 3*J - 4) 2))
  let rhi_lo : ℤ := max ((Tmax:ℤ) + 1) (max (Int.ediv ((J:ℤ) + 2) 2) (3*(J:ℤ) + 4 - Tmax - 2*lo))
  let rhi_hi : ℤ := min (s : ℤ) (min ((J:ℤ) + 1) (Int.ediv ((Tmax:ℤ) + 2*lo - 1) 2))
  have hAdd_card : ((H1 \ H0).card : ℤ) = ilenZ add_lo add_hi :=
    HparamD2_add_card s Tmax lo J hlo hT hlo_le hloJ hTJ hJ
  have hRem_card : ((H0 \ H1).card : ℤ) = ilenZ rem_lo rem_hi :=
    HparamD2_rem_card s Tmax lo J hlo hT hlo_le hloJ hTJ hJ
  have hpd_diff : (pdParamD2 s Tmax lo J : ℤ) - (pdParamD2 s Tmax lo (J + 1) : ℤ) =
      ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi :=
    pdParamD2_step s Tmax lo J hlo hT hlo_le hloJ hTJ
  rw [hdiff_H, hAdd_card, hRem_card, hpd_diff]
  have hmain := d2_step_ilen_all (s : ℤ) (lo : ℤ) (Tmax : ℤ) (J : ℤ)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  change ilenZ add_lo add_hi =
      ilenZ rem_lo rem_hi + ilenZ rlo_lo rlo_hi + ilenZ rhi_lo rhi_hi at hmain
  rw [hmain]; ring

private theorem nonLeadSetD2_card_eq (m J s k : ℕ) (hreg : m ≤ s + k) (hk : k < J) :
    (nonLeadSetD2 m J s k).card = (blockTargExp 2 m J s k).card - peelDefect0 2 m J s k := by
  by_cases hT0 : m + J ≤ s + k
  · -- Target set is empty because `jetIdx e + 3 * e 0 ≥ grade e = s ≥ m + J - k`.
    have htarg0 : blockTargExp 2 m J s k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨hgs, _, hm_lt⟩ := mem_blockTargExp.mp he
      have h1 := grade_eq_add_jdiff e
      have h2 := jdiff_le_jetIdx e
      omega
    have hnon0 : nonLeadSetD2 m J s k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have he' := Finset.mem_filter.mp he
      obtain ⟨hgs, hlo, hhi⟩ := mem_blockDomExp.mp he'.1
      have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
      have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
      have hlt := (valD2_lt_iff J k (m + J - k) e).mp he'.2
      rcases hlt with l1 | l2 | l3 | l4 <;> omega
    rw [hnon0, htarg0, Finset.card_empty, Nat.zero_sub]
  · let lo := J - k
    let Tmax := m + J - s - k
    have hlo1 : 1 ≤ lo := by dsimp only [lo]; omega
    have hT1 : 1 ≤ Tmax := by dsimp only [Tmax]; omega
    have hlo_le : lo ≤ Tmax + s := by dsimp only [lo, Tmax]; omega
    have hTJ : Tmax ≤ J := by dsimp only [Tmax]; omega
    have hloJ : lo ≤ J := by dsimp only [lo]; omega
    have hTarg_eq (J' : ℕ) (hloJ' : lo ≤ J') :
        blockTargExp 2 (Tmax + s - lo) J' s (J' - lo) = blockTargExp 2 m J s k := by
      ext e
      simp only [mem_blockTargExp]
      have h1 : J' - (J' - lo) = J - k := by dsimp only [lo]; omega
      have h2 : Tmax + s - lo + J' - (J' - lo) = m + J - k := by dsimp only [Tmax, lo]; omega
      omega
    have hbase : ∀ J0 : ℕ, 2 * s ≤ J0 → lo ≤ J0 → Tmax ≤ J0 →
        (HparamD2 s Tmax lo J0).card + pdParamD2 s Tmax lo J0 =
          (blockTargExp 2 m J s k).card := by
      intro J0 hJ0 hloJ0 hTJ0
      have hpd : pdParamD2 s Tmax lo J0 = 0 := by
        unfold pdParamD2 peelDefect0; rw [ite_eq_right (by omega)]
      rw [hpd, add_zero, ← hTarg_eq J0 hloJ0]
      congr 1
      ext e
      simp only [HparamD2, nonLeadSetD2, Finset.mem_filter, mem_blockDomExp, mem_blockTargExp]
      have hM : Tmax + s - lo + J0 - (J0 - lo) = Tmax + s := by omega
      have hlo' : J0 - (J0 - lo) = lo := by omega
      rw [hM, hlo']
      constructor
      · rintro ⟨⟨hgs, hlo_e, _⟩, hlt⟩
        have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
        have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        have hlt' := (valD2_lt_iff J0 (J0 - lo) (Tmax + s) e).mp hlt
        refine ⟨hgs, hlo_e, ?_⟩
        rcases hlt' with l1 | l2 | l3 | l4 <;> omega
      · rintro ⟨hgs, hlo_e, hlt⟩
        have hgr : e 0 + e 1 + e 2 = s := by simp [grade, Fin.sum_univ_three] at hgs; omega
        have hji : jetIdx e = e 1 + 2 * e 2 := by simp [jetIdx, Fin.sum_univ_three]
        refine ⟨⟨hgs, hlo_e, by omega⟩, ?_⟩
        have hle : valD2 J0 (J0 - lo) e ≤ jetIdx e + 3 * e 0 := min_le_left _ _
        omega
    have hinv : ∀ d : ℕ, ∀ J' : ℕ, J' + d = max J (2 * s) → lo ≤ J' → Tmax ≤ J' →
        (HparamD2 s Tmax lo J').card + pdParamD2 s Tmax lo J' =
          (blockTargExp 2 m J s k).card := by
      intro d
      induction d with
      | zero =>
        intro J' hJ' hloJ' hTJ'
        exact hbase J' (by omega) hloJ' hTJ'
      | succ d ih =>
        intro J' hJ' hloJ' hTJ'
        by_cases hJ2s : J' < 2 * s
        · have hnext := ih (J' + 1) (by omega) (by omega) (by omega)
          have hstep := HparamD2_step s Tmax lo J' hlo1 hT1 hlo_le hloJ' hTJ' hJ2s
          omega
        · exact hbase J' (by omega) hloJ' hTJ'
    have hfull := hinv (max J (2 * s) - J) J (by omega) hloJ hTJ
    have hH_eq : HparamD2 s Tmax lo J = nonLeadSetD2 m J s k := by
      unfold HparamD2
      have hm_eq : Tmax + s - lo = m := by dsimp only [Tmax, lo]; omega
      have hk_eq : J - lo = k := by dsimp only [lo]; omega
      rw [hm_eq, hk_eq]
    have hP_eq : pdParamD2 s Tmax lo J = peelDefect0 2 m J s k := by
      unfold pdParamD2
      have hm_eq : Tmax + s - lo = m := by dsimp only [Tmax, lo]; omega
      have hk_eq : J - lo = k := by dsimp only [lo]; omega
      rw [hm_eq, hk_eq]
    rw [hH_eq, hP_eq] at hfull
    omega

/-- **Exact Order-`D = 2` Region-III Block Rank Equality (`regionIII_D2_rank_eq`):**
For EVERY Region-III block (`k < J`, `m ≤ s + k`) and EVERY field `K` (including `ZMod 2` and
`KoalaBear`), `rank_K(phiBlockMat 1 m J s k K) = |blockTargExp| - peelDefect0 2 m J s k`. -/
theorem regionIII_D2_rank_eq (m J s k : ℕ) (K : Type*) [Field K]
    (hreg : m ≤ s + k) (hk : k < J) :
    (phiBlockMat 1 m J s k K).rank =
      (blockTargExp 2 m J s k).card - peelDefect0 2 m J s k := by
  apply le_antisymm
  · rw [← nonLeadSetD2_card_eq m J s k hreg hk]
    exact regionIII_D2_rank_le_nonLead m J s k K hk.le
  · exact regionIII_rank_ge 1 m J s k K hreg hk

/-- **Exact Order-`D = 2` Euler-Block Rank Equality (`blockMat_D2_rank_eq`):**
Across ALL three regions (Region I, Region II, Region III) and EVERY field `K`:
`(blockMat 1 m J s k K).rank = peelBlockLB 2 m J s k`. -/
theorem blockMat_D2_rank_eq (m J s k : ℕ) (K : Type*) [Field K] :
    (blockMat 1 m J s k K).rank = peelBlockLB 2 m J s k := by
  apply le_antisymm
  · rw [blockMat_rank_eq_phiBlockMat]
    unfold peelBlockLB
    split_ifs with hreg
    · unfold blockB0
      have h1 : (phiBlockMat 1 m J s k K).rank ≤ (blockDomExp 2 J s k).card := by
        have h := LinearMap.finrank_range_add_finrank_ker (phiBlockMat 1 m J s k K).mulVecLin
        rw [Module.finrank_fintype_fun_eq_card] at h
        have hc : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card :=
          Fintype.card_coe (blockDomExp 2 J s k)
        change Module.finrank K (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin) ≤ _
        omega
      have h2 : (phiBlockMat 1 m J s k K).rank ≤ (blockTargExp 2 m J s k).card := by
        have h := Submodule.finrank_le (LinearMap.range (phiBlockMat 1 m J s k K).mulVecLin)
        rw [Module.finrank_fintype_fun_eq_card] at h
        have hc : Fintype.card (blockTargExp (1 + 1) m J s k) = (blockTargExp 2 m J s k).card :=
          Fintype.card_coe (blockTargExp 2 m J s k)
        exact h.trans_eq hc
      exact le_min h1 h2
    · push Not at hreg
      exact (regionIII_D2_rank_eq m J s k K hreg.2 hreg.1).le
  · exact peelBlockLB_le_blockMat_rank 1 m J s k K

/-- Sharp contact rank on the full order-two box, over an arbitrary field. -/
theorem localContact_D2_finrank_eq_peelLB (m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
        (LinearMap.range ((localContact 2 m x r).domRestrict (BoxSpace 2 B J K))) =
      peelLB 2 m B J := by
  apply le_antisymm
  · refine (localContact_finrank_le_sum_blockMat_rank 1 m B J x r).trans_eq ?_
    unfold peelLB
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
    exact blockMat_D2_rank_eq m J s k K
  · exact localContact_finrank_ge_peelLB 1 m B J x r

end

end ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2
