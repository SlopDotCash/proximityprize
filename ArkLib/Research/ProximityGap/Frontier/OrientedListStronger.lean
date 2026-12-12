/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/

import ArkLib.Research.ProximityGap.Frontier.OrientedTransfer
import ArkLib.Research.ProximityGap.Frontier.SiblingCensusStronger

/-! # Half-rate list ceilings at the three field cutoffs -/

namespace ProximityGap.DoubleRoot.Stronger

open Code CoreDefinitions ProximityPrize SiblingScore.Stronger
open scoped NNReal ENNReal

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

variable {F I : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype I]

theorem full_ceiling (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287996 := by
  refine first_failure fullTax fullMask D (m := 2097152) (K := 807012) (by decide) hn ?_ ?_ width
  · rw [full_counts.1]
    have hb : Fintype.card F / 2 ^ 128 < 2 ^ 128 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
    exact (Nat.mul_lt_mul_of_pos_left hb (by decide : 0 < 256)).trans_le (by decide)
  · rw [full_counts.2]

#print axioms full_ceiling

theorem half_ceiling (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F < 2 ^ 255)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287975 := by
  refine first_failure halfTax halfMask D (m := 2097152) (K := 161316) (by decide) hn ?_ ?_ width
  · rw [half_counts.1]
    have hb : Fintype.card F / 2 ^ 128 < 2 ^ 127 :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mpr field
    exact (Nat.mul_lt_mul_of_pos_left hb (by decide : 0 < 256)).trans_le (by decide)
  · rw [half_counts.2]

#print axioms half_ceiling

theorem bls_ceiling (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 2 ^ 30) (field : Fintype.card F ≤ BlsScalarSubgroup.P)
    (width : ℕ) [NeZero width] :
    ∃ e : Fin (Fintype.card I + 1),
      RankReview.listAnswer D (prizeThreshold : ℝ≥0)
        (prizeDimension (ι := I) 0) width = some e ∧ e.val ≤ 524287964 := by
  refine first_failure blsTax blsMask D (m := 2097152) (K := 113292) (by decide) hn ?_ ?_ width
  · rw [bls_counts.1]
    exact (Nat.mul_le_mul_left 256 (Nat.div_le_div_right (c := 2 ^ 128) field)).trans_lt
      (by decide)
  · rw [bls_counts.2]

#print axioms bls_ceiling

end ProximityGap.DoubleRoot.Stronger
