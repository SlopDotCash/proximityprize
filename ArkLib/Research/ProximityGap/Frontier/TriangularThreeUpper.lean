/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeList
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeLarge

/-! # List bounds in the upper half of the sponsor field range -/

set_option autoImplicit false
namespace ProximityGap.TriangularThree
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial Finset
open PartitionOriginCertificate ThirdOrderOriginBlocks SecondOrderBlockCounts
open ThirdOrderAllWidthLists TieredSeparantLists CappedPartitionSupport ThirdOrderCappedLists

noncomputable section

/-- All four upper-range profiles certify the budget `2^127`. -/
theorem upper_sound (i : Fin 4) : OutputSound (upper i) (2^127) := by

  obtain ⟨hb, hs, hn, hl⟩ := upper_costs i
  refine ⟨?_, ?_, ?_, ?_, ?_, hb, hs, hn, hl⟩ <;> fin_cases i <;> decide

/-- Stronger interpolation thresholds in the upper half of the field range. -/
theorem upper_production {p : ℕ} [Fact p.Prime] (hp : 2^255 ≤ p) (i : Fin 4)
    (dom : Fin (2^30) ↪ ZMod p) (width : ℕ) :
    let c := upper i
    Code.Lambda (Code.interleavedCodeSet (κ := Fin width)
      (code dom c.k : Set (Fin (2^30) → ZMod p))) (1-(c.A:ℝ)/2^30) ≤ ((p/2^128:ℕ):ℕ∞) := by
  apply ((upper_sound i).all_width dom width).trans
  exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0<2^128)).mpr
    ((by decide : 2^127*2^128 ≤ 2^255).trans hp)

/-- The upper error counts and message dimensions of the four upper-range profiles. -/
theorem upper_errors (i : Fin 4) :
    2^30 - (upper i).A = ![344919093, 591345956, 754031693, 860784864] i ∧
      (upper i).k * ![2, 4, 8, 16] i = 2^30 := by
  fin_cases i <;> decide

#print axioms upper_production
#print axioms upper_errors

end
end ProximityGap.TriangularThree
