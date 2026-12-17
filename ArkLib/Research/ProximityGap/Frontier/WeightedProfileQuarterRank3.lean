/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank2

/-! Kernel values of the local-rank slices 24 through 34 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_24 : row 24 = 2192755780 := by decide +kernel
private theorem row_25 : row 25 = 2166899430 := by decide +kernel
private theorem row_26 : row 26 = 2141141012 := by decide +kernel
private theorem row_27 : row 27 = 2115556628 := by decide +kernel
private theorem row_28 : row 28 = 2090060705 := by decide +kernel
private theorem row_29 : row 29 = 2064730197 := by decide +kernel
private theorem row_30 : row 30 = 2039479273 := by decide +kernel
private theorem row_31 : row 31 = 2014385757 := by decide +kernel
private theorem row_32 : row 32 = 1989363542 := by decide +kernel
private theorem row_33 : row 33 = 1964491340 := by decide +kernel
private theorem row_34 : row 34 = 1939682750 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (24 + a)) 11 = 22718546414 := by
  have h0 : sumTo (fun a => row (24 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (24 + a)) 1 = 2192755780 :=
    advance h0 row_24
  have h2 : sumTo (fun a => row (24 + a)) 2 = 4359655210 :=
    advance h1 row_25
  have h3 : sumTo (fun a => row (24 + a)) 3 = 6500796222 :=
    advance h2 row_26
  have h4 : sumTo (fun a => row (24 + a)) 4 = 8616352850 :=
    advance h3 row_27
  have h5 : sumTo (fun a => row (24 + a)) 5 = 10706413555 :=
    advance h4 row_28
  have h6 : sumTo (fun a => row (24 + a)) 6 = 12771143752 :=
    advance h5 row_29
  have h7 : sumTo (fun a => row (24 + a)) 7 = 14810623025 :=
    advance h6 row_30
  have h8 : sumTo (fun a => row (24 + a)) 8 = 16825008782 :=
    advance h7 row_31
  have h9 : sumTo (fun a => row (24 + a)) 9 = 18814372324 :=
    advance h8 row_32
  have h10 : sumTo (fun a => row (24 + a)) 10 = 20778863664 :=
    advance h9 row_33
  have h11 : sumTo (fun a => row (24 + a)) 11 = 22718546414 :=
    advance h10 row_34
  exact h11

#print axioms block
end ProximityGap.WeightedProfileQuarterRank3
