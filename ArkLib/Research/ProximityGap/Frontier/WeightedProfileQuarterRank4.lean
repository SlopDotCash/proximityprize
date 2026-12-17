/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank3

/-! Kernel values of the local-rank slices 35 through 47 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_35 : row 35 = 1915017390 := by decide +kernel
private theorem row_36 : row 36 = 1890408547 := by decide +kernel
private theorem row_37 : row 37 = 1865936763 := by decide +kernel
private theorem row_38 : row 38 = 1841514995 := by decide +kernel
private theorem row_39 : row 39 = 1817224727 := by decide +kernel
private theorem row_40 : row 40 = 1792978568 := by decide +kernel
private theorem row_41 : row 41 = 1768858962 := by decide +kernel
private theorem row_42 : row 42 = 1744778152 := by decide +kernel
private theorem row_43 : row 43 = 1720819560 := by decide +kernel
private theorem row_44 : row 44 = 1696895045 := by decide +kernel
private theorem row_45 : row 45 = 1673089025 := by decide +kernel
private theorem row_46 : row 46 = 1649312957 := by decide +kernel
private theorem row_47 : row 47 = 1625652273 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (35 + a)) 13 = 23002486964 := by
  have h0 : sumTo (fun a => row (35 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (35 + a)) 1 = 1915017390 :=
    advance h0 row_35
  have h2 : sumTo (fun a => row (35 + a)) 2 = 3805425937 :=
    advance h1 row_36
  have h3 : sumTo (fun a => row (35 + a)) 3 = 5671362700 :=
    advance h2 row_37
  have h4 : sumTo (fun a => row (35 + a)) 4 = 7512877695 :=
    advance h3 row_38
  have h5 : sumTo (fun a => row (35 + a)) 5 = 9330102422 :=
    advance h4 row_39
  have h6 : sumTo (fun a => row (35 + a)) 6 = 11123080990 :=
    advance h5 row_40
  have h7 : sumTo (fun a => row (35 + a)) 7 = 12891939952 :=
    advance h6 row_41
  have h8 : sumTo (fun a => row (35 + a)) 8 = 14636718104 :=
    advance h7 row_42
  have h9 : sumTo (fun a => row (35 + a)) 9 = 16357537664 :=
    advance h8 row_43
  have h10 : sumTo (fun a => row (35 + a)) 10 = 18054432709 :=
    advance h9 row_44
  have h11 : sumTo (fun a => row (35 + a)) 11 = 19727521734 :=
    advance h10 row_45
  have h12 : sumTo (fun a => row (35 + a)) 12 = 21376834691 :=
    advance h11 row_46
  have h13 : sumTo (fun a => row (35 + a)) 13 = 23002486964 :=
    advance h12 row_47
  exact h13

#print axioms block
end ProximityGap.WeightedProfileQuarterRank4
