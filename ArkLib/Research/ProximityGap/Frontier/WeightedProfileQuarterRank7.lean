/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank6

/-! Kernel values of the local-rank slices 87 through 108 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank7
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_87 : row 87 = 736740563 := by decide +kernel
private theorem row_88 : row 88 = 716404820 := by decide +kernel
private theorem row_89 : row 89 = 696260502 := by decide +kernel
private theorem row_90 : row 90 = 676205668 := by decide +kernel
private theorem row_91 : row 91 = 656352612 := by decide +kernel
private theorem row_92 : row 92 = 636598577 := by decide +kernel
private theorem row_93 : row 93 = 617057285 := by decide +kernel
private theorem row_94 : row 94 = 597625145 := by decide +kernel
private theorem row_95 : row 95 = 578417325 := by decide +kernel
private theorem row_96 : row 96 = 559329382 := by decide +kernel
private theorem row_97 : row 97 = 540477948 := by decide +kernel
private theorem row_98 : row 98 = 521757710 := by decide +kernel
private theorem row_99 : row 99 = 503286782 := by decide +kernel
private theorem row_100 : row 100 = 484958963 := by decide +kernel
private theorem row_101 : row 101 = 466893867 := by decide +kernel
private theorem row_102 : row 102 = 448984387 := by decide +kernel
private theorem row_103 : row 103 = 431351655 := by decide +kernel
private theorem row_104 : row 104 = 413887640 := by decide +kernel
private theorem row_105 : row 105 = 396715010 := by decide +kernel
private theorem row_106 : row 106 = 379724792 := by decide +kernel
private theorem row_107 : row 107 = 363041208 := by decide +kernel
private theorem row_108 : row 108 = 346554325 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (87 + a)) 22 = 11768626166 := by
  have h0 : sumTo (fun a => row (87 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (87 + a)) 1 = 736740563 :=
    advance h0 row_87
  have h2 : sumTo (fun a => row (87 + a)) 2 = 1453145383 :=
    advance h1 row_88
  have h3 : sumTo (fun a => row (87 + a)) 3 = 2149405885 :=
    advance h2 row_89
  have h4 : sumTo (fun a => row (87 + a)) 4 = 2825611553 :=
    advance h3 row_90
  have h5 : sumTo (fun a => row (87 + a)) 5 = 3481964165 :=
    advance h4 row_91
  have h6 : sumTo (fun a => row (87 + a)) 6 = 4118562742 :=
    advance h5 row_92
  have h7 : sumTo (fun a => row (87 + a)) 7 = 4735620027 :=
    advance h6 row_93
  have h8 : sumTo (fun a => row (87 + a)) 8 = 5333245172 :=
    advance h7 row_94
  have h9 : sumTo (fun a => row (87 + a)) 9 = 5911662497 :=
    advance h8 row_95
  have h10 : sumTo (fun a => row (87 + a)) 10 = 6470991879 :=
    advance h9 row_96
  have h11 : sumTo (fun a => row (87 + a)) 11 = 7011469827 :=
    advance h10 row_97
  have h12 : sumTo (fun a => row (87 + a)) 12 = 7533227537 :=
    advance h11 row_98
  have h13 : sumTo (fun a => row (87 + a)) 13 = 8036514319 :=
    advance h12 row_99
  have h14 : sumTo (fun a => row (87 + a)) 14 = 8521473282 :=
    advance h13 row_100
  have h15 : sumTo (fun a => row (87 + a)) 15 = 8988367149 :=
    advance h14 row_101
  have h16 : sumTo (fun a => row (87 + a)) 16 = 9437351536 :=
    advance h15 row_102
  have h17 : sumTo (fun a => row (87 + a)) 17 = 9868703191 :=
    advance h16 row_103
  have h18 : sumTo (fun a => row (87 + a)) 18 = 10282590831 :=
    advance h17 row_104
  have h19 : sumTo (fun a => row (87 + a)) 19 = 10679305841 :=
    advance h18 row_105
  have h20 : sumTo (fun a => row (87 + a)) 20 = 11059030633 :=
    advance h19 row_106
  have h21 : sumTo (fun a => row (87 + a)) 21 = 11422071841 :=
    advance h20 row_107
  have h22 : sumTo (fun a => row (87 + a)) 22 = 11768626166 :=
    advance h21 row_108
  exact h22

#print axioms block
end ProximityGap.WeightedProfileQuarterRank7
