/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Exact local-rank slices 0 through 19, split to limit memory use.
The rank is an upper bound supplied by triangular contact, not an exact-rank claim. -/
set_option autoImplicit false
namespace ProximityGap.WideSixteenthRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 190 (594 + 1 - a - j - i) (TriangularThree.allowance 228 i j a))
    (228 + 1 - 3 * a - 2 * j)) ((228 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 87697968 := by decide +kernel
private theorem row_1 : row 1 = 85784568 := by decide +kernel
private theorem row_2 : row 2 = 83896512 := by decide +kernel
private theorem row_3 : row 3 = 82024584 := by decide +kernel
private theorem row_4 : row 4 = 80178000 := by decide +kernel
private theorem row_5 : row 5 = 78347544 := by decide +kernel
private theorem row_6 : row 6 = 76542432 := by decide +kernel
private theorem row_7 : row 7 = 74753448 := by decide +kernel
private theorem row_8 : row 8 = 72989808 := by decide +kernel
private theorem row_9 : row 9 = 71242296 := by decide +kernel
private theorem row_10 : row 10 = 69520128 := by decide +kernel
private theorem row_11 : row 11 = 67814088 := by decide +kernel
private theorem row_12 : row 12 = 66133392 := by decide +kernel
private theorem row_13 : row 13 = 64468824 := by decide +kernel
private theorem row_14 : row 14 = 62829606 := by decide +kernel
private theorem row_15 : row 15 = 61206570 := by decide +kernel
private theorem row_16 : row 16 = 59609052 := by decide +kernel
private theorem row_17 : row 17 = 58027989 := by decide +kernel
private theorem row_18 : row 18 = 56472864 := by decide +kernel
private theorem row_19 : row 19 = 54934701 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
/-- Kernel-checked sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (0 + a)) 20 = 1414474374 := by
  norm_num only [sumTo,
    row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19]

#print axioms block
end ProximityGap.WideSixteenthRank0
