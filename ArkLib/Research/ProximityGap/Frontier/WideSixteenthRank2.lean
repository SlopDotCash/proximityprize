/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Exact local-rank slices 40 through 59; splitting bounds verifier memory.
The rank is an upper bound supplied by triangular contact, not an exact-rank claim. -/
set_option autoImplicit false
namespace ProximityGap.WideSixteenthRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 190 (594 + 1 - a - j - i) (TriangularThree.allowance 228 i j a))
    (228 + 1 - 3 * a - 2 * j)) ((228 - 3 * a) / 2 + 1)

private theorem row_40 : row 40 = 28064737 := by decide +kernel
private theorem row_41 : row 41 = 26981541 := by decide +kernel
private theorem row_42 : row 42 = 25913208 := by decide +kernel
private theorem row_43 : row 43 = 24848101 := by decide +kernel
private theorem row_44 : row 44 = 23797041 := by decide +kernel
private theorem row_45 : row 45 = 22748424 := by decide +kernel
private theorem row_46 : row 46 = 21713650 := by decide +kernel
private theorem row_47 : row 47 = 20681130 := by decide +kernel
private theorem row_48 : row 48 = 19662861 := by decide +kernel
private theorem row_49 : row 49 = 18647251 := by decide +kernel
private theorem row_50 : row 50 = 17646912 := by decide +kernel
private theorem row_51 : row 51 = 16650231 := by decide +kernel
private theorem row_52 : row 52 = 15670453 := by decide +kernel
private theorem row_53 : row 53 = 14695926 := by decide +kernel
private theorem row_54 : row 54 = 13740546 := by decide +kernel
private theorem row_55 : row 55 = 12792604 := by decide +kernel
private theorem row_56 : row 56 = 11866665 := by decide +kernel
private theorem row_57 : row 57 = 10950945 := by decide +kernel
private theorem row_58 : row 58 = 10060696 := by decide +kernel
private theorem row_59 : row 59 = 9184041 := by decide +kernel

set_option maxHeartbeats 10000000 in
-- Reduce the production-sized coefficient or rank sums in the kernel.
/-- Kernel-checked sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (40 + a)) 20 = 366316963 := by
  norm_num only [sumTo,
    row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48, row_49,
    row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59]

#print axioms block
end ProximityGap.WideSixteenthRank2
