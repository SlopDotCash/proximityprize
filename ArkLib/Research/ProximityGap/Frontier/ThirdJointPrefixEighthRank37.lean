/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 48..49 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank37
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_48_0 : block 530 525 231 1220 48 0 16 = 284555171 := by decide +kernel
private theorem b_48_1 : block 530 525 231 1220 48 16 32 = 268842396 := by decide +kernel
private theorem b_48_2 : block 530 525 231 1220 48 32 48 = 254116209 := by decide +kernel
private theorem b_48_3 : block 530 525 231 1220 48 48 64 = 240260131 := by decide +kernel
private theorem b_48_4 : block 530 525 231 1220 48 64 80 = 227157852 := by decide +kernel
private theorem b_48_5 : block 530 525 231 1220 48 80 96 = 214788669 := by decide +kernel
private theorem b_48_6 : block 530 525 231 1220 48 96 112 = 202439975 := by decide +kernel
private theorem b_48_7 : block 530 525 231 1220 48 112 128 = 186313113 := by decide +kernel
private theorem b_48_8 : block 530 525 231 1220 48 128 144 = 163687264 := by decide +kernel
private theorem b_48_9 : block 530 525 231 1220 48 144 160 = 132115751 := by decide +kernel
private theorem b_48_10 : block 530 525 231 1220 48 160 176 = 89151837 := by decide +kernel
private theorem b_48_11 : block 530 525 231 1220 48 176 184 = 24234068 := by decide +kernel
private theorem row_48 : row 530 525 231 1220 48 = 2287662436 := by
  rw [row_eq_block 530 525 231 1220 48]
  have h0 : block 530 525 231 1220 48 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 48 0 16 = 284555171 := advance (by decide) h0 b_48_0
  have h2 : block 530 525 231 1220 48 0 32 = 553397567 := advance (by decide) h1 b_48_1
  have h3 : block 530 525 231 1220 48 0 48 = 807513776 := advance (by decide) h2 b_48_2
  have h4 : block 530 525 231 1220 48 0 64 = 1047773907 := advance (by decide) h3 b_48_3
  have h5 : block 530 525 231 1220 48 0 80 = 1274931759 := advance (by decide) h4 b_48_4
  have h6 : block 530 525 231 1220 48 0 96 = 1489720428 := advance (by decide) h5 b_48_5
  have h7 : block 530 525 231 1220 48 0 112 = 1692160403 := advance (by decide) h6 b_48_6
  have h8 : block 530 525 231 1220 48 0 128 = 1878473516 := advance (by decide) h7 b_48_7
  have h9 : block 530 525 231 1220 48 0 144 = 2042160780 := advance (by decide) h8 b_48_8
  have h10 : block 530 525 231 1220 48 0 160 = 2174276531 := advance (by decide) h9 b_48_9
  have h11 : block 530 525 231 1220 48 0 176 = 2263428368 := advance (by decide) h10 b_48_10
  have h12 : block 530 525 231 1220 48 0 184 = 2287662436 := advance (by decide) h11 b_48_11
  exact h12
private theorem b_49_0 : block 530 525 231 1220 49 0 16 = 283229263 := by decide +kernel
private theorem b_49_1 : block 530 525 231 1220 49 16 32 = 267674526 := by decide +kernel
private theorem b_49_2 : block 530 525 231 1220 49 32 48 = 253051763 := by decide +kernel
private theorem b_49_3 : block 530 525 231 1220 49 48 64 = 239244495 := by decide +kernel
private theorem b_49_4 : block 530 525 231 1220 49 64 80 = 226136414 := by decide +kernel
private theorem b_49_5 : block 530 525 231 1220 49 80 96 = 213702651 := by decide +kernel
private theorem b_49_6 : block 530 525 231 1220 49 96 112 = 201087783 := by decide +kernel
private theorem b_49_7 : block 530 525 231 1220 49 112 128 = 184440729 := by decide +kernel
private theorem b_49_8 : block 530 525 231 1220 49 128 144 = 161065312 := by decide +kernel
private theorem b_49_9 : block 530 525 231 1220 49 144 160 = 128514855 := by decide +kernel
private theorem b_49_10 : block 530 525 231 1220 49 160 176 = 84342621 := by decide +kernel
private theorem b_49_11 : block 530 525 231 1220 49 176 183 = 19502392 := by decide +kernel
private theorem row_49 : row 530 525 231 1220 49 = 2261992804 := by
  rw [row_eq_block 530 525 231 1220 49]
  have h0 : block 530 525 231 1220 49 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 49 0 16 = 283229263 := advance (by decide) h0 b_49_0
  have h2 : block 530 525 231 1220 49 0 32 = 550903789 := advance (by decide) h1 b_49_1
  have h3 : block 530 525 231 1220 49 0 48 = 803955552 := advance (by decide) h2 b_49_2
  have h4 : block 530 525 231 1220 49 0 64 = 1043200047 := advance (by decide) h3 b_49_3
  have h5 : block 530 525 231 1220 49 0 80 = 1269336461 := advance (by decide) h4 b_49_4
  have h6 : block 530 525 231 1220 49 0 96 = 1483039112 := advance (by decide) h5 b_49_5
  have h7 : block 530 525 231 1220 49 0 112 = 1684126895 := advance (by decide) h6 b_49_6
  have h8 : block 530 525 231 1220 49 0 128 = 1868567624 := advance (by decide) h7 b_49_7
  have h9 : block 530 525 231 1220 49 0 144 = 2029632936 := advance (by decide) h8 b_49_8
  have h10 : block 530 525 231 1220 49 0 160 = 2158147791 := advance (by decide) h9 b_49_9
  have h11 : block 530 525 231 1220 49 0 176 = 2242490412 := advance (by decide) h10 b_49_10
  have h12 : block 530 525 231 1220 49 0 183 = 2261992804 := advance (by decide) h11 b_49_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (48 + r)) 2 = 4549655240 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (48 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (48 + r)) 1 = 2287662436 := advanceRow h0 row_48
  have h2 : sumTo (fun r => row 530 525 231 1220 (48 + r)) 2 = 4549655240 := advanceRow h1 row_49
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank37
