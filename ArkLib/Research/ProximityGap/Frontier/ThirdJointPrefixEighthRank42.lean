/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 60..62 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank42
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_60_0 : block 530 525 231 1220 60 0 16 = 270819635 := by decide +kernel
private theorem b_60_1 : block 530 525 231 1220 60 16 32 = 256327476 := by decide +kernel
private theorem b_60_2 : block 530 525 231 1220 60 32 48 = 242166537 := by decide +kernel
private theorem b_60_3 : block 530 525 231 1220 60 48 64 = 228220339 := by decide +kernel
private theorem b_60_4 : block 530 525 231 1220 60 64 80 = 214372596 := by decide +kernel
private theorem b_60_5 : block 530 525 231 1220 60 80 96 = 200374941 := by decide +kernel
private theorem b_60_6 : block 530 525 231 1220 60 96 112 = 183415975 := by decide +kernel
private theorem b_60_7 : block 530 525 231 1220 60 112 128 = 159695129 := by decide +kernel
private theorem b_60_8 : block 530 525 231 1220 60 128 144 = 126722784 := by decide +kernel
private theorem b_60_9 : block 530 525 231 1220 60 144 160 = 82052263 := by decide +kernel
private theorem b_60_10 : block 530 525 231 1220 60 160 172 = 23807143 := by decide +kernel
private theorem row_60 : row 530 525 231 1220 60 = 1987974818 := by
  rw [row_eq_block 530 525 231 1220 60]
  have h0 : block 530 525 231 1220 60 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 60 0 16 = 270819635 := advance (by decide) h0 b_60_0
  have h2 : block 530 525 231 1220 60 0 32 = 527147111 := advance (by decide) h1 b_60_1
  have h3 : block 530 525 231 1220 60 0 48 = 769313648 := advance (by decide) h2 b_60_2
  have h4 : block 530 525 231 1220 60 0 64 = 997533987 := advance (by decide) h3 b_60_3
  have h5 : block 530 525 231 1220 60 0 80 = 1211906583 := advance (by decide) h4 b_60_4
  have h6 : block 530 525 231 1220 60 0 96 = 1412281524 := advance (by decide) h5 b_60_5
  have h7 : block 530 525 231 1220 60 0 112 = 1595697499 := advance (by decide) h6 b_60_6
  have h8 : block 530 525 231 1220 60 0 128 = 1755392628 := advance (by decide) h7 b_60_7
  have h9 : block 530 525 231 1220 60 0 144 = 1882115412 := advance (by decide) h8 b_60_8
  have h10 : block 530 525 231 1220 60 0 160 = 1964167675 := advance (by decide) h9 b_60_9
  have h11 : block 530 525 231 1220 60 0 172 = 1987974818 := advance (by decide) h10 b_60_10
  exact h11
private theorem b_61_0 : block 530 525 231 1220 61 0 16 = 269854303 := by decide +kernel
private theorem b_61_1 : block 530 525 231 1220 61 16 32 = 255397302 := by decide +kernel
private theorem b_61_2 : block 530 525 231 1220 61 32 48 = 241216907 := by decide +kernel
private theorem b_61_3 : block 530 525 231 1220 61 48 64 = 227196639 := by decide +kernel
private theorem b_61_4 : block 530 525 231 1220 61 64 80 = 213220214 := by decide +kernel
private theorem b_61_5 : block 530 525 231 1220 61 80 96 = 198993357 := by decide +kernel
private theorem b_61_6 : block 530 525 231 1220 61 96 112 = 181508519 := by decide +kernel
private theorem b_61_7 : block 530 525 231 1220 61 112 128 = 157021721 := by decide +kernel
private theorem b_61_8 : block 530 525 231 1220 61 128 144 = 123054048 := by decide +kernel
private theorem b_61_9 : block 530 525 231 1220 61 144 160 = 77158823 := by decide +kernel
private theorem b_61_10 : block 530 525 231 1220 61 160 171 = 19053589 := by decide +kernel
private theorem row_61 : row 530 525 231 1220 61 = 1963675422 := by
  rw [row_eq_block 530 525 231 1220 61]
  have h0 : block 530 525 231 1220 61 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 61 0 16 = 269854303 := advance (by decide) h0 b_61_0
  have h2 : block 530 525 231 1220 61 0 32 = 525251605 := advance (by decide) h1 b_61_1
  have h3 : block 530 525 231 1220 61 0 48 = 766468512 := advance (by decide) h2 b_61_2
  have h4 : block 530 525 231 1220 61 0 64 = 993665151 := advance (by decide) h3 b_61_3
  have h5 : block 530 525 231 1220 61 0 80 = 1206885365 := advance (by decide) h4 b_61_4
  have h6 : block 530 525 231 1220 61 0 96 = 1405878722 := advance (by decide) h5 b_61_5
  have h7 : block 530 525 231 1220 61 0 112 = 1587387241 := advance (by decide) h6 b_61_6
  have h8 : block 530 525 231 1220 61 0 128 = 1744408962 := advance (by decide) h7 b_61_7
  have h9 : block 530 525 231 1220 61 0 144 = 1867463010 := advance (by decide) h8 b_61_8
  have h10 : block 530 525 231 1220 61 0 160 = 1944621833 := advance (by decide) h9 b_61_9
  have h11 : block 530 525 231 1220 61 0 171 = 1963675422 := advance (by decide) h10 b_61_10
  exact h11
private theorem b_62_0 : block 530 525 231 1220 62 0 16 = 268910283 := by decide +kernel
private theorem b_62_1 : block 530 525 231 1220 62 16 32 = 254478200 := by decide +kernel
private theorem b_62_2 : block 530 525 231 1220 62 32 48 = 240268109 := by decide +kernel
private theorem b_62_3 : block 530 525 231 1220 62 48 64 = 226163531 := by decide +kernel
private theorem b_62_4 : block 530 525 231 1220 62 64 80 = 212048184 := by decide +kernel
private theorem b_62_5 : block 530 525 231 1220 62 80 96 = 197575774 := by decide +kernel
private theorem b_62_6 : block 530 525 231 1220 62 96 112 = 179543143 := by decide +kernel
private theorem b_62_7 : block 530 525 231 1220 62 112 128 = 154269913 := by decide +kernel
private theorem b_62_8 : block 530 525 231 1220 62 128 144 = 119286432 := by decide +kernel
private theorem b_62_9 : block 530 525 231 1220 62 144 160 = 72146023 := by decide +kernel
private theorem b_62_10 : block 530 525 231 1220 62 160 170 = 14765789 := by decide +kernel
private theorem row_62 : row 530 525 231 1220 62 = 1939455381 := by
  rw [row_eq_block 530 525 231 1220 62]
  have h0 : block 530 525 231 1220 62 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 62 0 16 = 268910283 := advance (by decide) h0 b_62_0
  have h2 : block 530 525 231 1220 62 0 32 = 523388483 := advance (by decide) h1 b_62_1
  have h3 : block 530 525 231 1220 62 0 48 = 763656592 := advance (by decide) h2 b_62_2
  have h4 : block 530 525 231 1220 62 0 64 = 989820123 := advance (by decide) h3 b_62_3
  have h5 : block 530 525 231 1220 62 0 80 = 1201868307 := advance (by decide) h4 b_62_4
  have h6 : block 530 525 231 1220 62 0 96 = 1399444081 := advance (by decide) h5 b_62_5
  have h7 : block 530 525 231 1220 62 0 112 = 1578987224 := advance (by decide) h6 b_62_6
  have h8 : block 530 525 231 1220 62 0 128 = 1733257137 := advance (by decide) h7 b_62_7
  have h9 : block 530 525 231 1220 62 0 144 = 1852543569 := advance (by decide) h8 b_62_8
  have h10 : block 530 525 231 1220 62 0 160 = 1924689592 := advance (by decide) h9 b_62_9
  have h11 : block 530 525 231 1220 62 0 170 = 1939455381 := advance (by decide) h10 b_62_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (60 + r)) 3 = 5891105621 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (60 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (60 + r)) 1 = 1987974818 := advanceRow h0 row_60
  have h2 : sumTo (fun r => row 530 525 231 1220 (60 + r)) 2 = 3951650240 := advanceRow h1 row_61
  have h3 : sumTo (fun r => row 530 525 231 1220 (60 + r)) 3 = 5891105621 := advanceRow h2 row_62
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank42
