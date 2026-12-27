/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 77..80 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank47
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_77_0 : block 530 525 231 1220 77 0 16 = 256393503 := by decide +kernel
private theorem b_77_1 : block 530 525 231 1220 77 16 32 = 241106390 := by decide +kernel
private theorem b_77_2 : block 530 525 231 1220 77 32 48 = 225222059 := by decide +kernel
private theorem b_77_3 : block 530 525 231 1220 77 48 64 = 208624031 := by decide +kernel
private theorem b_77_4 : block 530 525 231 1220 77 64 80 = 191148830 := by decide +kernel
private theorem b_77_5 : block 530 525 231 1220 77 80 96 = 170287904 := by decide +kernel
private theorem b_77_6 : block 530 525 231 1220 77 96 112 = 141364455 := by decide +kernel
private theorem b_77_7 : block 530 525 231 1220 77 112 128 = 101736793 := by decide +kernel
private theorem b_77_8 : block 530 525 231 1220 77 128 144 = 48958240 := by decide +kernel
private theorem b_77_9 : block 530 525 231 1220 77 144 148 = 2218831 := by decide +kernel
private theorem row_77 : row 530 525 231 1220 77 = 1587061036 := by
  rw [row_eq_block 530 525 231 1220 77]
  have h0 : block 530 525 231 1220 77 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 77 0 16 = 256393503 := advance (by decide) h0 b_77_0
  have h2 : block 530 525 231 1220 77 0 32 = 497499893 := advance (by decide) h1 b_77_1
  have h3 : block 530 525 231 1220 77 0 48 = 722721952 := advance (by decide) h2 b_77_2
  have h4 : block 530 525 231 1220 77 0 64 = 931345983 := advance (by decide) h3 b_77_3
  have h5 : block 530 525 231 1220 77 0 80 = 1122494813 := advance (by decide) h4 b_77_4
  have h6 : block 530 525 231 1220 77 0 96 = 1292782717 := advance (by decide) h5 b_77_5
  have h7 : block 530 525 231 1220 77 0 112 = 1434147172 := advance (by decide) h6 b_77_6
  have h8 : block 530 525 231 1220 77 0 128 = 1535883965 := advance (by decide) h7 b_77_7
  have h9 : block 530 525 231 1220 77 0 144 = 1584842205 := advance (by decide) h8 b_77_8
  have h10 : block 530 525 231 1220 77 0 148 = 1587061036 := advance (by decide) h9 b_77_9
  exact h10
private theorem b_78_0 : block 530 525 231 1220 78 0 16 = 255607691 := by decide +kernel
private theorem b_78_1 : block 530 525 231 1220 78 16 32 = 240181656 := by decide +kernel
private theorem b_78_2 : block 530 525 231 1220 78 32 48 = 224103789 := by decide +kernel
private theorem b_78_3 : block 530 525 231 1220 78 48 64 = 207257611 := by decide +kernel
private theorem b_78_4 : block 530 525 231 1220 78 64 80 = 189459322 := by decide +kernel
private theorem b_78_5 : block 530 525 231 1220 78 80 96 = 167967392 := by decide +kernel
private theorem b_78_6 : block 530 525 231 1220 78 96 112 = 138144871 := by decide +kernel
private theorem b_78_7 : block 530 525 231 1220 78 112 128 = 97388761 := by decide +kernel
private theorem b_78_8 : block 530 525 231 1220 78 128 144 = 43252384 := by decide +kernel
private theorem b_78_9 : block 530 525 231 1220 78 144 146 = 838484 := by decide +kernel
private theorem row_78 : row 530 525 231 1220 78 = 1564201961 := by
  rw [row_eq_block 530 525 231 1220 78]
  have h0 : block 530 525 231 1220 78 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 78 0 16 = 255607691 := advance (by decide) h0 b_78_0
  have h2 : block 530 525 231 1220 78 0 32 = 495789347 := advance (by decide) h1 b_78_1
  have h3 : block 530 525 231 1220 78 0 48 = 719893136 := advance (by decide) h2 b_78_2
  have h4 : block 530 525 231 1220 78 0 64 = 927150747 := advance (by decide) h3 b_78_3
  have h5 : block 530 525 231 1220 78 0 80 = 1116610069 := advance (by decide) h4 b_78_4
  have h6 : block 530 525 231 1220 78 0 96 = 1284577461 := advance (by decide) h5 b_78_5
  have h7 : block 530 525 231 1220 78 0 112 = 1422722332 := advance (by decide) h6 b_78_6
  have h8 : block 530 525 231 1220 78 0 128 = 1520111093 := advance (by decide) h7 b_78_7
  have h9 : block 530 525 231 1220 78 0 144 = 1563363477 := advance (by decide) h8 b_78_8
  have h10 : block 530 525 231 1220 78 0 146 = 1564201961 := advance (by decide) h9 b_78_9
  exact h10
private theorem b_79_0 : block 530 525 231 1220 79 0 16 = 254820343 := by decide +kernel
private theorem b_79_1 : block 530 525 231 1220 79 16 32 = 239245146 := by decide +kernel
private theorem b_79_2 : block 530 525 231 1220 79 32 48 = 222963503 := by decide +kernel
private theorem b_79_3 : block 530 525 231 1220 79 48 64 = 205858935 := by decide +kernel
private theorem b_79_4 : block 530 525 231 1220 79 64 80 = 187719769 := by decide +kernel
private theorem b_79_5 : block 530 525 231 1220 79 80 96 = 165567520 := by decide +kernel
private theorem b_79_6 : block 530 525 231 1220 79 96 112 = 134823399 := by decide +kernel
private theorem b_79_7 : block 530 525 231 1220 79 112 128 = 92916313 := by decide +kernel
private theorem b_79_8 : block 530 525 231 1220 79 128 144 = 37399584 := by decide +kernel
private theorem b_79_9 : block 530 525 231 1220 79 144 145 = 140715 := by decide +kernel
private theorem row_79 : row 530 525 231 1220 79 = 1541455227 := by
  rw [row_eq_block 530 525 231 1220 79]
  have h0 : block 530 525 231 1220 79 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 79 0 16 = 254820343 := advance (by decide) h0 b_79_0
  have h2 : block 530 525 231 1220 79 0 32 = 494065489 := advance (by decide) h1 b_79_1
  have h3 : block 530 525 231 1220 79 0 48 = 717028992 := advance (by decide) h2 b_79_2
  have h4 : block 530 525 231 1220 79 0 64 = 922887927 := advance (by decide) h3 b_79_3
  have h5 : block 530 525 231 1220 79 0 80 = 1110607696 := advance (by decide) h4 b_79_4
  have h6 : block 530 525 231 1220 79 0 96 = 1276175216 := advance (by decide) h5 b_79_5
  have h7 : block 530 525 231 1220 79 0 112 = 1410998615 := advance (by decide) h6 b_79_6
  have h8 : block 530 525 231 1220 79 0 128 = 1503914928 := advance (by decide) h7 b_79_7
  have h9 : block 530 525 231 1220 79 0 144 = 1541314512 := advance (by decide) h8 b_79_8
  have h10 : block 530 525 231 1220 79 0 145 = 1541455227 := advance (by decide) h9 b_79_9
  exact h10
private theorem b_80_0 : block 530 525 231 1220 80 0 16 = 254030115 := by decide +kernel
private theorem b_80_1 : block 530 525 231 1220 80 16 32 = 238295516 := by decide +kernel
private theorem b_80_2 : block 530 525 231 1220 80 32 48 = 221799857 := by decide +kernel
private theorem b_80_3 : block 530 525 231 1220 80 48 64 = 204426659 := by decide +kernel
private theorem b_80_4 : block 530 525 231 1220 80 64 80 = 185931621 := by decide +kernel
private theorem b_80_5 : block 530 525 231 1220 80 80 96 = 163095904 := by decide +kernel
private theorem b_80_6 : block 530 525 231 1220 80 96 112 = 131409703 := by decide +kernel
private theorem b_80_7 : block 530 525 231 1220 80 112 128 = 88331161 := by decide +kernel
private theorem b_80_8 : block 530 525 231 1220 80 128 143 = 31413600 := by decide +kernel
private theorem row_80 : row 530 525 231 1220 80 = 1518734136 := by
  rw [row_eq_block 530 525 231 1220 80]
  have h0 : block 530 525 231 1220 80 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 80 0 16 = 254030115 := advance (by decide) h0 b_80_0
  have h2 : block 530 525 231 1220 80 0 32 = 492325631 := advance (by decide) h1 b_80_1
  have h3 : block 530 525 231 1220 80 0 48 = 714125488 := advance (by decide) h2 b_80_2
  have h4 : block 530 525 231 1220 80 0 64 = 918552147 := advance (by decide) h3 b_80_3
  have h5 : block 530 525 231 1220 80 0 80 = 1104483768 := advance (by decide) h4 b_80_4
  have h6 : block 530 525 231 1220 80 0 96 = 1267579672 := advance (by decide) h5 b_80_5
  have h7 : block 530 525 231 1220 80 0 112 = 1398989375 := advance (by decide) h6 b_80_6
  have h8 : block 530 525 231 1220 80 0 128 = 1487320536 := advance (by decide) h7 b_80_7
  have h9 : block 530 525 231 1220 80 0 143 = 1518734136 := advance (by decide) h8 b_80_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (77 + r)) 4 = 6211452360 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (77 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (77 + r)) 1 = 1587061036 := advanceRow h0 row_77
  have h2 : sumTo (fun r => row 530 525 231 1220 (77 + r)) 2 = 3151262997 := advanceRow h1 row_78
  have h3 : sumTo (fun r => row 530 525 231 1220 (77 + r)) 3 = 4692718224 := advanceRow h2 row_79
  have h4 : sumTo (fun r => row 530 525 231 1220 (77 + r)) 4 = 6211452360 := advanceRow h3 row_80
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank47
