/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 86..90 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank49
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_86_0 : block 530 525 231 1220 86 0 16 = 249153003 := by decide +kernel
private theorem b_86_1 : block 530 525 231 1220 86 16 32 = 232246952 := by decide +kernel
private theorem b_86_2 : block 530 525 231 1220 86 32 48 = 214252157 := by decide +kernel
private theorem b_86_3 : block 530 525 231 1220 86 48 64 = 195052139 := by decide +kernel
private theorem b_86_4 : block 530 525 231 1220 86 64 80 = 174008844 := by decide +kernel
private theorem b_86_5 : block 530 525 231 1220 86 80 96 = 146529952 := by decide +kernel
private theorem b_86_6 : block 530 525 231 1220 86 96 112 = 108736615 := by decide +kernel
private theorem b_86_7 : block 530 525 231 1220 86 112 128 = 58174681 := by decide +kernel
private theorem b_86_8 : block 530 525 231 1220 86 128 134 = 5752572 := by decide +kernel
private theorem row_86 : row 530 525 231 1220 86 = 1383906915 := by
  rw [row_eq_block 530 525 231 1220 86]
  have h0 : block 530 525 231 1220 86 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 86 0 16 = 249153003 := advance (by decide) h0 b_86_0
  have h2 : block 530 525 231 1220 86 0 32 = 481399955 := advance (by decide) h1 b_86_1
  have h3 : block 530 525 231 1220 86 0 48 = 695652112 := advance (by decide) h2 b_86_2
  have h4 : block 530 525 231 1220 86 0 64 = 890704251 := advance (by decide) h3 b_86_3
  have h5 : block 530 525 231 1220 86 0 80 = 1064713095 := advance (by decide) h4 b_86_4
  have h6 : block 530 525 231 1220 86 0 96 = 1211243047 := advance (by decide) h5 b_86_5
  have h7 : block 530 525 231 1220 86 0 112 = 1319979662 := advance (by decide) h6 b_86_6
  have h8 : block 530 525 231 1220 86 0 128 = 1378154343 := advance (by decide) h7 b_86_7
  have h9 : block 530 525 231 1220 86 0 134 = 1383906915 := advance (by decide) h8 b_86_8
  exact h9
private theorem b_87_0 : block 530 525 231 1220 87 0 16 = 248304983 := by decide +kernel
private theorem b_87_1 : block 530 525 231 1220 87 16 32 = 231167850 := by decide +kernel
private theorem b_87_2 : block 530 525 231 1220 87 32 48 = 212887359 := by decide +kernel
private theorem b_87_3 : block 530 525 231 1220 87 48 64 = 193347031 := by decide +kernel
private theorem b_87_4 : block 530 525 231 1220 87 64 80 = 171799725 := by decide +kernel
private theorem b_87_5 : block 530 525 231 1220 87 80 96 = 143460384 := by decide +kernel
private theorem b_87_6 : block 530 525 231 1220 87 96 112 = 104573415 := by decide +kernel
private theorem b_87_7 : block 530 525 231 1220 87 112 128 = 52688473 := by decide +kernel
private theorem b_87_8 : block 530 525 231 1220 87 128 133 = 3449651 := by decide +kernel
private theorem row_87 : row 530 525 231 1220 87 = 1361678871 := by
  rw [row_eq_block 530 525 231 1220 87]
  have h0 : block 530 525 231 1220 87 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 87 0 16 = 248304983 := advance (by decide) h0 b_87_0
  have h2 : block 530 525 231 1220 87 0 32 = 479472833 := advance (by decide) h1 b_87_1
  have h3 : block 530 525 231 1220 87 0 48 = 692360192 := advance (by decide) h2 b_87_2
  have h4 : block 530 525 231 1220 87 0 64 = 885707223 := advance (by decide) h3 b_87_3
  have h5 : block 530 525 231 1220 87 0 80 = 1057506948 := advance (by decide) h4 b_87_4
  have h6 : block 530 525 231 1220 87 0 96 = 1200967332 := advance (by decide) h5 b_87_5
  have h7 : block 530 525 231 1220 87 0 112 = 1305540747 := advance (by decide) h6 b_87_6
  have h8 : block 530 525 231 1220 87 0 128 = 1358229220 := advance (by decide) h7 b_87_7
  have h9 : block 530 525 231 1220 87 0 133 = 1361678871 := advance (by decide) h8 b_87_8
  exact h9
private theorem b_88_0 : block 530 525 231 1220 88 0 16 = 247443331 := by decide +kernel
private theorem b_88_1 : block 530 525 231 1220 88 16 32 = 230064876 := by decide +kernel
private theorem b_88_2 : block 530 525 231 1220 88 32 48 = 211488449 := by decide +kernel
private theorem b_88_3 : block 530 525 231 1220 88 48 64 = 191597571 := by decide +kernel
private theorem b_88_4 : block 530 525 231 1220 88 64 80 = 169525187 := by decide +kernel
private theorem b_88_5 : block 530 525 231 1220 88 80 96 = 140303712 := by decide +kernel
private theorem b_88_6 : block 530 525 231 1220 88 96 112 = 100302631 := by decide +kernel
private theorem b_88_7 : block 530 525 231 1220 88 112 128 = 47074201 := by decide +kernel
private theorem b_88_8 : block 530 525 231 1220 88 128 131 = 1668568 := by decide +kernel
private theorem row_88 : row 530 525 231 1220 88 = 1339468526 := by
  rw [row_eq_block 530 525 231 1220 88]
  have h0 : block 530 525 231 1220 88 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 88 0 16 = 247443331 := advance (by decide) h0 b_88_0
  have h2 : block 530 525 231 1220 88 0 32 = 477508207 := advance (by decide) h1 b_88_1
  have h3 : block 530 525 231 1220 88 0 48 = 688996656 := advance (by decide) h2 b_88_2
  have h4 : block 530 525 231 1220 88 0 64 = 880594227 := advance (by decide) h3 b_88_3
  have h5 : block 530 525 231 1220 88 0 80 = 1050119414 := advance (by decide) h4 b_88_4
  have h6 : block 530 525 231 1220 88 0 96 = 1190423126 := advance (by decide) h5 b_88_5
  have h7 : block 530 525 231 1220 88 0 112 = 1290725757 := advance (by decide) h6 b_88_6
  have h8 : block 530 525 231 1220 88 0 128 = 1337799958 := advance (by decide) h7 b_88_7
  have h9 : block 530 525 231 1220 88 0 131 = 1339468526 := advance (by decide) h8 b_88_8
  exact h9
private theorem b_89_0 : block 530 525 231 1220 89 0 16 = 246566703 := by decide +kernel
private theorem b_89_1 : block 530 525 231 1220 89 16 32 = 228936686 := by decide +kernel
private theorem b_89_2 : block 530 525 231 1220 89 32 48 = 210054083 := by decide +kernel
private theorem b_89_3 : block 530 525 231 1220 89 48 64 = 189802415 := by decide +kernel
private theorem b_89_4 : block 530 525 231 1220 89 64 80 = 167174504 := by decide +kernel
private theorem b_89_5 : block 530 525 231 1220 89 80 96 = 137046560 := by decide +kernel
private theorem b_89_6 : block 530 525 231 1220 89 96 112 = 95908839 := by decide +kernel
private theorem b_89_7 : block 530 525 231 1220 89 112 128 = 41314393 := by decide +kernel
private theorem b_89_8 : block 530 525 231 1220 89 128 130 = 560219 := by decide +kernel
private theorem row_89 : row 530 525 231 1220 89 = 1317364402 := by
  rw [row_eq_block 530 525 231 1220 89]
  have h0 : block 530 525 231 1220 89 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 89 0 16 = 246566703 := advance (by decide) h0 b_89_0
  have h2 : block 530 525 231 1220 89 0 32 = 475503389 := advance (by decide) h1 b_89_1
  have h3 : block 530 525 231 1220 89 0 48 = 685557472 := advance (by decide) h2 b_89_2
  have h4 : block 530 525 231 1220 89 0 64 = 875359887 := advance (by decide) h3 b_89_3
  have h5 : block 530 525 231 1220 89 0 80 = 1042534391 := advance (by decide) h4 b_89_4
  have h6 : block 530 525 231 1220 89 0 96 = 1179580951 := advance (by decide) h5 b_89_5
  have h7 : block 530 525 231 1220 89 0 112 = 1275489790 := advance (by decide) h6 b_89_6
  have h8 : block 530 525 231 1220 89 0 128 = 1316804183 := advance (by decide) h7 b_89_7
  have h9 : block 530 525 231 1220 89 0 130 = 1317364402 := advance (by decide) h8 b_89_8
  exact h9
private theorem b_90_0 : block 530 525 231 1220 90 0 16 = 245673755 := by decide +kernel
private theorem b_90_1 : block 530 525 231 1220 90 16 32 = 227781936 := by decide +kernel
private theorem b_90_2 : block 530 525 231 1220 90 32 48 = 208582917 := by decide +kernel
private theorem b_90_3 : block 530 525 231 1220 90 48 64 = 187960219 := by decide +kernel
private theorem b_90_4 : block 530 525 231 1220 90 64 80 = 164753881 := by decide +kernel
private theorem b_90_5 : block 530 525 231 1220 90 80 96 = 133698464 := by decide +kernel
private theorem b_90_6 : block 530 525 231 1220 90 96 112 = 91403623 := by decide +kernel
private theorem b_90_7 : block 530 525 231 1220 90 112 128 = 35422681 := by decide +kernel
private theorem row_90 : row 530 525 231 1220 90 = 1295277476 := by
  rw [row_eq_block 530 525 231 1220 90]
  have h0 : block 530 525 231 1220 90 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 90 0 16 = 245673755 := advance (by decide) h0 b_90_0
  have h2 : block 530 525 231 1220 90 0 32 = 473455691 := advance (by decide) h1 b_90_1
  have h3 : block 530 525 231 1220 90 0 48 = 682038608 := advance (by decide) h2 b_90_2
  have h4 : block 530 525 231 1220 90 0 64 = 869998827 := advance (by decide) h3 b_90_3
  have h5 : block 530 525 231 1220 90 0 80 = 1034752708 := advance (by decide) h4 b_90_4
  have h6 : block 530 525 231 1220 90 0 96 = 1168451172 := advance (by decide) h5 b_90_5
  have h7 : block 530 525 231 1220 90 0 112 = 1259854795 := advance (by decide) h6 b_90_6
  have h8 : block 530 525 231 1220 90 0 128 = 1295277476 := advance (by decide) h7 b_90_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (86 + r)) 5 = 6697696190 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 1 = 1383906915 := advanceRow h0 row_86
  have h2 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 2 = 2745585786 := advanceRow h1 row_87
  have h3 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 3 = 4085054312 := advanceRow h2 row_88
  have h4 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 4 = 5402418714 := advanceRow h3 row_89
  have h5 : sumTo (fun r => row 530 525 231 1220 (86 + r)) 5 = 6697696190 := advanceRow h4 row_90
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank49
