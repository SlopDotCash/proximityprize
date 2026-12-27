/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 54..56 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank40
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_54_0 : block 530 525 231 1220 54 0 16 = 277134443 := by decide +kernel
private theorem b_54_1 : block 530 525 231 1220 54 16 32 = 262216296 := by decide +kernel
private theorem b_54_2 : block 530 525 231 1220 54 32 48 = 247957053 := by decide +kernel
private theorem b_54_3 : block 530 525 231 1220 54 48 64 = 234240235 := by decide +kernel
private theorem b_54_4 : block 530 525 231 1220 54 64 80 = 220949544 := by decide +kernel
private theorem b_54_5 : block 530 525 231 1220 54 80 96 = 208008846 := by decide +kernel
private theorem b_54_6 : block 530 525 231 1220 54 96 112 = 193744743 := by decide +kernel
private theorem b_54_7 : block 530 525 231 1220 54 112 128 = 174189529 := by decide +kernel
private theorem b_54_8 : block 530 525 231 1220 54 128 144 = 146759072 := by decide +kernel
private theorem b_54_9 : block 530 525 231 1220 54 144 160 = 109006695 := by decide +kernel
private theorem b_54_10 : block 530 525 231 1220 54 160 176 = 58485661 := by decide +kernel
private theorem b_54_11 : block 530 525 231 1220 54 176 178 = 3027212 := by decide +kernel
private theorem row_54 : row 530 525 231 1220 54 = 2135719329 := by
  rw [row_eq_block 530 525 231 1220 54]
  have h0 : block 530 525 231 1220 54 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 54 0 16 = 277134443 := advance (by decide) h0 b_54_0
  have h2 : block 530 525 231 1220 54 0 32 = 539350739 := advance (by decide) h1 b_54_1
  have h3 : block 530 525 231 1220 54 0 48 = 787307792 := advance (by decide) h2 b_54_2
  have h4 : block 530 525 231 1220 54 0 64 = 1021548027 := advance (by decide) h3 b_54_3
  have h5 : block 530 525 231 1220 54 0 80 = 1242497571 := advance (by decide) h4 b_54_4
  have h6 : block 530 525 231 1220 54 0 96 = 1450506417 := advance (by decide) h5 b_54_5
  have h7 : block 530 525 231 1220 54 0 112 = 1644251160 := advance (by decide) h6 b_54_6
  have h8 : block 530 525 231 1220 54 0 128 = 1818440689 := advance (by decide) h7 b_54_7
  have h9 : block 530 525 231 1220 54 0 144 = 1965199761 := advance (by decide) h8 b_54_8
  have h10 : block 530 525 231 1220 54 0 160 = 2074206456 := advance (by decide) h9 b_54_9
  have h11 : block 530 525 231 1220 54 0 176 = 2132692117 := advance (by decide) h10 b_54_10
  have h12 : block 530 525 231 1220 54 0 178 = 2135719329 := advance (by decide) h11 b_54_11
  exact h12
private theorem b_55_0 : block 530 525 231 1220 55 0 16 = 276013015 := by decide +kernel
private theorem b_55_1 : block 530 525 231 1220 55 16 32 = 261191466 := by decide +kernel
private theorem b_55_2 : block 530 525 231 1220 55 32 48 = 246974207 := by decide +kernel
private theorem b_55_3 : block 530 525 231 1220 55 48 64 = 233244759 := by decide +kernel
private theorem b_55_4 : block 530 525 231 1220 55 64 80 = 219886826 := by decide +kernel
private theorem b_55_5 : block 530 525 231 1220 55 80 96 = 206805771 := by decide +kernel
private theorem b_55_6 : block 530 525 231 1220 55 96 112 = 192147175 := by decide +kernel
private theorem b_55_7 : block 530 525 231 1220 55 112 128 = 171948889 := by decide +kernel
private theorem b_55_8 : block 530 525 231 1220 55 128 144 = 143645984 := by decide +kernel
private theorem b_55_9 : block 530 525 231 1220 55 144 160 = 104791783 := by decide +kernel
private theorem b_55_10 : block 530 525 231 1220 55 160 176 = 52939549 := by decide +kernel
private theorem b_55_11 : block 530 525 231 1220 55 176 177 = 1247559 := by decide +kernel
private theorem row_55 : row 530 525 231 1220 55 = 2110836983 := by
  rw [row_eq_block 530 525 231 1220 55]
  have h0 : block 530 525 231 1220 55 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 55 0 16 = 276013015 := advance (by decide) h0 b_55_0
  have h2 : block 530 525 231 1220 55 0 32 = 537204481 := advance (by decide) h1 b_55_1
  have h3 : block 530 525 231 1220 55 0 48 = 784178688 := advance (by decide) h2 b_55_2
  have h4 : block 530 525 231 1220 55 0 64 = 1017423447 := advance (by decide) h3 b_55_3
  have h5 : block 530 525 231 1220 55 0 80 = 1237310273 := advance (by decide) h4 b_55_4
  have h6 : block 530 525 231 1220 55 0 96 = 1444116044 := advance (by decide) h5 b_55_5
  have h7 : block 530 525 231 1220 55 0 112 = 1636263219 := advance (by decide) h6 b_55_6
  have h8 : block 530 525 231 1220 55 0 128 = 1808212108 := advance (by decide) h7 b_55_7
  have h9 : block 530 525 231 1220 55 0 144 = 1951858092 := advance (by decide) h8 b_55_8
  have h10 : block 530 525 231 1220 55 0 160 = 2056649875 := advance (by decide) h9 b_55_9
  have h11 : block 530 525 231 1220 55 0 176 = 2109589424 := advance (by decide) h10 b_55_10
  have h12 : block 530 525 231 1220 55 0 177 = 2110836983 := advance (by decide) h11 b_55_11
  exact h12
private theorem b_56_0 : block 530 525 231 1220 56 0 16 = 274920963 := by decide +kernel
private theorem b_56_1 : block 530 525 231 1220 56 16 32 = 260185772 := by decide +kernel
private theorem b_56_2 : block 530 525 231 1220 56 32 48 = 246000257 := by decide +kernel
private theorem b_56_3 : block 530 525 231 1220 56 48 64 = 232247939 := by decide +kernel
private theorem b_56_4 : block 530 525 231 1220 56 64 80 = 218812524 := by decide +kernel
private theorem b_56_5 : block 530 525 231 1220 56 80 96 = 205577317 := by decide +kernel
private theorem b_56_6 : block 530 525 231 1220 56 96 112 = 190502439 := by decide +kernel
private theorem b_56_7 : block 530 525 231 1220 56 112 128 = 169640601 := by decide +kernel
private theorem b_56_8 : block 530 525 231 1220 56 128 144 = 140444768 := by decide +kernel
private theorem b_56_9 : block 530 525 231 1220 56 144 160 = 100468263 := by decide +kernel
private theorem b_56_10 : block 530 525 231 1220 56 160 176 = 47264349 := by decide +kernel
private theorem row_56 : row 530 525 231 1220 56 = 2086065192 := by
  rw [row_eq_block 530 525 231 1220 56]
  have h0 : block 530 525 231 1220 56 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 56 0 16 = 274920963 := advance (by decide) h0 b_56_0
  have h2 : block 530 525 231 1220 56 0 32 = 535106735 := advance (by decide) h1 b_56_1
  have h3 : block 530 525 231 1220 56 0 48 = 781106992 := advance (by decide) h2 b_56_2
  have h4 : block 530 525 231 1220 56 0 64 = 1013354931 := advance (by decide) h3 b_56_3
  have h5 : block 530 525 231 1220 56 0 80 = 1232167455 := advance (by decide) h4 b_56_4
  have h6 : block 530 525 231 1220 56 0 96 = 1437744772 := advance (by decide) h5 b_56_5
  have h7 : block 530 525 231 1220 56 0 112 = 1628247211 := advance (by decide) h6 b_56_6
  have h8 : block 530 525 231 1220 56 0 128 = 1797887812 := advance (by decide) h7 b_56_7
  have h9 : block 530 525 231 1220 56 0 144 = 1938332580 := advance (by decide) h8 b_56_8
  have h10 : block 530 525 231 1220 56 0 160 = 2038800843 := advance (by decide) h9 b_56_9
  have h11 : block 530 525 231 1220 56 0 176 = 2086065192 := advance (by decide) h10 b_56_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (54 + r)) 3 = 6332621504 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (54 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (54 + r)) 1 = 2135719329 := advanceRow h0 row_54
  have h2 : sumTo (fun r => row 530 525 231 1220 (54 + r)) 2 = 4246556312 := advanceRow h1 row_55
  have h3 : sumTo (fun r => row 530 525 231 1220 (54 + r)) 3 = 6332621504 := advanceRow h2 row_56
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank40
