/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 34..35 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank30
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_34_0 : block 530 525 231 1220 34 0 16 = 306795919 := by decide +kernel
private theorem b_34_1 : block 530 525 231 1220 34 16 32 = 288749241 := by decide +kernel
private theorem b_34_2 : block 530 525 231 1220 34 32 48 = 271551893 := by decide +kernel
private theorem b_34_3 : block 530 525 231 1220 34 48 64 = 255937275 := by decide +kernel
private theorem b_34_4 : block 530 525 231 1220 34 64 80 = 241841024 := by decide +kernel
private theorem b_34_5 : block 530 525 231 1220 34 80 96 = 229235241 := by decide +kernel
private theorem b_34_6 : block 530 525 231 1220 34 96 112 = 218553128 := by decide +kernel
private theorem b_34_7 : block 530 525 231 1220 34 112 128 = 207555929 := by decide +kernel
private theorem b_34_8 : block 530 525 231 1220 34 128 144 = 193273632 := by decide +kernel
private theorem b_34_9 : block 530 525 231 1220 34 144 160 = 173256935 := by decide +kernel
private theorem b_34_10 : block 530 525 231 1220 34 160 176 = 145059101 := by decide +kernel
private theorem b_34_11 : block 530 525 231 1220 34 176 192 = 106225992 := by decide +kernel
private theorem b_34_12 : block 530 525 231 1220 34 192 198 = 27225590 := by decide +kernel
private theorem row_34 : row 530 525 231 1220 34 = 2665260900 := by
  rw [row_eq_block 530 525 231 1220 34]
  have h0 : block 530 525 231 1220 34 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 34 0 16 = 306795919 := advance (by decide) h0 b_34_0
  have h2 : block 530 525 231 1220 34 0 32 = 595545160 := advance (by decide) h1 b_34_1
  have h3 : block 530 525 231 1220 34 0 48 = 867097053 := advance (by decide) h2 b_34_2
  have h4 : block 530 525 231 1220 34 0 64 = 1123034328 := advance (by decide) h3 b_34_3
  have h5 : block 530 525 231 1220 34 0 80 = 1364875352 := advance (by decide) h4 b_34_4
  have h6 : block 530 525 231 1220 34 0 96 = 1594110593 := advance (by decide) h5 b_34_5
  have h7 : block 530 525 231 1220 34 0 112 = 1812663721 := advance (by decide) h6 b_34_6
  have h8 : block 530 525 231 1220 34 0 128 = 2020219650 := advance (by decide) h7 b_34_7
  have h9 : block 530 525 231 1220 34 0 144 = 2213493282 := advance (by decide) h8 b_34_8
  have h10 : block 530 525 231 1220 34 0 160 = 2386750217 := advance (by decide) h9 b_34_9
  have h11 : block 530 525 231 1220 34 0 176 = 2531809318 := advance (by decide) h10 b_34_10
  have h12 : block 530 525 231 1220 34 0 192 = 2638035310 := advance (by decide) h11 b_34_11
  have h13 : block 530 525 231 1220 34 0 198 = 2665260900 := advance (by decide) h12 b_34_12
  exact h13
private theorem b_35_0 : block 530 525 231 1220 35 0 16 = 305097915 := by decide +kernel
private theorem b_35_1 : block 530 525 231 1220 35 16 32 = 287093938 := by decide +kernel
private theorem b_35_2 : block 530 525 231 1220 35 32 48 = 270108887 := by decide +kernel
private theorem b_35_3 : block 530 525 231 1220 35 48 64 = 254686439 := by decide +kernel
private theorem b_35_4 : block 530 525 231 1220 35 64 80 = 240727746 := by decide +kernel
private theorem b_35_5 : block 530 525 231 1220 35 80 96 = 228206251 := by decide +kernel
private theorem b_35_6 : block 530 525 231 1220 35 96 112 = 217521565 := by decide +kernel
private theorem b_35_7 : block 530 525 231 1220 35 112 128 = 206291929 := by decide +kernel
private theorem b_35_8 : block 530 525 231 1220 35 128 144 = 191546784 := by decide +kernel
private theorem b_35_9 : block 530 525 231 1220 35 144 160 = 170837863 := by decide +kernel
private theorem b_35_10 : block 530 525 231 1220 35 160 176 = 141718429 := by decide +kernel
private theorem b_35_11 : block 530 525 231 1220 35 176 192 = 101734344 := by decide +kernel
private theorem b_35_12 : block 530 525 231 1220 35 192 197 = 21550195 := by decide +kernel
private theorem row_35 : row 530 525 231 1220 35 = 2637122285 := by
  rw [row_eq_block 530 525 231 1220 35]
  have h0 : block 530 525 231 1220 35 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 35 0 16 = 305097915 := advance (by decide) h0 b_35_0
  have h2 : block 530 525 231 1220 35 0 32 = 592191853 := advance (by decide) h1 b_35_1
  have h3 : block 530 525 231 1220 35 0 48 = 862300740 := advance (by decide) h2 b_35_2
  have h4 : block 530 525 231 1220 35 0 64 = 1116987179 := advance (by decide) h3 b_35_3
  have h5 : block 530 525 231 1220 35 0 80 = 1357714925 := advance (by decide) h4 b_35_4
  have h6 : block 530 525 231 1220 35 0 96 = 1585921176 := advance (by decide) h5 b_35_5
  have h7 : block 530 525 231 1220 35 0 112 = 1803442741 := advance (by decide) h6 b_35_6
  have h8 : block 530 525 231 1220 35 0 128 = 2009734670 := advance (by decide) h7 b_35_7
  have h9 : block 530 525 231 1220 35 0 144 = 2201281454 := advance (by decide) h8 b_35_8
  have h10 : block 530 525 231 1220 35 0 160 = 2372119317 := advance (by decide) h9 b_35_9
  have h11 : block 530 525 231 1220 35 0 176 = 2513837746 := advance (by decide) h10 b_35_10
  have h12 : block 530 525 231 1220 35 0 192 = 2615572090 := advance (by decide) h11 b_35_11
  have h13 : block 530 525 231 1220 35 0 197 = 2637122285 := advance (by decide) h12 b_35_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (34 + r)) 2 = 5302383185 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (34 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (34 + r)) 1 = 2665260900 := advanceRow h0 row_34
  have h2 : sumTo (fun r => row 530 525 231 1220 (34 + r)) 2 = 5302383185 := advanceRow h1 row_35
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank30
