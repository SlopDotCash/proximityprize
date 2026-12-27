/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 26..27 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank26
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_26_0 : block 530 525 231 1220 26 0 16 = 320381040 := by decide +kernel
private theorem b_26_1 : block 530 525 231 1220 26 16 32 = 302268544 := by decide +kernel
private theorem b_26_2 : block 530 525 231 1220 26 32 48 = 284277008 := by decide +kernel
private theorem b_26_3 : block 530 525 231 1220 26 48 64 = 267024368 := by decide +kernel
private theorem b_26_4 : block 530 525 231 1220 26 64 80 = 251459184 := by decide +kernel
private theorem b_26_5 : block 530 525 231 1220 26 80 96 = 237810457 := by decide +kernel
private theorem b_26_6 : block 530 525 231 1220 26 96 112 = 226619704 := by decide +kernel
private theorem b_26_7 : block 530 525 231 1220 26 112 128 = 216737881 := by decide +kernel
private theorem b_26_8 : block 530 525 231 1220 26 128 144 = 205421088 := by decide +kernel
private theorem b_26_9 : block 530 525 231 1220 26 144 160 = 190204903 := by decide +kernel
private theorem b_26_10 : block 530 525 231 1220 26 160 176 = 168642589 := by decide +kernel
private theorem b_26_11 : block 530 525 231 1220 26 176 192 = 138280008 := by decide +kernel
private theorem b_26_12 : block 530 525 231 1220 26 192 206 = 87281362 := by decide +kernel
private theorem row_26 : row 530 525 231 1220 26 = 2896408136 := by
  rw [row_eq_block 530 525 231 1220 26]
  have h0 : block 530 525 231 1220 26 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 26 0 16 = 320381040 := advance (by decide) h0 b_26_0
  have h2 : block 530 525 231 1220 26 0 32 = 622649584 := advance (by decide) h1 b_26_1
  have h3 : block 530 525 231 1220 26 0 48 = 906926592 := advance (by decide) h2 b_26_2
  have h4 : block 530 525 231 1220 26 0 64 = 1173950960 := advance (by decide) h3 b_26_3
  have h5 : block 530 525 231 1220 26 0 80 = 1425410144 := advance (by decide) h4 b_26_4
  have h6 : block 530 525 231 1220 26 0 96 = 1663220601 := advance (by decide) h5 b_26_5
  have h7 : block 530 525 231 1220 26 0 112 = 1889840305 := advance (by decide) h6 b_26_6
  have h8 : block 530 525 231 1220 26 0 128 = 2106578186 := advance (by decide) h7 b_26_7
  have h9 : block 530 525 231 1220 26 0 144 = 2311999274 := advance (by decide) h8 b_26_8
  have h10 : block 530 525 231 1220 26 0 160 = 2502204177 := advance (by decide) h9 b_26_9
  have h11 : block 530 525 231 1220 26 0 176 = 2670846766 := advance (by decide) h10 b_26_10
  have h12 : block 530 525 231 1220 26 0 192 = 2809126774 := advance (by decide) h11 b_26_11
  have h13 : block 530 525 231 1220 26 0 206 = 2896408136 := advance (by decide) h12 b_26_12
  exact h13
private theorem b_27_0 : block 530 525 231 1220 27 0 16 = 318682896 := by decide +kernel
private theorem b_27_1 : block 530 525 231 1220 27 16 32 = 300571640 := by decide +kernel
private theorem b_27_2 : block 530 525 231 1220 27 32 48 = 282613344 := by decide +kernel
private theorem b_27_3 : block 530 525 231 1220 27 48 64 = 265521031 := by decide +kernel
private theorem b_27_4 : block 530 525 231 1220 27 64 80 = 250175154 := by decide +kernel
private theorem b_27_5 : block 530 525 231 1220 27 80 96 = 236692635 := by decide +kernel
private theorem b_27_6 : block 530 525 231 1220 27 96 112 = 225613377 := by decide +kernel
private theorem b_27_7 : block 530 525 231 1220 27 112 128 = 215663833 := by decide +kernel
private theorem b_27_8 : block 530 525 231 1220 27 128 144 = 204048032 := by decide +kernel
private theorem b_27_9 : block 530 525 231 1220 27 144 160 = 188303463 := by decide +kernel
private theorem b_27_10 : block 530 525 231 1220 27 160 176 = 165983389 := by decide +kernel
private theorem b_27_11 : block 530 525 231 1220 27 176 192 = 134633672 := by decide +kernel
private theorem b_27_12 : block 530 525 231 1220 27 192 205 = 78441363 := by decide +kernel
private theorem row_27 : row 530 525 231 1220 27 = 2866943829 := by
  rw [row_eq_block 530 525 231 1220 27]
  have h0 : block 530 525 231 1220 27 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 27 0 16 = 318682896 := advance (by decide) h0 b_27_0
  have h2 : block 530 525 231 1220 27 0 32 = 619254536 := advance (by decide) h1 b_27_1
  have h3 : block 530 525 231 1220 27 0 48 = 901867880 := advance (by decide) h2 b_27_2
  have h4 : block 530 525 231 1220 27 0 64 = 1167388911 := advance (by decide) h3 b_27_3
  have h5 : block 530 525 231 1220 27 0 80 = 1417564065 := advance (by decide) h4 b_27_4
  have h6 : block 530 525 231 1220 27 0 96 = 1654256700 := advance (by decide) h5 b_27_5
  have h7 : block 530 525 231 1220 27 0 112 = 1879870077 := advance (by decide) h6 b_27_6
  have h8 : block 530 525 231 1220 27 0 128 = 2095533910 := advance (by decide) h7 b_27_7
  have h9 : block 530 525 231 1220 27 0 144 = 2299581942 := advance (by decide) h8 b_27_8
  have h10 : block 530 525 231 1220 27 0 160 = 2487885405 := advance (by decide) h9 b_27_9
  have h11 : block 530 525 231 1220 27 0 176 = 2653868794 := advance (by decide) h10 b_27_10
  have h12 : block 530 525 231 1220 27 0 192 = 2788502466 := advance (by decide) h11 b_27_11
  have h13 : block 530 525 231 1220 27 0 205 = 2866943829 := advance (by decide) h12 b_27_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (26 + r)) 2 = 5763351965 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (26 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (26 + r)) 1 = 2896408136 := advanceRow h0 row_26
  have h2 : sumTo (fun r => row 530 525 231 1220 (26 + r)) 2 = 5763351965 := advanceRow h1 row_27
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank26
