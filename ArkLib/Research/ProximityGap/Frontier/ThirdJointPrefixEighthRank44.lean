/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 66..68 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank44
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_66_0 : block 530 525 231 1220 66 0 16 = 265320443 := by decide +kernel
private theorem b_66_1 : block 530 525 231 1220 66 16 32 = 250885632 := by decide +kernel
private theorem b_66_2 : block 530 525 231 1220 66 32 48 = 236454357 := by decide +kernel
private theorem b_66_3 : block 530 525 231 1220 66 48 64 = 221910139 := by decide +kernel
private theorem b_66_4 : block 530 525 231 1220 66 64 80 = 207136704 := by decide +kernel
private theorem b_66_5 : block 530 525 231 1220 66 80 96 = 191496867 := by decide +kernel
private theorem b_66_6 : block 530 525 231 1220 66 96 112 = 171048295 := by decide +kernel
private theorem b_66_7 : block 530 525 231 1220 66 112 128 = 142420441 := by decide +kernel
private theorem b_66_8 : block 530 525 231 1220 66 128 144 = 103164832 := by decide +kernel
private theorem b_66_9 : block 530 525 231 1220 66 144 160 = 50834791 := by decide +kernel
private theorem b_66_10 : block 530 525 231 1220 66 160 164 = 2767009 := by decide +kernel
private theorem row_66 : row 530 525 231 1220 66 = 1843439510 := by
  rw [row_eq_block 530 525 231 1220 66]
  have h0 : block 530 525 231 1220 66 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 66 0 16 = 265320443 := advance (by decide) h0 b_66_0
  have h2 : block 530 525 231 1220 66 0 32 = 516206075 := advance (by decide) h1 b_66_1
  have h3 : block 530 525 231 1220 66 0 48 = 752660432 := advance (by decide) h2 b_66_2
  have h4 : block 530 525 231 1220 66 0 64 = 974570571 := advance (by decide) h3 b_66_3
  have h5 : block 530 525 231 1220 66 0 80 = 1181707275 := advance (by decide) h4 b_66_4
  have h6 : block 530 525 231 1220 66 0 96 = 1373204142 := advance (by decide) h5 b_66_5
  have h7 : block 530 525 231 1220 66 0 112 = 1544252437 := advance (by decide) h6 b_66_6
  have h8 : block 530 525 231 1220 66 0 128 = 1686672878 := advance (by decide) h7 b_66_7
  have h9 : block 530 525 231 1220 66 0 144 = 1789837710 := advance (by decide) h8 b_66_8
  have h10 : block 530 525 231 1220 66 0 160 = 1840672501 := advance (by decide) h9 b_66_9
  have h11 : block 530 525 231 1220 66 0 164 = 1843439510 := advance (by decide) h10 b_66_10
  exact h11
private theorem b_67_0 : block 530 525 231 1220 67 0 16 = 264462823 := by decide +kernel
private theorem b_67_1 : block 530 525 231 1220 67 16 32 = 250001730 := by decide +kernel
private theorem b_67_2 : block 530 525 231 1220 67 32 48 = 235489559 := by decide +kernel
private theorem b_67_3 : block 530 525 231 1220 67 48 64 = 220809831 := by decide +kernel
private theorem b_67_4 : block 530 525 231 1220 67 64 80 = 205846274 := by decide +kernel
private theorem b_67_5 : block 530 525 231 1220 67 80 96 = 189858435 := by decide +kernel
private theorem b_67_6 : block 530 525 231 1220 67 96 112 = 168747495 := by decide +kernel
private theorem b_67_7 : block 530 525 231 1220 67 112 128 = 139226713 := by decide +kernel
private theorem b_67_8 : block 530 525 231 1220 67 128 144 = 98848800 := by decide +kernel
private theorem b_67_9 : block 530 525 231 1220 67 144 160 = 45167079 := by decide +kernel
private theorem b_67_10 : block 530 525 231 1220 67 160 163 = 1254312 := by decide +kernel
private theorem row_67 : row 530 525 231 1220 67 = 1819713051 := by
  rw [row_eq_block 530 525 231 1220 67]
  have h0 : block 530 525 231 1220 67 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 67 0 16 = 264462823 := advance (by decide) h0 b_67_0
  have h2 : block 530 525 231 1220 67 0 32 = 514464553 := advance (by decide) h1 b_67_1
  have h3 : block 530 525 231 1220 67 0 48 = 749954112 := advance (by decide) h2 b_67_2
  have h4 : block 530 525 231 1220 67 0 64 = 970763943 := advance (by decide) h3 b_67_3
  have h5 : block 530 525 231 1220 67 0 80 = 1176610217 := advance (by decide) h4 b_67_4
  have h6 : block 530 525 231 1220 67 0 96 = 1366468652 := advance (by decide) h5 b_67_5
  have h7 : block 530 525 231 1220 67 0 112 = 1535216147 := advance (by decide) h6 b_67_6
  have h8 : block 530 525 231 1220 67 0 128 = 1674442860 := advance (by decide) h7 b_67_7
  have h9 : block 530 525 231 1220 67 0 144 = 1773291660 := advance (by decide) h8 b_67_8
  have h10 : block 530 525 231 1220 67 0 160 = 1818458739 := advance (by decide) h9 b_67_9
  have h11 : block 530 525 231 1220 67 0 163 = 1819713051 := advance (by decide) h10 b_67_10
  exact h11
private theorem b_68_0 : block 530 525 231 1220 68 0 16 = 263618451 := by decide +kernel
private theorem b_68_1 : block 530 525 231 1220 68 16 32 = 249120836 := by decide +kernel
private theorem b_68_2 : block 530 525 231 1220 68 32 48 = 234517529 := by decide +kernel
private theorem b_68_3 : block 530 525 231 1220 68 48 64 = 219692051 := by decide +kernel
private theorem b_68_4 : block 530 525 231 1220 68 64 80 = 204528132 := by decide +kernel
private theorem b_68_5 : block 530 525 231 1220 68 80 96 = 188171872 := by decide +kernel
private theorem b_68_6 : block 530 525 231 1220 68 96 112 = 166377511 := by decide +kernel
private theorem b_68_7 : block 530 525 231 1220 68 112 128 = 135943321 := by decide +kernel
private theorem b_68_8 : block 530 525 231 1220 68 128 144 = 94422624 := by decide +kernel
private theorem b_68_9 : block 530 525 231 1220 68 144 160 = 39368743 := by decide +kernel
private theorem b_68_10 : block 530 525 231 1220 68 160 161 = 280901 := by decide +kernel
private theorem row_68 : row 530 525 231 1220 68 = 1796041971 := by
  rw [row_eq_block 530 525 231 1220 68]
  have h0 : block 530 525 231 1220 68 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 68 0 16 = 263618451 := advance (by decide) h0 b_68_0
  have h2 : block 530 525 231 1220 68 0 32 = 512739287 := advance (by decide) h1 b_68_1
  have h3 : block 530 525 231 1220 68 0 48 = 747256816 := advance (by decide) h2 b_68_2
  have h4 : block 530 525 231 1220 68 0 64 = 966948867 := advance (by decide) h3 b_68_3
  have h5 : block 530 525 231 1220 68 0 80 = 1171476999 := advance (by decide) h4 b_68_4
  have h6 : block 530 525 231 1220 68 0 96 = 1359648871 := advance (by decide) h5 b_68_5
  have h7 : block 530 525 231 1220 68 0 112 = 1526026382 := advance (by decide) h6 b_68_6
  have h8 : block 530 525 231 1220 68 0 128 = 1661969703 := advance (by decide) h7 b_68_7
  have h9 : block 530 525 231 1220 68 0 144 = 1756392327 := advance (by decide) h8 b_68_8
  have h10 : block 530 525 231 1220 68 0 160 = 1795761070 := advance (by decide) h9 b_68_9
  have h11 : block 530 525 231 1220 68 0 161 = 1796041971 := advance (by decide) h10 b_68_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (66 + r)) 3 = 5459194532 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (66 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (66 + r)) 1 = 1843439510 := advanceRow h0 row_66
  have h2 : sumTo (fun r => row 530 525 231 1220 (66 + r)) 2 = 3663152561 := advanceRow h1 row_67
  have h3 : sumTo (fun r => row 530 525 231 1220 (66 + r)) 3 = 5459194532 := advanceRow h2 row_68
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank44
