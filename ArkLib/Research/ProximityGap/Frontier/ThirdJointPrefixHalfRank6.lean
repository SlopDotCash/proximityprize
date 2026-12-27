/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 17..20 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank6
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_17_0 : block 598 353 152 775 17 0 16 = 357266473 := by decide +kernel
private theorem b_17_1 : block 598 353 152 775 17 16 32 = 336496958 := by decide +kernel
private theorem b_17_2 : block 598 353 152 775 17 32 48 = 314409217 := by decide +kernel
private theorem b_17_3 : block 598 353 152 775 17 48 64 = 291150969 := by decide +kernel
private theorem b_17_4 : block 598 353 152 775 17 64 80 = 268102799 := by decide +kernel
private theorem b_17_5 : block 598 353 152 775 17 80 96 = 240079089 := by decide +kernel
private theorem b_17_6 : block 598 353 152 775 17 96 112 = 202144655 := by decide +kernel
private theorem b_17_7 : block 598 353 152 775 17 112 128 = 151838648 := by decide +kernel
private theorem b_17_8 : block 598 353 152 775 17 128 136 = 52514673 := by decide +kernel
private theorem row_17 : row 598 353 152 775 17 = 2214003481 := by
  rw [row_eq_block 598 353 152 775 17]
  have h0 : block 598 353 152 775 17 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 17 0 16 = 357266473 := advance (by decide) h0 b_17_0
  have h2 : block 598 353 152 775 17 0 32 = 693763431 := advance (by decide) h1 b_17_1
  have h3 : block 598 353 152 775 17 0 48 = 1008172648 := advance (by decide) h2 b_17_2
  have h4 : block 598 353 152 775 17 0 64 = 1299323617 := advance (by decide) h3 b_17_3
  have h5 : block 598 353 152 775 17 0 80 = 1567426416 := advance (by decide) h4 b_17_4
  have h6 : block 598 353 152 775 17 0 96 = 1807505505 := advance (by decide) h5 b_17_5
  have h7 : block 598 353 152 775 17 0 112 = 2009650160 := advance (by decide) h6 b_17_6
  have h8 : block 598 353 152 775 17 0 128 = 2161488808 := advance (by decide) h7 b_17_7
  have h9 : block 598 353 152 775 17 0 136 = 2214003481 := advance (by decide) h8 b_17_8
  exact h9
private theorem b_18_0 : block 598 353 152 775 18 0 16 = 356280795 := by decide +kernel
private theorem b_18_1 : block 598 353 152 775 18 16 32 = 335244016 := by decide +kernel
private theorem b_18_2 : block 598 353 152 775 18 32 48 = 312836445 := by decide +kernel
private theorem b_18_3 : block 598 353 152 775 18 48 64 = 289207331 := by decide +kernel
private theorem b_18_4 : block 598 353 152 775 18 64 80 = 265656139 := by decide +kernel
private theorem b_18_5 : block 598 353 152 775 18 80 96 = 236777249 := by decide +kernel
private theorem b_18_6 : block 598 353 152 775 18 96 112 = 197753279 := by decide +kernel
private theorem b_18_7 : block 598 353 152 775 18 112 128 = 146130408 := by decide +kernel
private theorem b_18_8 : block 598 353 152 775 18 128 135 = 43939158 := by decide +kernel
private theorem row_18 : row 598 353 152 775 18 = 2183824820 := by
  rw [row_eq_block 598 353 152 775 18]
  have h0 : block 598 353 152 775 18 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 18 0 16 = 356280795 := advance (by decide) h0 b_18_0
  have h2 : block 598 353 152 775 18 0 32 = 691524811 := advance (by decide) h1 b_18_1
  have h3 : block 598 353 152 775 18 0 48 = 1004361256 := advance (by decide) h2 b_18_2
  have h4 : block 598 353 152 775 18 0 64 = 1293568587 := advance (by decide) h3 b_18_3
  have h5 : block 598 353 152 775 18 0 80 = 1559224726 := advance (by decide) h4 b_18_4
  have h6 : block 598 353 152 775 18 0 96 = 1796001975 := advance (by decide) h5 b_18_5
  have h7 : block 598 353 152 775 18 0 112 = 1993755254 := advance (by decide) h6 b_18_6
  have h8 : block 598 353 152 775 18 0 128 = 2139885662 := advance (by decide) h7 b_18_7
  have h9 : block 598 353 152 775 18 0 135 = 2183824820 := advance (by decide) h8 b_18_8
  exact h9
private theorem b_19_0 : block 598 353 152 775 19 0 16 = 355278685 := by decide +kernel
private theorem b_19_1 : block 598 353 152 775 19 16 32 = 333964658 := by decide +kernel
private theorem b_19_2 : block 598 353 152 775 19 32 48 = 311227273 := by decide +kernel
private theorem b_19_3 : block 598 353 152 775 19 48 64 = 287217309 := by decide +kernel
private theorem b_19_4 : block 598 353 152 775 19 64 80 = 263143286 := by decide +kernel
private theorem b_19_5 : block 598 353 152 775 19 80 96 = 233387361 := by decide +kernel
private theorem b_19_6 : block 598 353 152 775 19 96 112 = 193253631 := by decide +kernel
private theorem b_19_7 : block 598 353 152 775 19 112 128 = 140293672 := by decide +kernel
private theorem b_19_8 : block 598 353 152 775 19 128 134 = 35914255 := by decide +kernel
private theorem row_19 : row 598 353 152 775 19 = 2153680130 := by
  rw [row_eq_block 598 353 152 775 19]
  have h0 : block 598 353 152 775 19 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 19 0 16 = 355278685 := advance (by decide) h0 b_19_0
  have h2 : block 598 353 152 775 19 0 32 = 689243343 := advance (by decide) h1 b_19_1
  have h3 : block 598 353 152 775 19 0 48 = 1000470616 := advance (by decide) h2 b_19_2
  have h4 : block 598 353 152 775 19 0 64 = 1287687925 := advance (by decide) h3 b_19_3
  have h5 : block 598 353 152 775 19 0 80 = 1550831211 := advance (by decide) h4 b_19_4
  have h6 : block 598 353 152 775 19 0 96 = 1784218572 := advance (by decide) h5 b_19_5
  have h7 : block 598 353 152 775 19 0 112 = 1977472203 := advance (by decide) h6 b_19_6
  have h8 : block 598 353 152 775 19 0 128 = 2117765875 := advance (by decide) h7 b_19_7
  have h9 : block 598 353 152 775 19 0 134 = 2153680130 := advance (by decide) h8 b_19_8
  exact h9
private theorem b_20_0 : block 598 353 152 775 20 0 16 = 354258831 := by decide +kernel
private theorem b_20_1 : block 598 353 152 775 20 16 32 = 332657572 := by decide +kernel
private theorem b_20_2 : block 598 353 152 775 20 32 48 = 309580389 := by decide +kernel
private theorem b_20_3 : block 598 353 152 775 20 48 64 = 285179591 := by decide +kernel
private theorem b_20_4 : block 598 353 152 775 20 64 80 = 260562301 := by decide +kernel
private theorem b_20_5 : block 598 353 152 775 20 80 96 = 229907665 := by decide +kernel
private theorem b_20_6 : block 598 353 152 775 20 96 112 = 188643951 := by decide +kernel
private theorem b_20_7 : block 598 353 152 775 20 112 128 = 134326680 := by decide +kernel
private theorem b_20_8 : block 598 353 152 775 20 128 133 = 28451782 := by decide +kernel
private theorem row_20 : row 598 353 152 775 20 = 2123568762 := by
  rw [row_eq_block 598 353 152 775 20]
  have h0 : block 598 353 152 775 20 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 20 0 16 = 354258831 := advance (by decide) h0 b_20_0
  have h2 : block 598 353 152 775 20 0 32 = 686916403 := advance (by decide) h1 b_20_1
  have h3 : block 598 353 152 775 20 0 48 = 996496792 := advance (by decide) h2 b_20_2
  have h4 : block 598 353 152 775 20 0 64 = 1281676383 := advance (by decide) h3 b_20_3
  have h5 : block 598 353 152 775 20 0 80 = 1542238684 := advance (by decide) h4 b_20_4
  have h6 : block 598 353 152 775 20 0 96 = 1772146349 := advance (by decide) h5 b_20_5
  have h7 : block 598 353 152 775 20 0 112 = 1960790300 := advance (by decide) h6 b_20_6
  have h8 : block 598 353 152 775 20 0 128 = 2095116980 := advance (by decide) h7 b_20_7
  have h9 : block 598 353 152 775 20 0 133 = 2123568762 := advance (by decide) h8 b_20_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (17 + r)) 4 = 8675077193 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (17 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (17 + r)) 1 = 2214003481 := advanceRow h0 row_17
  have h2 : sumTo (fun r => row 598 353 152 775 (17 + r)) 2 = 4397828301 := advanceRow h1 row_18
  have h3 : sumTo (fun r => row 598 353 152 775 (17 + r)) 3 = 6551508431 := advanceRow h2 row_19
  have h4 : sumTo (fun r => row 598 353 152 775 (17 + r)) 4 = 8675077193 := advanceRow h3 row_20
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank6
