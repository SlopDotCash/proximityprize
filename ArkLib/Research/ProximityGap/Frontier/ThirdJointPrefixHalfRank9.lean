/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 29..33 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank9
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_29_0 : block 598 353 152 775 29 0 16 = 344065185 := by decide +kernel
private theorem b_29_1 : block 598 353 152 775 29 16 32 = 319429558 := by decide +kernel
private theorem b_29_2 : block 598 353 152 775 29 32 48 = 292844913 := by decide +kernel
private theorem b_29_3 : block 598 353 152 775 29 48 64 = 264474189 := by decide +kernel
private theorem b_29_4 : block 598 353 152 775 29 64 80 = 233941791 := by decide +kernel
private theorem b_29_5 : block 598 353 152 775 29 80 96 = 194258641 := by decide +kernel
private theorem b_29_6 : block 598 353 152 775 29 96 112 = 141914991 := by decide +kernel
private theorem b_29_7 : block 598 353 152 775 29 112 124 = 63094968 := by decide +kernel
private theorem row_29 : row 598 353 152 775 29 = 1854024236 := by
  rw [row_eq_block 598 353 152 775 29]
  have h0 : block 598 353 152 775 29 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 29 0 16 = 344065185 := advance (by decide) h0 b_29_0
  have h2 : block 598 353 152 775 29 0 32 = 663494743 := advance (by decide) h1 b_29_1
  have h3 : block 598 353 152 775 29 0 48 = 956339656 := advance (by decide) h2 b_29_2
  have h4 : block 598 353 152 775 29 0 64 = 1220813845 := advance (by decide) h3 b_29_3
  have h5 : block 598 353 152 775 29 0 80 = 1454755636 := advance (by decide) h4 b_29_4
  have h6 : block 598 353 152 775 29 0 96 = 1649014277 := advance (by decide) h5 b_29_5
  have h7 : block 598 353 152 775 29 0 112 = 1790929268 := advance (by decide) h6 b_29_6
  have h8 : block 598 353 152 775 29 0 124 = 1854024236 := advance (by decide) h7 b_29_7
  exact h8
private theorem b_30_0 : block 598 353 152 775 30 0 16 = 342795731 := by decide +kernel
private theorem b_30_1 : block 598 353 152 775 30 16 32 = 317773032 := by decide +kernel
private theorem b_30_2 : block 598 353 152 775 30 32 48 = 290748749 := by decide +kernel
private theorem b_30_3 : block 598 353 152 775 30 48 64 = 261884121 := by decide +kernel
private theorem b_30_4 : block 598 353 152 775 30 64 80 = 230572111 := by decide +kernel
private theorem b_30_5 : block 598 353 152 775 30 80 96 = 189784065 := by decide +kernel
private theorem b_30_6 : block 598 353 152 775 30 96 112 = 136108191 := by decide +kernel
private theorem b_30_7 : block 598 353 152 775 30 112 123 = 54573455 := by decide +kernel
private theorem row_30 : row 598 353 152 775 30 = 1824239455 := by
  rw [row_eq_block 598 353 152 775 30]
  have h0 : block 598 353 152 775 30 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 30 0 16 = 342795731 := advance (by decide) h0 b_30_0
  have h2 : block 598 353 152 775 30 0 32 = 660568763 := advance (by decide) h1 b_30_1
  have h3 : block 598 353 152 775 30 0 48 = 951317512 := advance (by decide) h2 b_30_2
  have h4 : block 598 353 152 775 30 0 64 = 1213201633 := advance (by decide) h3 b_30_3
  have h5 : block 598 353 152 775 30 0 80 = 1443773744 := advance (by decide) h4 b_30_4
  have h6 : block 598 353 152 775 30 0 96 = 1633557809 := advance (by decide) h5 b_30_5
  have h7 : block 598 353 152 775 30 0 112 = 1769666000 := advance (by decide) h6 b_30_6
  have h8 : block 598 353 152 775 30 0 123 = 1824239455 := advance (by decide) h7 b_30_7
  exact h8
private theorem b_31_0 : block 598 353 152 775 31 0 16 = 341494101 := by decide +kernel
private theorem b_31_1 : block 598 353 152 775 31 16 32 = 316074346 := by decide +kernel
private theorem b_31_2 : block 598 353 152 775 31 32 48 = 288600441 := by decide +kernel
private theorem b_31_3 : block 598 353 152 775 31 48 64 = 259230220 := by decide +kernel
private theorem b_31_4 : block 598 353 152 775 31 64 80 = 227113487 := by decide +kernel
private theorem b_31_5 : block 598 353 152 775 31 80 96 = 185200321 := by decide +kernel
private theorem b_31_6 : block 598 353 152 775 31 96 112 = 130171999 := by decide +kernel
private theorem b_31_7 : block 598 353 152 775 31 112 122 = 46604661 := by decide +kernel
private theorem row_31 : row 598 353 152 775 31 = 1794489576 := by
  rw [row_eq_block 598 353 152 775 31]
  have h0 : block 598 353 152 775 31 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 31 0 16 = 341494101 := advance (by decide) h0 b_31_0
  have h2 : block 598 353 152 775 31 0 32 = 657568447 := advance (by decide) h1 b_31_1
  have h3 : block 598 353 152 775 31 0 48 = 946168888 := advance (by decide) h2 b_31_2
  have h4 : block 598 353 152 775 31 0 64 = 1205399108 := advance (by decide) h3 b_31_3
  have h5 : block 598 353 152 775 31 0 80 = 1432512595 := advance (by decide) h4 b_31_4
  have h6 : block 598 353 152 775 31 0 96 = 1617712916 := advance (by decide) h5 b_31_5
  have h7 : block 598 353 152 775 31 0 112 = 1747884915 := advance (by decide) h6 b_31_6
  have h8 : block 598 353 152 775 31 0 122 = 1794489576 := advance (by decide) h7 b_31_7
  exact h8
private theorem b_32_0 : block 598 353 152 775 32 0 16 = 340158983 := by decide +kernel
private theorem b_32_1 : block 598 353 152 775 32 16 32 = 314332188 := by decide +kernel
private theorem b_32_2 : block 598 353 152 775 32 32 48 = 286398677 := by decide +kernel
private theorem b_32_3 : block 598 353 152 775 32 48 64 = 256510779 := by decide +kernel
private theorem b_32_4 : block 598 353 152 775 32 64 80 = 223564159 := by decide +kernel
private theorem b_32_5 : block 598 353 152 775 32 80 96 = 180505649 := by decide +kernel
private theorem b_32_6 : block 598 353 152 775 32 96 112 = 124104655 := by decide +kernel
private theorem b_32_7 : block 598 353 152 775 32 112 121 = 39200445 := by decide +kernel
private theorem row_32 : row 598 353 152 775 32 = 1764775535 := by
  rw [row_eq_block 598 353 152 775 32]
  have h0 : block 598 353 152 775 32 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 32 0 16 = 340158983 := advance (by decide) h0 b_32_0
  have h2 : block 598 353 152 775 32 0 32 = 654491171 := advance (by decide) h1 b_32_1
  have h3 : block 598 353 152 775 32 0 48 = 940889848 := advance (by decide) h2 b_32_2
  have h4 : block 598 353 152 775 32 0 64 = 1197400627 := advance (by decide) h3 b_32_3
  have h5 : block 598 353 152 775 32 0 80 = 1420964786 := advance (by decide) h4 b_32_4
  have h6 : block 598 353 152 775 32 0 96 = 1601470435 := advance (by decide) h5 b_32_5
  have h7 : block 598 353 152 775 32 0 112 = 1725575090 := advance (by decide) h6 b_32_6
  have h8 : block 598 353 152 775 32 0 121 = 1764775535 := advance (by decide) h7 b_32_7
  exact h8
private theorem b_33_0 : block 598 353 152 775 33 0 16 = 338789065 := by decide +kernel
private theorem b_33_1 : block 598 353 152 775 33 16 32 = 312545246 := by decide +kernel
private theorem b_33_2 : block 598 353 152 775 33 32 48 = 284142145 := by decide +kernel
private theorem b_33_3 : block 598 353 152 775 33 48 64 = 253724073 := by decide +kernel
private theorem b_33_4 : block 598 353 152 775 33 64 80 = 219922367 := by decide +kernel
private theorem b_33_5 : block 598 353 152 775 33 80 96 = 175698289 := by decide +kernel
private theorem b_33_6 : block 598 353 152 775 33 96 112 = 117904399 := by decide +kernel
private theorem b_33_7 : block 598 353 152 775 33 112 120 = 32372816 := by decide +kernel
private theorem row_33 : row 598 353 152 775 33 = 1735098400 := by
  rw [row_eq_block 598 353 152 775 33]
  have h0 : block 598 353 152 775 33 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 33 0 16 = 338789065 := advance (by decide) h0 b_33_0
  have h2 : block 598 353 152 775 33 0 32 = 651334311 := advance (by decide) h1 b_33_1
  have h3 : block 598 353 152 775 33 0 48 = 935476456 := advance (by decide) h2 b_33_2
  have h4 : block 598 353 152 775 33 0 64 = 1189200529 := advance (by decide) h3 b_33_3
  have h5 : block 598 353 152 775 33 0 80 = 1409122896 := advance (by decide) h4 b_33_4
  have h6 : block 598 353 152 775 33 0 96 = 1584821185 := advance (by decide) h5 b_33_5
  have h7 : block 598 353 152 775 33 0 112 = 1702725584 := advance (by decide) h6 b_33_6
  have h8 : block 598 353 152 775 33 0 120 = 1735098400 := advance (by decide) h7 b_33_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (29 + r)) 5 = 8972627202 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (29 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (29 + r)) 1 = 1854024236 := advanceRow h0 row_29
  have h2 : sumTo (fun r => row 598 353 152 775 (29 + r)) 2 = 3678263691 := advanceRow h1 row_30
  have h3 : sumTo (fun r => row 598 353 152 775 (29 + r)) 3 = 5472753267 := advanceRow h2 row_31
  have h4 : sumTo (fun r => row 598 353 152 775 (29 + r)) 4 = 7237528802 := advanceRow h3 row_32
  have h5 : sumTo (fun r => row 598 353 152 775 (29 + r)) 5 = 8972627202 := advanceRow h4 row_33
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank9
