/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 39..44 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank11
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_39_0 : block 598 353 152 775 39 0 16 = 329765285 := by decide +kernel
private theorem b_39_1 : block 598 353 152 775 39 16 32 = 300809658 := by decide +kernel
private theorem b_39_2 : block 598 353 152 775 39 32 48 = 269379353 := by decide +kernel
private theorem b_39_3 : block 598 353 152 775 39 48 64 = 235492404 := by decide +kernel
private theorem b_39_4 : block 598 353 152 775 39 64 80 = 196031311 := by decide +kernel
private theorem b_39_5 : block 598 353 152 775 39 80 96 = 144389121 := by decide +kernel
private theorem b_39_6 : block 598 353 152 775 39 96 112 = 77813011 := by decide +kernel
private theorem b_39_7 : block 598 353 152 775 39 112 114 = 4206913 := by decide +kernel
private theorem row_39 : row 598 353 152 775 39 = 1557887056 := by
  rw [row_eq_block 598 353 152 775 39]
  have h0 : block 598 353 152 775 39 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 39 0 16 = 329765285 := advance (by decide) h0 b_39_0
  have h2 : block 598 353 152 775 39 0 32 = 630574943 := advance (by decide) h1 b_39_1
  have h3 : block 598 353 152 775 39 0 48 = 899954296 := advance (by decide) h2 b_39_2
  have h4 : block 598 353 152 775 39 0 64 = 1135446700 := advance (by decide) h3 b_39_3
  have h5 : block 598 353 152 775 39 0 80 = 1331478011 := advance (by decide) h4 b_39_4
  have h6 : block 598 353 152 775 39 0 96 = 1475867132 := advance (by decide) h5 b_39_5
  have h7 : block 598 353 152 775 39 0 112 = 1553680143 := advance (by decide) h6 b_39_6
  have h8 : block 598 353 152 775 39 0 114 = 1557887056 := advance (by decide) h7 b_39_7
  exact h8
private theorem b_40_0 : block 598 353 152 775 40 0 16 = 328115031 := by decide +kernel
private theorem b_40_1 : block 598 353 152 775 40 16 32 = 298672492 := by decide +kernel
private theorem b_40_2 : block 598 353 152 775 40 32 48 = 266702709 := by decide +kernel
private theorem b_40_3 : block 598 353 152 775 40 48 64 = 232185031 := by decide +kernel
private theorem b_40_4 : block 598 353 152 775 40 64 80 = 191692991 := by decide +kernel
private theorem b_40_5 : block 598 353 152 775 40 80 96 = 138743665 := by decide +kernel
private theorem b_40_6 : block 598 353 152 775 40 96 112 = 70632951 := by decide +kernel
private theorem b_40_7 : block 598 353 152 775 40 112 113 = 1764385 := by decide +kernel
private theorem row_40 : row 598 353 152 775 40 = 1528509255 := by
  rw [row_eq_block 598 353 152 775 40]
  have h0 : block 598 353 152 775 40 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 40 0 16 = 328115031 := advance (by decide) h0 b_40_0
  have h2 : block 598 353 152 775 40 0 32 = 626787523 := advance (by decide) h1 b_40_1
  have h3 : block 598 353 152 775 40 0 48 = 893490232 := advance (by decide) h2 b_40_2
  have h4 : block 598 353 152 775 40 0 64 = 1125675263 := advance (by decide) h3 b_40_3
  have h5 : block 598 353 152 775 40 0 80 = 1317368254 := advance (by decide) h4 b_40_4
  have h6 : block 598 353 152 775 40 0 96 = 1456111919 := advance (by decide) h5 b_40_5
  have h7 : block 598 353 152 775 40 0 112 = 1526744870 := advance (by decide) h6 b_40_6
  have h8 : block 598 353 152 775 40 0 113 = 1528509255 := advance (by decide) h7 b_40_7
  exact h8
private theorem b_41_0 : block 598 353 152 775 41 0 16 = 326419481 := by decide +kernel
private theorem b_41_1 : block 598 353 152 775 41 16 32 = 296480046 := by decide +kernel
private theorem b_41_2 : block 598 353 152 775 41 32 48 = 263960801 := by decide +kernel
private theorem b_41_3 : block 598 353 152 775 41 48 64 = 228795945 := by decide +kernel
private theorem b_41_4 : block 598 353 152 775 41 64 80 = 187248127 := by decide +kernel
private theorem b_41_5 : block 598 353 152 775 41 80 96 = 132971441 := by decide +kernel
private theorem b_41_6 : block 598 353 152 775 41 96 112 = 63305815 := by decide +kernel
private theorem row_41 : row 598 353 152 775 41 = 1499181656 := by
  rw [row_eq_block 598 353 152 775 41]
  have h0 : block 598 353 152 775 41 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 41 0 16 = 326419481 := advance (by decide) h0 b_41_0
  have h2 : block 598 353 152 775 41 0 32 = 622899527 := advance (by decide) h1 b_41_1
  have h3 : block 598 353 152 775 41 0 48 = 886860328 := advance (by decide) h2 b_41_2
  have h4 : block 598 353 152 775 41 0 64 = 1115656273 := advance (by decide) h3 b_41_3
  have h5 : block 598 353 152 775 41 0 80 = 1302904400 := advance (by decide) h4 b_41_4
  have h6 : block 598 353 152 775 41 0 96 = 1435875841 := advance (by decide) h5 b_41_5
  have h7 : block 598 353 152 775 41 0 112 = 1499181656 := advance (by decide) h6 b_41_6
  exact h7
private theorem b_42_0 : block 598 353 152 775 42 0 16 = 324677323 := by decide +kernel
private theorem b_42_1 : block 598 353 152 775 42 16 32 = 294231008 := by decide +kernel
private theorem b_42_2 : block 598 353 152 775 42 32 48 = 261152317 := by decide +kernel
private theorem b_42_3 : block 598 353 152 775 42 48 64 = 225323259 := by decide +kernel
private theorem b_42_4 : block 598 353 152 775 42 64 80 = 182694959 := by decide +kernel
private theorem b_42_5 : block 598 353 152 775 42 80 96 = 127070689 := by decide +kernel
private theorem b_42_6 : block 598 353 152 775 42 96 111 = 54756960 := by decide +kernel
private theorem row_42 : row 598 353 152 775 42 = 1469906515 := by
  rw [row_eq_block 598 353 152 775 42]
  have h0 : block 598 353 152 775 42 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 42 0 16 = 324677323 := advance (by decide) h0 b_42_0
  have h2 : block 598 353 152 775 42 0 32 = 618908331 := advance (by decide) h1 b_42_1
  have h3 : block 598 353 152 775 42 0 48 = 880060648 := advance (by decide) h2 b_42_2
  have h4 : block 598 353 152 775 42 0 64 = 1105383907 := advance (by decide) h3 b_42_3
  have h5 : block 598 353 152 775 42 0 80 = 1288078866 := advance (by decide) h4 b_42_4
  have h6 : block 598 353 152 775 42 0 96 = 1415149555 := advance (by decide) h5 b_42_5
  have h7 : block 598 353 152 775 42 0 111 = 1469906515 := advance (by decide) h6 b_42_6
  exact h7
private theorem b_43_0 : block 598 353 152 775 43 0 16 = 322887245 := by decide +kernel
private theorem b_43_1 : block 598 353 152 775 43 16 32 = 291924066 := by decide +kernel
private theorem b_43_2 : block 598 353 152 775 43 32 48 = 258275945 := by decide +kernel
private theorem b_43_3 : block 598 353 152 775 43 48 64 = 221765068 := by decide +kernel
private theorem b_43_4 : block 598 353 152 775 43 64 80 = 178031727 := by decide +kernel
private theorem b_43_5 : block 598 353 152 775 43 80 96 = 121039649 := by decide +kernel
private theorem b_43_6 : block 598 353 152 775 43 96 110 = 46762520 := by decide +kernel
private theorem row_43 : row 598 353 152 775 43 = 1440686220 := by
  rw [row_eq_block 598 353 152 775 43]
  have h0 : block 598 353 152 775 43 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 43 0 16 = 322887245 := advance (by decide) h0 b_43_0
  have h2 : block 598 353 152 775 43 0 32 = 614811311 := advance (by decide) h1 b_43_1
  have h3 : block 598 353 152 775 43 0 48 = 873087256 := advance (by decide) h2 b_43_2
  have h4 : block 598 353 152 775 43 0 64 = 1094852324 := advance (by decide) h3 b_43_3
  have h5 : block 598 353 152 775 43 0 80 = 1272884051 := advance (by decide) h4 b_43_4
  have h6 : block 598 353 152 775 43 0 96 = 1393923700 := advance (by decide) h5 b_43_5
  have h7 : block 598 353 152 775 43 0 110 = 1440686220 := advance (by decide) h6 b_43_6
  exact h7
private theorem b_44_0 : block 598 353 152 775 44 0 16 = 321047935 := by decide +kernel
private theorem b_44_1 : block 598 353 152 775 44 16 32 = 289557908 := by decide +kernel
private theorem b_44_2 : block 598 353 152 775 44 32 48 = 255330373 := by decide +kernel
private theorem b_44_3 : block 598 353 152 775 44 48 64 = 218119449 := by decide +kernel
private theorem b_44_4 : block 598 353 152 775 44 64 80 = 173256671 := by decide +kernel
private theorem b_44_5 : block 598 353 152 775 44 80 96 = 114876557 := by decide +kernel
private theorem b_44_6 : block 598 353 152 775 44 96 109 = 39334398 := by decide +kernel
private theorem row_44 : row 598 353 152 775 44 = 1411523291 := by
  rw [row_eq_block 598 353 152 775 44]
  have h0 : block 598 353 152 775 44 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 44 0 16 = 321047935 := advance (by decide) h0 b_44_0
  have h2 : block 598 353 152 775 44 0 32 = 610605843 := advance (by decide) h1 b_44_1
  have h3 : block 598 353 152 775 44 0 48 = 865936216 := advance (by decide) h2 b_44_2
  have h4 : block 598 353 152 775 44 0 64 = 1084055665 := advance (by decide) h3 b_44_3
  have h5 : block 598 353 152 775 44 0 80 = 1257312336 := advance (by decide) h4 b_44_4
  have h6 : block 598 353 152 775 44 0 96 = 1372188893 := advance (by decide) h5 b_44_5
  have h7 : block 598 353 152 775 44 0 109 = 1411523291 := advance (by decide) h6 b_44_6
  exact h7

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (39 + r)) 6 = 8907693993 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (39 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (39 + r)) 1 = 1557887056 := advanceRow h0 row_39
  have h2 : sumTo (fun r => row 598 353 152 775 (39 + r)) 2 = 3086396311 := advanceRow h1 row_40
  have h3 : sumTo (fun r => row 598 353 152 775 (39 + r)) 3 = 4585577967 := advanceRow h2 row_41
  have h4 : sumTo (fun r => row 598 353 152 775 (39 + r)) 4 = 6055484482 := advanceRow h3 row_42
  have h5 : sumTo (fun r => row 598 353 152 775 (39 + r)) 5 = 7496170702 := advanceRow h4 row_43
  have h6 : sumTo (fun r => row 598 353 152 775 (39 + r)) 6 = 8907693993 := advanceRow h5 row_44
  exact h6

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank11
