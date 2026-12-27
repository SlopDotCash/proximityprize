/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 45..48 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank22
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_45_0 : block 541 437 194 943 45 0 16 = 273303640 := by decide +kernel
private theorem b_45_1 : block 541 437 194 943 45 16 32 = 257472301 := by decide +kernel
private theorem b_45_2 : block 541 437 194 943 45 32 48 = 241069251 := by decide +kernel
private theorem b_45_3 : block 541 437 194 943 45 48 64 = 223978264 := by decide +kernel
private theorem b_45_4 : block 541 437 194 943 45 64 80 = 206079031 := by decide +kernel
private theorem b_45_5 : block 541 437 194 943 45 80 96 = 185380497 := by decide +kernel
private theorem b_45_6 : block 541 437 194 943 45 96 112 = 156993368 := by decide +kernel
private theorem b_45_7 : block 541 437 194 943 45 112 128 = 118153247 := by decide +kernel
private theorem b_45_8 : block 541 437 194 943 45 128 144 = 66413457 := by decide +kernel
private theorem b_45_9 : block 541 437 194 943 45 144 150 = 8511690 := by decide +kernel
private theorem row_45 : row 541 437 194 943 45 = 1737354746 := by
  rw [row_eq_block 541 437 194 943 45]
  have h0 : block 541 437 194 943 45 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 45 0 16 = 273303640 := advance (by decide) h0 b_45_0
  have h2 : block 541 437 194 943 45 0 32 = 530775941 := advance (by decide) h1 b_45_1
  have h3 : block 541 437 194 943 45 0 48 = 771845192 := advance (by decide) h2 b_45_2
  have h4 : block 541 437 194 943 45 0 64 = 995823456 := advance (by decide) h3 b_45_3
  have h5 : block 541 437 194 943 45 0 80 = 1201902487 := advance (by decide) h4 b_45_4
  have h6 : block 541 437 194 943 45 0 96 = 1387282984 := advance (by decide) h5 b_45_5
  have h7 : block 541 437 194 943 45 0 112 = 1544276352 := advance (by decide) h6 b_45_6
  have h8 : block 541 437 194 943 45 0 128 = 1662429599 := advance (by decide) h7 b_45_7
  have h9 : block 541 437 194 943 45 0 144 = 1728843056 := advance (by decide) h8 b_45_8
  have h10 : block 541 437 194 943 45 0 150 = 1737354746 := advance (by decide) h9 b_45_9
  exact h10
private theorem b_46_0 : block 541 437 194 943 46 0 16 = 272486490 := by decide +kernel
private theorem b_46_1 : block 541 437 194 943 46 16 32 = 256521007 := by decide +kernel
private theorem b_46_2 : block 541 437 194 943 46 32 48 = 239929199 := by decide +kernel
private theorem b_46_3 : block 541 437 194 943 46 48 64 = 222594842 := by decide +kernel
private theorem b_46_4 : block 541 437 194 943 46 64 80 = 204383735 := by decide +kernel
private theorem b_46_5 : block 541 437 194 943 46 80 96 = 183080417 := by decide +kernel
private theorem b_46_6 : block 541 437 194 943 46 96 112 = 153813672 := by decide +kernel
private theorem b_46_7 : block 541 437 194 943 46 112 128 = 113864559 := by decide +kernel
private theorem b_46_8 : block 541 437 194 943 46 128 144 = 60786401 := by decide +kernel
private theorem b_46_9 : block 541 437 194 943 46 144 149 = 5714830 := by decide +kernel
private theorem row_46 : row 541 437 194 943 46 = 1713175152 := by
  rw [row_eq_block 541 437 194 943 46]
  have h0 : block 541 437 194 943 46 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 46 0 16 = 272486490 := advance (by decide) h0 b_46_0
  have h2 : block 541 437 194 943 46 0 32 = 529007497 := advance (by decide) h1 b_46_1
  have h3 : block 541 437 194 943 46 0 48 = 768936696 := advance (by decide) h2 b_46_2
  have h4 : block 541 437 194 943 46 0 64 = 991531538 := advance (by decide) h3 b_46_3
  have h5 : block 541 437 194 943 46 0 80 = 1195915273 := advance (by decide) h4 b_46_4
  have h6 : block 541 437 194 943 46 0 96 = 1378995690 := advance (by decide) h5 b_46_5
  have h7 : block 541 437 194 943 46 0 112 = 1532809362 := advance (by decide) h6 b_46_6
  have h8 : block 541 437 194 943 46 0 128 = 1646673921 := advance (by decide) h7 b_46_7
  have h9 : block 541 437 194 943 46 0 144 = 1707460322 := advance (by decide) h8 b_46_8
  have h10 : block 541 437 194 943 46 0 149 = 1713175152 := advance (by decide) h9 b_46_9
  exact h10
private theorem b_47_0 : block 541 437 194 943 47 0 16 = 271668748 := by decide +kernel
private theorem b_47_1 : block 541 437 194 943 47 16 32 = 255558881 := by decide +kernel
private theorem b_47_2 : block 541 437 194 943 47 32 48 = 238768075 := by decide +kernel
private theorem b_47_3 : block 541 437 194 943 47 48 64 = 221180108 := by decide +kernel
private theorem b_47_4 : block 541 437 194 943 47 64 80 = 202643653 := by decide +kernel
private theorem b_47_5 : block 541 437 194 943 47 80 96 = 180712257 := by decide +kernel
private theorem b_47_6 : block 541 437 194 943 47 96 112 = 150545416 := by decide +kernel
private theorem b_47_7 : block 541 437 194 943 47 112 128 = 109466831 := by decide +kernel
private theorem b_47_8 : block 541 437 194 943 47 128 144 = 55029825 := by decide +kernel
private theorem b_47_9 : block 541 437 194 943 47 144 148 = 3453274 := by decide +kernel
private theorem row_47 : row 541 437 194 943 47 = 1689027068 := by
  rw [row_eq_block 541 437 194 943 47]
  have h0 : block 541 437 194 943 47 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 47 0 16 = 271668748 := advance (by decide) h0 b_47_0
  have h2 : block 541 437 194 943 47 0 32 = 527227629 := advance (by decide) h1 b_47_1
  have h3 : block 541 437 194 943 47 0 48 = 765995704 := advance (by decide) h2 b_47_2
  have h4 : block 541 437 194 943 47 0 64 = 987175812 := advance (by decide) h3 b_47_3
  have h5 : block 541 437 194 943 47 0 80 = 1189819465 := advance (by decide) h4 b_47_4
  have h6 : block 541 437 194 943 47 0 96 = 1370531722 := advance (by decide) h5 b_47_5
  have h7 : block 541 437 194 943 47 0 112 = 1521077138 := advance (by decide) h6 b_47_6
  have h8 : block 541 437 194 943 47 0 128 = 1630543969 := advance (by decide) h7 b_47_7
  have h9 : block 541 437 194 943 47 0 144 = 1685573794 := advance (by decide) h8 b_47_8
  have h10 : block 541 437 194 943 47 0 148 = 1689027068 := advance (by decide) h9 b_47_9
  exact h10
private theorem b_48_0 : block 541 437 194 943 48 0 16 = 270849070 := by decide +kernel
private theorem b_48_1 : block 541 437 194 943 48 16 32 = 254584579 := by decide +kernel
private theorem b_48_2 : block 541 437 194 943 48 32 48 = 237584535 := by decide +kernel
private theorem b_48_3 : block 541 437 194 943 48 48 64 = 219732718 := by decide +kernel
private theorem b_48_4 : block 541 437 194 943 48 64 80 = 200857039 := by decide +kernel
private theorem b_48_5 : block 541 437 194 943 48 80 96 = 178274225 := by decide +kernel
private theorem b_48_6 : block 541 437 194 943 48 96 112 = 147186808 := by decide +kernel
private theorem b_48_7 : block 541 437 194 943 48 112 128 = 104958271 := by decide +kernel
private theorem b_48_8 : block 541 437 194 943 48 128 144 = 49141937 := by decide +kernel
private theorem b_48_9 : block 541 437 194 943 48 144 147 = 1738902 := by decide +kernel
private theorem row_48 : row 541 437 194 943 48 = 1664908084 := by
  rw [row_eq_block 541 437 194 943 48]
  have h0 : block 541 437 194 943 48 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 48 0 16 = 270849070 := advance (by decide) h0 b_48_0
  have h2 : block 541 437 194 943 48 0 32 = 525433649 := advance (by decide) h1 b_48_1
  have h3 : block 541 437 194 943 48 0 48 = 763018184 := advance (by decide) h2 b_48_2
  have h4 : block 541 437 194 943 48 0 64 = 982750902 := advance (by decide) h3 b_48_3
  have h5 : block 541 437 194 943 48 0 80 = 1183607941 := advance (by decide) h4 b_48_4
  have h6 : block 541 437 194 943 48 0 96 = 1361882166 := advance (by decide) h5 b_48_5
  have h7 : block 541 437 194 943 48 0 112 = 1509068974 := advance (by decide) h6 b_48_6
  have h8 : block 541 437 194 943 48 0 128 = 1614027245 := advance (by decide) h7 b_48_7
  have h9 : block 541 437 194 943 48 0 144 = 1663169182 := advance (by decide) h8 b_48_8
  have h10 : block 541 437 194 943 48 0 147 = 1664908084 := advance (by decide) h9 b_48_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (45 + r)) 4 = 6804465050 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (45 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (45 + r)) 1 = 1737354746 := advanceRow h0 row_45
  have h2 : sumTo (fun r => row 541 437 194 943 (45 + r)) 2 = 3450529898 := advanceRow h1 row_46
  have h3 : sumTo (fun r => row 541 437 194 943 (45 + r)) 3 = 5139556966 := advanceRow h2 row_47
  have h4 : sumTo (fun r => row 541 437 194 943 (45 + r)) 4 = 6804465050 := advanceRow h3 row_48
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank22
