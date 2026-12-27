/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 46..47 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank36
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_46_0 : block 530 525 231 1220 46 0 16 = 287324683 := by decide +kernel
private theorem b_46_1 : block 530 525 231 1220 46 16 32 = 271265112 := by decide +kernel
private theorem b_46_2 : block 530 525 231 1220 46 32 48 = 256301357 := by decide +kernel
private theorem b_46_3 : block 530 525 231 1220 46 48 64 = 242316939 := by decide +kernel
private theorem b_46_4 : block 530 525 231 1220 46 64 80 = 229195544 := by decide +kernel
private theorem b_46_5 : block 530 525 231 1220 46 80 96 = 216920862 := by decide +kernel
private theorem b_46_6 : block 530 525 231 1220 46 96 112 = 205042279 := by decide +kernel
private theorem b_46_7 : block 530 525 231 1220 46 112 128 = 189894361 := by decide +kernel
private theorem b_46_8 : block 530 525 231 1220 46 128 144 = 168706208 := by decide +kernel
private theorem b_46_9 : block 530 525 231 1220 46 144 160 = 139031143 := by decide +kernel
private theorem b_46_10 : block 530 525 231 1220 46 160 176 = 98422429 := by decide +kernel
private theorem b_46_11 : block 530 525 231 1220 46 176 186 = 35046840 := by decide +kernel
private theorem row_46 : row 530 525 231 1220 46 = 2339467757 := by
  rw [row_eq_block 530 525 231 1220 46]
  have h0 : block 530 525 231 1220 46 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 46 0 16 = 287324683 := advance (by decide) h0 b_46_0
  have h2 : block 530 525 231 1220 46 0 32 = 558589795 := advance (by decide) h1 b_46_1
  have h3 : block 530 525 231 1220 46 0 48 = 814891152 := advance (by decide) h2 b_46_2
  have h4 : block 530 525 231 1220 46 0 64 = 1057208091 := advance (by decide) h3 b_46_3
  have h5 : block 530 525 231 1220 46 0 80 = 1286403635 := advance (by decide) h4 b_46_4
  have h6 : block 530 525 231 1220 46 0 96 = 1503324497 := advance (by decide) h5 b_46_5
  have h7 : block 530 525 231 1220 46 0 112 = 1708366776 := advance (by decide) h6 b_46_6
  have h8 : block 530 525 231 1220 46 0 128 = 1898261137 := advance (by decide) h7 b_46_7
  have h9 : block 530 525 231 1220 46 0 144 = 2066967345 := advance (by decide) h8 b_46_8
  have h10 : block 530 525 231 1220 46 0 160 = 2205998488 := advance (by decide) h9 b_46_9
  have h11 : block 530 525 231 1220 46 0 176 = 2304420917 := advance (by decide) h10 b_46_10
  have h12 : block 530 525 231 1220 46 0 186 = 2339467757 := advance (by decide) h11 b_46_11
  exact h12
private theorem b_47_0 : block 530 525 231 1220 47 0 16 = 285919863 := by decide +kernel
private theorem b_47_1 : block 530 525 231 1220 47 16 32 = 270038810 := by decide +kernel
private theorem b_47_2 : block 530 525 231 1220 47 32 48 = 255198959 := by decide +kernel
private theorem b_47_3 : block 530 525 231 1220 47 48 64 = 241283831 := by decide +kernel
private theorem b_47_4 : block 530 525 231 1220 47 64 80 = 228177114 := by decide +kernel
private theorem b_47_5 : block 530 525 231 1220 47 80 96 = 215860879 := by decide +kernel
private theorem b_47_6 : block 530 525 231 1220 47 96 112 = 203757543 := by decide +kernel
private theorem b_47_7 : block 530 525 231 1220 47 112 128 = 188130393 := by decide +kernel
private theorem b_47_8 : block 530 525 231 1220 47 128 144 = 166233632 := by decide +kernel
private theorem b_47_9 : block 530 525 231 1220 47 144 160 = 135620583 := by decide +kernel
private theorem b_47_10 : block 530 525 231 1220 47 160 176 = 93844509 := by decide +kernel
private theorem b_47_11 : block 530 525 231 1220 47 176 185 = 29419095 := by decide +kernel
private theorem row_47 : row 530 525 231 1220 47 = 2313485211 := by
  rw [row_eq_block 530 525 231 1220 47]
  have h0 : block 530 525 231 1220 47 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 47 0 16 = 285919863 := advance (by decide) h0 b_47_0
  have h2 : block 530 525 231 1220 47 0 32 = 555958673 := advance (by decide) h1 b_47_1
  have h3 : block 530 525 231 1220 47 0 48 = 811157632 := advance (by decide) h2 b_47_2
  have h4 : block 530 525 231 1220 47 0 64 = 1052441463 := advance (by decide) h3 b_47_3
  have h5 : block 530 525 231 1220 47 0 80 = 1280618577 := advance (by decide) h4 b_47_4
  have h6 : block 530 525 231 1220 47 0 96 = 1496479456 := advance (by decide) h5 b_47_5
  have h7 : block 530 525 231 1220 47 0 112 = 1700236999 := advance (by decide) h6 b_47_6
  have h8 : block 530 525 231 1220 47 0 128 = 1888367392 := advance (by decide) h7 b_47_7
  have h9 : block 530 525 231 1220 47 0 144 = 2054601024 := advance (by decide) h8 b_47_8
  have h10 : block 530 525 231 1220 47 0 160 = 2190221607 := advance (by decide) h9 b_47_9
  have h11 : block 530 525 231 1220 47 0 176 = 2284066116 := advance (by decide) h10 b_47_10
  have h12 : block 530 525 231 1220 47 0 185 = 2313485211 := advance (by decide) h11 b_47_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (46 + r)) 2 = 4652952968 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (46 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (46 + r)) 1 = 2339467757 := advanceRow h0 row_46
  have h2 : sumTo (fun r => row 530 525 231 1220 (46 + r)) 2 = 4652952968 := advanceRow h1 row_47
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank36
