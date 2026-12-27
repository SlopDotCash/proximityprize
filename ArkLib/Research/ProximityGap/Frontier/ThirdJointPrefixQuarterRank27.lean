/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 67..72 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank27
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_67_0 : block 541 437 194 943 67 0 16 = 253119828 := by decide +kernel
private theorem b_67_1 : block 541 437 194 943 67 16 32 = 231971881 := by decide +kernel
private theorem b_67_2 : block 541 437 194 943 67 32 48 = 209050715 := by decide +kernel
private theorem b_67_3 : block 541 437 194 943 67 48 64 = 184214840 := by decide +kernel
private theorem b_67_4 : block 541 437 194 943 67 64 80 = 154851407 := by decide +kernel
private theorem b_67_5 : block 541 437 194 943 67 80 96 = 115268545 := by decide +kernel
private theorem b_67_6 : block 541 437 194 943 67 96 112 = 62633096 := by decide +kernel
private theorem b_67_7 : block 541 437 194 943 67 112 119 = 6978548 := by decide +kernel
private theorem row_67 : row 541 437 194 943 67 = 1218088860 := by
  rw [row_eq_block 541 437 194 943 67]
  have h0 : block 541 437 194 943 67 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 67 0 16 = 253119828 := advance (by decide) h0 b_67_0
  have h2 : block 541 437 194 943 67 0 32 = 485091709 := advance (by decide) h1 b_67_1
  have h3 : block 541 437 194 943 67 0 48 = 694142424 := advance (by decide) h2 b_67_2
  have h4 : block 541 437 194 943 67 0 64 = 878357264 := advance (by decide) h3 b_67_3
  have h5 : block 541 437 194 943 67 0 80 = 1033208671 := advance (by decide) h4 b_67_4
  have h6 : block 541 437 194 943 67 0 96 = 1148477216 := advance (by decide) h5 b_67_5
  have h7 : block 541 437 194 943 67 0 112 = 1211110312 := advance (by decide) h6 b_67_6
  have h8 : block 541 437 194 943 67 0 119 = 1218088860 := advance (by decide) h7 b_67_7
  exact h8
private theorem b_68_0 : block 541 437 194 943 68 0 16 = 251979190 := by decide +kernel
private theorem b_68_1 : block 541 437 194 943 68 16 32 = 230471819 := by decide +kernel
private theorem b_68_2 : block 541 437 194 943 68 32 48 = 207136615 := by decide +kernel
private theorem b_68_3 : block 541 437 194 943 68 48 64 = 181817498 := by decide +kernel
private theorem b_68_4 : block 541 437 194 943 68 64 80 = 151631839 := by decide +kernel
private theorem b_68_5 : block 541 437 194 943 68 80 96 = 110929745 := by decide +kernel
private theorem b_68_6 : block 541 437 194 943 68 96 112 = 56945688 := by decide +kernel
private theorem b_68_7 : block 541 437 194 943 68 112 117 = 4304655 := by decide +kernel
private theorem row_68 : row 541 437 194 943 68 = 1195217049 := by
  rw [row_eq_block 541 437 194 943 68]
  have h0 : block 541 437 194 943 68 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 68 0 16 = 251979190 := advance (by decide) h0 b_68_0
  have h2 : block 541 437 194 943 68 0 32 = 482451009 := advance (by decide) h1 b_68_1
  have h3 : block 541 437 194 943 68 0 48 = 689587624 := advance (by decide) h2 b_68_2
  have h4 : block 541 437 194 943 68 0 64 = 871405122 := advance (by decide) h3 b_68_3
  have h5 : block 541 437 194 943 68 0 80 = 1023036961 := advance (by decide) h4 b_68_4
  have h6 : block 541 437 194 943 68 0 96 = 1133966706 := advance (by decide) h5 b_68_5
  have h7 : block 541 437 194 943 68 0 112 = 1190912394 := advance (by decide) h6 b_68_6
  have h8 : block 541 437 194 943 68 0 117 = 1195217049 := advance (by decide) h7 b_68_7
  exact h8
private theorem b_69_0 : block 541 437 194 943 69 0 16 = 250808392 := by decide +kernel
private theorem b_69_1 : block 541 437 194 943 69 16 32 = 228931357 := by decide +kernel
private theorem b_69_2 : block 541 437 194 943 69 32 48 = 205171875 := by decide +kernel
private theorem b_69_3 : block 541 437 194 943 69 48 64 = 179352144 := by decide +kernel
private theorem b_69_4 : block 541 437 194 943 69 64 80 = 148311263 := by decide +kernel
private theorem b_69_5 : block 541 437 194 943 69 80 96 = 106467409 := by decide +kernel
private theorem b_69_6 : block 541 437 194 943 69 96 112 = 51112216 := by decide +kernel
private theorem b_69_7 : block 541 437 194 943 69 112 116 = 2312485 := by decide +kernel
private theorem row_69 : row 541 437 194 943 69 = 1172467141 := by
  rw [row_eq_block 541 437 194 943 69]
  have h0 : block 541 437 194 943 69 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 69 0 16 = 250808392 := advance (by decide) h0 b_69_0
  have h2 : block 541 437 194 943 69 0 32 = 479739749 := advance (by decide) h1 b_69_1
  have h3 : block 541 437 194 943 69 0 48 = 684911624 := advance (by decide) h2 b_69_2
  have h4 : block 541 437 194 943 69 0 64 = 864263768 := advance (by decide) h3 b_69_3
  have h5 : block 541 437 194 943 69 0 80 = 1012575031 := advance (by decide) h4 b_69_4
  have h6 : block 541 437 194 943 69 0 96 = 1119042440 := advance (by decide) h5 b_69_5
  have h7 : block 541 437 194 943 69 0 112 = 1170154656 := advance (by decide) h6 b_69_6
  have h8 : block 541 437 194 943 69 0 116 = 1172467141 := advance (by decide) h7 b_69_7
  exact h8
private theorem b_70_0 : block 541 437 194 943 70 0 16 = 249606090 := by decide +kernel
private theorem b_70_1 : block 541 437 194 943 70 16 32 = 227349151 := by decide +kernel
private theorem b_70_2 : block 541 437 194 943 70 32 48 = 203155151 := by decide +kernel
private theorem b_70_3 : block 541 437 194 943 70 48 64 = 176820114 := by decide +kernel
private theorem b_70_4 : block 541 437 194 943 70 64 80 = 144899311 := by decide +kernel
private theorem b_70_5 : block 541 437 194 943 70 80 96 = 101893217 := by decide +kernel
private theorem b_70_6 : block 541 437 194 943 70 96 112 = 45146408 := by decide +kernel
private theorem b_70_7 : block 541 437 194 943 70 112 114 = 873739 := by decide +kernel
private theorem row_70 : row 541 437 194 943 70 = 1149743181 := by
  rw [row_eq_block 541 437 194 943 70]
  have h0 : block 541 437 194 943 70 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 70 0 16 = 249606090 := advance (by decide) h0 b_70_0
  have h2 : block 541 437 194 943 70 0 32 = 476955241 := advance (by decide) h1 b_70_1
  have h3 : block 541 437 194 943 70 0 48 = 680110392 := advance (by decide) h2 b_70_2
  have h4 : block 541 437 194 943 70 0 64 = 856930506 := advance (by decide) h3 b_70_3
  have h5 : block 541 437 194 943 70 0 80 = 1001829817 := advance (by decide) h4 b_70_4
  have h6 : block 541 437 194 943 70 0 96 = 1103723034 := advance (by decide) h5 b_70_5
  have h7 : block 541 437 194 943 70 0 112 = 1148869442 := advance (by decide) h6 b_70_6
  have h8 : block 541 437 194 943 70 0 114 = 1149743181 := advance (by decide) h7 b_70_7
  exact h8
private theorem b_71_0 : block 541 437 194 943 71 0 16 = 248370940 := by decide +kernel
private theorem b_71_1 : block 541 437 194 943 71 16 32 = 225723857 := by decide +kernel
private theorem b_71_2 : block 541 437 194 943 71 32 48 = 201085099 := by decide +kernel
private theorem b_71_3 : block 541 437 194 943 71 48 64 = 174214942 := by decide +kernel
private theorem b_71_4 : block 541 437 194 943 71 64 80 = 141382127 := by decide +kernel
private theorem b_71_5 : block 541 437 194 943 71 80 96 = 97191265 := by decide +kernel
private theorem b_71_6 : block 541 437 194 943 71 96 112 = 39030312 := by decide +kernel
private theorem b_71_7 : block 541 437 194 943 71 112 113 = 146611 := by decide +kernel
private theorem row_71 : row 541 437 194 943 71 = 1127145153 := by
  rw [row_eq_block 541 437 194 943 71]
  have h0 : block 541 437 194 943 71 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 71 0 16 = 248370940 := advance (by decide) h0 b_71_0
  have h2 : block 541 437 194 943 71 0 32 = 474094797 := advance (by decide) h1 b_71_1
  have h3 : block 541 437 194 943 71 0 48 = 675179896 := advance (by decide) h2 b_71_2
  have h4 : block 541 437 194 943 71 0 64 = 849394838 := advance (by decide) h3 b_71_3
  have h5 : block 541 437 194 943 71 0 80 = 990776965 := advance (by decide) h4 b_71_4
  have h6 : block 541 437 194 943 71 0 96 = 1087968230 := advance (by decide) h5 b_71_5
  have h7 : block 541 437 194 943 71 0 112 = 1126998542 := advance (by decide) h6 b_71_6
  have h8 : block 541 437 194 943 71 0 113 = 1127145153 := advance (by decide) h7 b_71_7
  exact h8
private theorem b_72_0 : block 541 437 194 943 72 0 16 = 247101598 := by decide +kernel
private theorem b_72_1 : block 541 437 194 943 72 16 32 = 224054131 := by decide +kernel
private theorem b_72_2 : block 541 437 194 943 72 32 48 = 198960375 := by decide +kernel
private theorem b_72_3 : block 541 437 194 943 72 48 64 = 171538978 := by decide +kernel
private theorem b_72_4 : block 541 437 194 943 72 64 80 = 137769727 := by decide +kernel
private theorem b_72_5 : block 541 437 194 943 72 80 96 = 92373617 := by decide +kernel
private theorem b_72_6 : block 541 437 194 943 72 96 111 = 32778040 := by decide +kernel
private theorem row_72 : row 541 437 194 943 72 = 1104576466 := by
  rw [row_eq_block 541 437 194 943 72]
  have h0 : block 541 437 194 943 72 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 72 0 16 = 247101598 := advance (by decide) h0 b_72_0
  have h2 : block 541 437 194 943 72 0 32 = 471155729 := advance (by decide) h1 b_72_1
  have h3 : block 541 437 194 943 72 0 48 = 670116104 := advance (by decide) h2 b_72_2
  have h4 : block 541 437 194 943 72 0 64 = 841655082 := advance (by decide) h3 b_72_3
  have h5 : block 541 437 194 943 72 0 80 = 979424809 := advance (by decide) h4 b_72_4
  have h6 : block 541 437 194 943 72 0 96 = 1071798426 := advance (by decide) h5 b_72_5
  have h7 : block 541 437 194 943 72 0 111 = 1104576466 := advance (by decide) h6 b_72_6
  exact h7

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (67 + r)) 6 = 6967237850 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (67 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (67 + r)) 1 = 1218088860 := advanceRow h0 row_67
  have h2 : sumTo (fun r => row 541 437 194 943 (67 + r)) 2 = 2413305909 := advanceRow h1 row_68
  have h3 : sumTo (fun r => row 541 437 194 943 (67 + r)) 3 = 3585773050 := advanceRow h2 row_69
  have h4 : sumTo (fun r => row 541 437 194 943 (67 + r)) 4 = 4735516231 := advanceRow h3 row_70
  have h5 : sumTo (fun r => row 541 437 194 943 (67 + r)) 5 = 5862661384 := advanceRow h4 row_71
  have h6 : sumTo (fun r => row 541 437 194 943 (67 + r)) 6 = 6967237850 := advanceRow h5 row_72
  exact h6

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank27
