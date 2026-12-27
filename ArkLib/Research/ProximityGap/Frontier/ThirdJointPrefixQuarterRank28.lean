/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 73..80 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank28
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_73_0 : block 541 437 194 943 73 0 16 = 245796720 := by decide +kernel
private theorem b_73_1 : block 541 437 194 943 73 16 32 = 222338629 := by decide +kernel
private theorem b_73_2 : block 541 437 194 943 73 32 48 = 196779635 := by decide +kernel
private theorem b_73_3 : block 541 437 194 943 73 48 64 = 168784562 := by decide +kernel
private theorem b_73_4 : block 541 437 194 943 73 64 80 = 134047871 := by decide +kernel
private theorem b_73_5 : block 541 437 194 943 73 80 96 = 87423985 := by decide +kernel
private theorem b_73_6 : block 541 437 194 943 73 96 110 = 26966950 := by decide +kernel
private theorem row_73 : row 541 437 194 943 73 = 1082138352 := by
  rw [row_eq_block 541 437 194 943 73]
  have h0 : block 541 437 194 943 73 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 73 0 16 = 245796720 := advance (by decide) h0 b_73_0
  have h2 : block 541 437 194 943 73 0 32 = 468135349 := advance (by decide) h1 b_73_1
  have h3 : block 541 437 194 943 73 0 48 = 664914984 := advance (by decide) h2 b_73_2
  have h4 : block 541 437 194 943 73 0 64 = 833699546 := advance (by decide) h3 b_73_3
  have h5 : block 541 437 194 943 73 0 80 = 967747417 := advance (by decide) h4 b_73_4
  have h6 : block 541 437 194 943 73 0 96 = 1055171402 := advance (by decide) h5 b_73_5
  have h7 : block 541 437 194 943 73 0 110 = 1082138352 := advance (by decide) h6 b_73_6
  exact h7
private theorem b_74_0 : block 541 437 194 943 74 0 16 = 244454962 := by decide +kernel
private theorem b_74_1 : block 541 437 194 943 74 16 32 = 220576007 := by decide +kernel
private theorem b_74_2 : block 541 437 194 943 74 32 48 = 194541535 := by decide +kernel
private theorem b_74_3 : block 541 437 194 943 74 48 64 = 165955112 := by decide +kernel
private theorem b_74_4 : block 541 437 194 943 74 64 80 = 130226959 := by decide +kernel
private theorem b_74_5 : block 541 437 194 943 74 80 96 = 82354817 := by decide +kernel
private theorem b_74_6 : block 541 437 194 943 74 96 108 = 21624174 := by decide +kernel
private theorem row_74 : row 541 437 194 943 74 = 1059733566 := by
  rw [row_eq_block 541 437 194 943 74]
  have h0 : block 541 437 194 943 74 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 74 0 16 = 244454962 := advance (by decide) h0 b_74_0
  have h2 : block 541 437 194 943 74 0 32 = 465030969 := advance (by decide) h1 b_74_1
  have h3 : block 541 437 194 943 74 0 48 = 659572504 := advance (by decide) h2 b_74_2
  have h4 : block 541 437 194 943 74 0 64 = 825527616 := advance (by decide) h3 b_74_3
  have h5 : block 541 437 194 943 74 0 80 = 955754575 := advance (by decide) h4 b_74_4
  have h6 : block 541 437 194 943 74 0 96 = 1038109392 := advance (by decide) h5 b_74_5
  have h7 : block 541 437 194 943 74 0 108 = 1059733566 := advance (by decide) h6 b_74_6
  exact h7
private theorem b_75_0 : block 541 437 194 943 75 0 16 = 243074980 := by decide +kernel
private theorem b_75_1 : block 541 437 194 943 75 16 32 = 218764921 := by decide +kernel
private theorem b_75_2 : block 541 437 194 943 75 32 48 = 192244731 := by decide +kernel
private theorem b_75_3 : block 541 437 194 943 75 48 64 = 163041720 := by decide +kernel
private theorem b_75_4 : block 541 437 194 943 75 64 80 = 126292367 := by decide +kernel
private theorem b_75_5 : block 541 437 194 943 75 80 96 = 77149441 := by decide +kernel
private theorem b_75_6 : block 541 437 194 943 75 96 107 = 16896446 := by decide +kernel
private theorem row_75 : row 541 437 194 943 75 = 1037464606 := by
  rw [row_eq_block 541 437 194 943 75]
  have h0 : block 541 437 194 943 75 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 75 0 16 = 243074980 := advance (by decide) h0 b_75_0
  have h2 : block 541 437 194 943 75 0 32 = 461839901 := advance (by decide) h1 b_75_1
  have h3 : block 541 437 194 943 75 0 48 = 654084632 := advance (by decide) h2 b_75_2
  have h4 : block 541 437 194 943 75 0 64 = 817126352 := advance (by decide) h3 b_75_3
  have h5 : block 541 437 194 943 75 0 80 = 943418719 := advance (by decide) h4 b_75_4
  have h6 : block 541 437 194 943 75 0 96 = 1020568160 := advance (by decide) h5 b_75_5
  have h7 : block 541 437 194 943 75 0 107 = 1037464606 := advance (by decide) h6 b_75_6
  exact h7
private theorem b_76_0 : block 541 437 194 943 76 0 16 = 241655430 := by decide +kernel
private theorem b_76_1 : block 541 437 194 943 76 16 32 = 216904027 := by decide +kernel
private theorem b_76_2 : block 541 437 194 943 76 32 48 = 189887879 := by decide +kernel
private theorem b_76_3 : block 541 437 194 943 76 48 64 = 160048926 := by decide +kernel
private theorem b_76_4 : block 541 437 194 943 76 64 80 = 122254879 := by decide +kernel
private theorem b_76_5 : block 541 437 194 943 76 80 96 = 71820689 := by decide +kernel
private theorem b_76_6 : block 541 437 194 943 76 96 105 = 12661725 := by decide +kernel
private theorem row_76 : row 541 437 194 943 76 = 1015233555 := by
  rw [row_eq_block 541 437 194 943 76]
  have h0 : block 541 437 194 943 76 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 76 0 16 = 241655430 := advance (by decide) h0 b_76_0
  have h2 : block 541 437 194 943 76 0 32 = 458559457 := advance (by decide) h1 b_76_1
  have h3 : block 541 437 194 943 76 0 48 = 648447336 := advance (by decide) h2 b_76_2
  have h4 : block 541 437 194 943 76 0 64 = 808496262 := advance (by decide) h3 b_76_3
  have h5 : block 541 437 194 943 76 0 80 = 930751141 := advance (by decide) h4 b_76_4
  have h6 : block 541 437 194 943 76 0 96 = 1002571830 := advance (by decide) h5 b_76_5
  have h7 : block 541 437 194 943 76 0 105 = 1015233555 := advance (by decide) h6 b_76_6
  exact h7
private theorem b_77_0 : block 541 437 194 943 77 0 16 = 240194968 := by decide +kernel
private theorem b_77_1 : block 541 437 194 943 77 16 32 = 214991981 := by decide +kernel
private theorem b_77_2 : block 541 437 194 943 77 32 48 = 187469635 := by decide +kernel
private theorem b_77_3 : block 541 437 194 943 77 48 64 = 156966520 := by decide +kernel
private theorem b_77_4 : block 541 437 194 943 77 64 80 = 118099487 := by decide +kernel
private theorem b_77_5 : block 541 437 194 943 77 80 96 = 66351505 := by decide +kernel
private theorem b_77_6 : block 541 437 194 943 77 96 104 = 9070099 := by decide +kernel
private theorem row_77 : row 541 437 194 943 77 = 993144195 := by
  rw [row_eq_block 541 437 194 943 77]
  have h0 : block 541 437 194 943 77 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 77 0 16 = 240194968 := advance (by decide) h0 b_77_0
  have h2 : block 541 437 194 943 77 0 32 = 455186949 := advance (by decide) h1 b_77_1
  have h3 : block 541 437 194 943 77 0 48 = 642656584 := advance (by decide) h2 b_77_2
  have h4 : block 541 437 194 943 77 0 64 = 799623104 := advance (by decide) h3 b_77_3
  have h5 : block 541 437 194 943 77 0 80 = 917722591 := advance (by decide) h4 b_77_4
  have h6 : block 541 437 194 943 77 0 96 = 984074096 := advance (by decide) h5 b_77_5
  have h7 : block 541 437 194 943 77 0 104 = 993144195 := advance (by decide) h6 b_77_6
  exact h7
private theorem b_78_0 : block 541 437 194 943 78 0 16 = 238692250 := by decide +kernel
private theorem b_78_1 : block 541 437 194 943 78 16 32 = 213027439 := by decide +kernel
private theorem b_78_2 : block 541 437 194 943 78 32 48 = 184988655 := by decide +kernel
private theorem b_78_3 : block 541 437 194 943 78 48 64 = 153800218 := by decide +kernel
private theorem b_78_4 : block 541 437 194 943 78 64 80 = 113837359 := by decide +kernel
private theorem b_78_5 : block 541 437 194 943 78 80 96 = 60755105 := by decide +kernel
private theorem b_78_6 : block 541 437 194 943 78 96 102 = 5996893 := by decide +kernel
private theorem row_78 : row 541 437 194 943 78 = 971097919 := by
  rw [row_eq_block 541 437 194 943 78]
  have h0 : block 541 437 194 943 78 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 78 0 16 = 238692250 := advance (by decide) h0 b_78_0
  have h2 : block 541 437 194 943 78 0 32 = 451719689 := advance (by decide) h1 b_78_1
  have h3 : block 541 437 194 943 78 0 48 = 636708344 := advance (by decide) h2 b_78_2
  have h4 : block 541 437 194 943 78 0 64 = 790508562 := advance (by decide) h3 b_78_3
  have h5 : block 541 437 194 943 78 0 80 = 904345921 := advance (by decide) h4 b_78_4
  have h6 : block 541 437 194 943 78 0 96 = 965101026 := advance (by decide) h5 b_78_5
  have h7 : block 541 437 194 943 78 0 102 = 971097919 := advance (by decide) h6 b_78_6
  exact h7
private theorem b_79_0 : block 541 437 194 943 79 0 16 = 237145932 := by decide +kernel
private theorem b_79_1 : block 541 437 194 943 79 16 32 = 211009057 := by decide +kernel
private theorem b_79_2 : block 541 437 194 943 79 32 48 = 182443595 := by decide +kernel
private theorem b_79_3 : block 541 437 194 943 79 48 64 = 150538454 := by decide +kernel
private theorem b_79_4 : block 541 437 194 943 79 64 80 = 109453103 := by decide +kernel
private theorem b_79_5 : block 541 437 194 943 79 80 96 = 55014049 := by decide +kernel
private theorem b_79_6 : block 541 437 194 943 79 96 101 = 3595621 := by decide +kernel
private theorem row_79 : row 541 437 194 943 79 = 949199811 := by
  rw [row_eq_block 541 437 194 943 79]
  have h0 : block 541 437 194 943 79 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 79 0 16 = 237145932 := advance (by decide) h0 b_79_0
  have h2 : block 541 437 194 943 79 0 32 = 448154989 := advance (by decide) h1 b_79_1
  have h3 : block 541 437 194 943 79 0 48 = 630598584 := advance (by decide) h2 b_79_2
  have h4 : block 541 437 194 943 79 0 64 = 781137038 := advance (by decide) h3 b_79_3
  have h5 : block 541 437 194 943 79 0 80 = 890590141 := advance (by decide) h4 b_79_4
  have h6 : block 541 437 194 943 79 0 96 = 945604190 := advance (by decide) h5 b_79_5
  have h7 : block 541 437 194 943 79 0 101 = 949199811 := advance (by decide) h6 b_79_6
  exact h7
private theorem b_80_0 : block 541 437 194 943 80 0 16 = 235554670 := by decide +kernel
private theorem b_80_1 : block 541 437 194 943 80 16 32 = 208935491 := by decide +kernel
private theorem b_80_2 : block 541 437 194 943 80 32 48 = 179833111 := by decide +kernel
private theorem b_80_3 : block 541 437 194 943 80 48 64 = 147188174 := by decide +kernel
private theorem b_80_4 : block 541 437 194 943 80 64 80 = 104958271 := by decide +kernel
private theorem b_80_5 : block 541 437 194 943 80 80 96 = 49141937 := by decide +kernel
private theorem b_80_6 : block 541 437 194 943 80 96 99 = 1738902 := by decide +kernel
private theorem row_80 : row 541 437 194 943 80 = 927350556 := by
  rw [row_eq_block 541 437 194 943 80]
  have h0 : block 541 437 194 943 80 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 80 0 16 = 235554670 := advance (by decide) h0 b_80_0
  have h2 : block 541 437 194 943 80 0 32 = 444490161 := advance (by decide) h1 b_80_1
  have h3 : block 541 437 194 943 80 0 48 = 624323272 := advance (by decide) h2 b_80_2
  have h4 : block 541 437 194 943 80 0 64 = 771511446 := advance (by decide) h3 b_80_3
  have h5 : block 541 437 194 943 80 0 80 = 876469717 := advance (by decide) h4 b_80_4
  have h6 : block 541 437 194 943 80 0 96 = 925611654 := advance (by decide) h5 b_80_5
  have h7 : block 541 437 194 943 80 0 99 = 927350556 := advance (by decide) h6 b_80_6
  exact h7

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (73 + r)) 8 = 8035362560 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (73 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (73 + r)) 1 = 1082138352 := advanceRow h0 row_73
  have h2 : sumTo (fun r => row 541 437 194 943 (73 + r)) 2 = 2141871918 := advanceRow h1 row_74
  have h3 : sumTo (fun r => row 541 437 194 943 (73 + r)) 3 = 3179336524 := advanceRow h2 row_75
  have h4 : sumTo (fun r => row 541 437 194 943 (73 + r)) 4 = 4194570079 := advanceRow h3 row_76
  have h5 : sumTo (fun r => row 541 437 194 943 (73 + r)) 5 = 5187714274 := advanceRow h4 row_77
  have h6 : sumTo (fun r => row 541 437 194 943 (73 + r)) 6 = 6158812193 := advanceRow h5 row_78
  have h7 : sumTo (fun r => row 541 437 194 943 (73 + r)) 7 = 7108012004 := advanceRow h6 row_79
  have h8 : sumTo (fun r => row 541 437 194 943 (73 + r)) 8 = 8035362560 := advanceRow h7 row_80
  exact h8

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank28
