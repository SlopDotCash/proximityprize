/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 104..112 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank52
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_104_0 : block 530 525 231 1220 104 0 16 = 230706243 := by decide +kernel
private theorem b_104_1 : block 530 525 231 1220 104 16 32 = 208073996 := by decide +kernel
private theorem b_104_2 : block 530 525 231 1220 104 32 48 = 183369953 := by decide +kernel
private theorem b_104_3 : block 530 525 231 1220 104 48 64 = 156159625 := by decide +kernel
private theorem b_104_4 : block 530 525 231 1220 104 64 80 = 121803673 := by decide +kernel
private theorem b_104_5 : block 530 525 231 1220 104 80 96 = 75494752 := by decide +kernel
private theorem b_104_6 : block 530 525 231 1220 104 96 107 = 17629832 := by decide +kernel
private theorem row_104 : row 530 525 231 1220 104 = 993238074 := by
  rw [row_eq_block 530 525 231 1220 104]
  have h0 : block 530 525 231 1220 104 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 104 0 16 = 230706243 := advance (by decide) h0 b_104_0
  have h2 : block 530 525 231 1220 104 0 32 = 438780239 := advance (by decide) h1 b_104_1
  have h3 : block 530 525 231 1220 104 0 48 = 622150192 := advance (by decide) h2 b_104_2
  have h4 : block 530 525 231 1220 104 0 64 = 778309817 := advance (by decide) h3 b_104_3
  have h5 : block 530 525 231 1220 104 0 80 = 900113490 := advance (by decide) h4 b_104_4
  have h6 : block 530 525 231 1220 104 0 96 = 975608242 := advance (by decide) h5 b_104_5
  have h7 : block 530 525 231 1220 104 0 107 = 993238074 := advance (by decide) h6 b_104_6
  exact h7
private theorem b_105_0 : block 530 525 231 1220 105 0 16 = 229407215 := by decide +kernel
private theorem b_105_1 : block 530 525 231 1220 105 16 32 = 206359566 := by decide +kernel
private theorem b_105_2 : block 530 525 231 1220 105 32 48 = 181185507 := by decide +kernel
private theorem b_105_3 : block 530 525 231 1220 105 48 64 = 153368334 := by decide +kernel
private theorem b_105_4 : block 530 525 231 1220 105 64 80 = 118006873 := by decide +kernel
private theorem b_105_5 : block 530 525 231 1220 105 80 96 = 70446624 := by decide +kernel
private theorem b_105_6 : block 530 525 231 1220 105 96 106 = 13456491 := by decide +kernel
private theorem row_105 : row 530 525 231 1220 105 = 972230610 := by
  rw [row_eq_block 530 525 231 1220 105]
  have h0 : block 530 525 231 1220 105 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 105 0 16 = 229407215 := advance (by decide) h0 b_105_0
  have h2 : block 530 525 231 1220 105 0 32 = 435766781 := advance (by decide) h1 b_105_1
  have h3 : block 530 525 231 1220 105 0 48 = 616952288 := advance (by decide) h2 b_105_2
  have h4 : block 530 525 231 1220 105 0 64 = 770320622 := advance (by decide) h3 b_105_3
  have h5 : block 530 525 231 1220 105 0 80 = 888327495 := advance (by decide) h4 b_105_4
  have h6 : block 530 525 231 1220 105 0 96 = 958774119 := advance (by decide) h5 b_105_5
  have h7 : block 530 525 231 1220 105 0 106 = 972230610 := advance (by decide) h6 b_105_6
  exact h7
private theorem b_106_0 : block 530 525 231 1220 106 0 16 = 228070363 := by decide +kernel
private theorem b_106_1 : block 530 525 231 1220 106 16 32 = 204597072 := by decide +kernel
private theorem b_106_2 : block 530 525 231 1220 106 32 48 = 178942757 := by decide +kernel
private theorem b_106_3 : block 530 525 231 1220 106 48 64 = 150499039 := by decide +kernel
private theorem b_106_4 : block 530 525 231 1220 106 64 80 = 114108889 := by decide +kernel
private theorem b_106_5 : block 530 525 231 1220 106 80 96 = 65276832 := by decide +kernel
private theorem b_106_6 : block 530 525 231 1220 106 96 104 = 9762768 := by decide +kernel
private theorem row_106 : row 530 525 231 1220 106 = 951257720 := by
  rw [row_eq_block 530 525 231 1220 106]
  have h0 : block 530 525 231 1220 106 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 106 0 16 = 228070363 := advance (by decide) h0 b_106_0
  have h2 : block 530 525 231 1220 106 0 32 = 432667435 := advance (by decide) h1 b_106_1
  have h3 : block 530 525 231 1220 106 0 48 = 611610192 := advance (by decide) h2 b_106_2
  have h4 : block 530 525 231 1220 106 0 64 = 762109231 := advance (by decide) h3 b_106_3
  have h5 : block 530 525 231 1220 106 0 80 = 876218120 := advance (by decide) h4 b_106_4
  have h6 : block 530 525 231 1220 106 0 96 = 941494952 := advance (by decide) h5 b_106_5
  have h7 : block 530 525 231 1220 106 0 104 = 951257720 := advance (by decide) h6 b_106_6
  exact h7
private theorem b_107_0 : block 530 525 231 1220 107 0 16 = 226694343 := by decide +kernel
private theorem b_107_1 : block 530 525 231 1220 107 16 32 = 202785170 := by decide +kernel
private theorem b_107_2 : block 530 525 231 1220 107 32 48 = 176640359 := by decide +kernel
private theorem b_107_3 : block 530 525 231 1220 107 48 64 = 147541359 := by decide +kernel
private theorem b_107_4 : block 530 525 231 1220 107 64 80 = 110094937 := by decide +kernel
private theorem b_107_5 : block 530 525 231 1220 107 80 96 = 59968544 := by decide +kernel
private theorem b_107_6 : block 530 525 231 1220 107 96 103 = 6693879 := by decide +kernel
private theorem row_107 : row 530 525 231 1220 107 = 930418591 := by
  rw [row_eq_block 530 525 231 1220 107]
  have h0 : block 530 525 231 1220 107 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 107 0 16 = 226694343 := advance (by decide) h0 b_107_0
  have h2 : block 530 525 231 1220 107 0 32 = 429479513 := advance (by decide) h1 b_107_1
  have h3 : block 530 525 231 1220 107 0 48 = 606119872 := advance (by decide) h2 b_107_2
  have h4 : block 530 525 231 1220 107 0 64 = 753661231 := advance (by decide) h3 b_107_3
  have h5 : block 530 525 231 1220 107 0 80 = 863756168 := advance (by decide) h4 b_107_4
  have h6 : block 530 525 231 1220 107 0 96 = 923724712 := advance (by decide) h5 b_107_5
  have h7 : block 530 525 231 1220 107 0 103 = 930418591 := advance (by decide) h6 b_107_6
  exact h7
private theorem b_108_0 : block 530 525 231 1220 108 0 16 = 225277811 := by decide +kernel
private theorem b_108_1 : block 530 525 231 1220 108 16 32 = 200922516 := by decide +kernel
private theorem b_108_2 : block 530 525 231 1220 108 32 48 = 174276969 := by decide +kernel
private theorem b_108_3 : block 530 525 231 1220 108 48 64 = 144501172 := by decide +kernel
private theorem b_108_4 : block 530 525 231 1220 108 64 80 = 105975961 := by decide +kernel
private theorem b_108_5 : block 530 525 231 1220 108 80 96 = 54534752 := by decide +kernel
private theorem b_108_6 : block 530 525 231 1220 108 96 101 = 4129700 := by decide +kernel
private theorem row_108 : row 530 525 231 1220 108 = 909618881 := by
  rw [row_eq_block 530 525 231 1220 108]
  have h0 : block 530 525 231 1220 108 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 108 0 16 = 225277811 := advance (by decide) h0 b_108_0
  have h2 : block 530 525 231 1220 108 0 32 = 426200327 := advance (by decide) h1 b_108_1
  have h3 : block 530 525 231 1220 108 0 48 = 600477296 := advance (by decide) h2 b_108_2
  have h4 : block 530 525 231 1220 108 0 64 = 744978468 := advance (by decide) h3 b_108_3
  have h5 : block 530 525 231 1220 108 0 80 = 850954429 := advance (by decide) h4 b_108_4
  have h6 : block 530 525 231 1220 108 0 96 = 905489181 := advance (by decide) h5 b_108_5
  have h7 : block 530 525 231 1220 108 0 101 = 909618881 := advance (by decide) h6 b_108_6
  exact h7
private theorem b_109_0 : block 530 525 231 1220 109 0 16 = 223819423 := by decide +kernel
private theorem b_109_1 : block 530 525 231 1220 109 16 32 = 199007766 := by decide +kernel
private theorem b_109_2 : block 530 525 231 1220 109 32 48 = 171851243 := by decide +kernel
private theorem b_109_3 : block 530 525 231 1220 109 48 64 = 141366756 := by decide +kernel
private theorem b_109_4 : block 530 525 231 1220 109 64 80 = 101736793 := by decide +kernel
private theorem b_109_5 : block 530 525 231 1220 109 80 96 = 48958240 := by decide +kernel
private theorem b_109_6 : block 530 525 231 1220 109 96 100 = 2218831 := by decide +kernel
private theorem row_109 : row 530 525 231 1220 109 = 888959052 := by
  rw [row_eq_block 530 525 231 1220 109]
  have h0 : block 530 525 231 1220 109 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 109 0 16 = 223819423 := advance (by decide) h0 b_109_0
  have h2 : block 530 525 231 1220 109 0 32 = 422827189 := advance (by decide) h1 b_109_1
  have h3 : block 530 525 231 1220 109 0 48 = 594678432 := advance (by decide) h2 b_109_2
  have h4 : block 530 525 231 1220 109 0 64 = 736045188 := advance (by decide) h3 b_109_3
  have h5 : block 530 525 231 1220 109 0 80 = 837781981 := advance (by decide) h4 b_109_4
  have h6 : block 530 525 231 1220 109 0 96 = 886740221 := advance (by decide) h5 b_109_5
  have h7 : block 530 525 231 1220 109 0 100 = 888959052 := advance (by decide) h6 b_109_6
  exact h7
private theorem b_110_0 : block 530 525 231 1220 110 0 16 = 222317835 := by decide +kernel
private theorem b_110_1 : block 530 525 231 1220 110 16 32 = 197039576 := by decide +kernel
private theorem b_110_2 : block 530 525 231 1220 110 32 48 = 169361837 := by decide +kernel
private theorem b_110_3 : block 530 525 231 1220 110 48 64 = 138145204 := by decide +kernel
private theorem b_110_4 : block 530 525 231 1220 110 64 80 = 97388761 := by decide +kernel
private theorem b_110_5 : block 530 525 231 1220 110 80 96 = 43252384 := by decide +kernel
private theorem b_110_6 : block 530 525 231 1220 110 96 98 = 838484 := by decide +kernel
private theorem row_110 : row 530 525 231 1220 110 = 868344081 := by
  rw [row_eq_block 530 525 231 1220 110]
  have h0 : block 530 525 231 1220 110 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 110 0 16 = 222317835 := advance (by decide) h0 b_110_0
  have h2 : block 530 525 231 1220 110 0 32 = 419357411 := advance (by decide) h1 b_110_1
  have h3 : block 530 525 231 1220 110 0 48 = 588719248 := advance (by decide) h2 b_110_2
  have h4 : block 530 525 231 1220 110 0 64 = 726864452 := advance (by decide) h3 b_110_3
  have h5 : block 530 525 231 1220 110 0 80 = 824253213 := advance (by decide) h4 b_110_4
  have h6 : block 530 525 231 1220 110 0 96 = 867505597 := advance (by decide) h5 b_110_5
  have h7 : block 530 525 231 1220 110 0 98 = 868344081 := advance (by decide) h6 b_110_6
  exact h7
private theorem b_111_0 : block 530 525 231 1220 111 0 16 = 220771703 := by decide +kernel
private theorem b_111_1 : block 530 525 231 1220 111 16 32 = 195016602 := by decide +kernel
private theorem b_111_2 : block 530 525 231 1220 111 32 48 = 166807407 := by decide +kernel
private theorem b_111_3 : block 530 525 231 1220 111 48 64 = 134823399 := by decide +kernel
private theorem b_111_4 : block 530 525 231 1220 111 64 80 = 92916313 := by decide +kernel
private theorem b_111_5 : block 530 525 231 1220 111 80 96 = 37399584 := by decide +kernel
private theorem b_111_6 : block 530 525 231 1220 111 96 97 = 140715 := by decide +kernel
private theorem row_111 : row 530 525 231 1220 111 = 847875723 := by
  rw [row_eq_block 530 525 231 1220 111]
  have h0 : block 530 525 231 1220 111 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 111 0 16 = 220771703 := advance (by decide) h0 b_111_0
  have h2 : block 530 525 231 1220 111 0 32 = 415788305 := advance (by decide) h1 b_111_1
  have h3 : block 530 525 231 1220 111 0 48 = 582595712 := advance (by decide) h2 b_111_2
  have h4 : block 530 525 231 1220 111 0 64 = 717419111 := advance (by decide) h3 b_111_3
  have h5 : block 530 525 231 1220 111 0 80 = 810335424 := advance (by decide) h4 b_111_4
  have h6 : block 530 525 231 1220 111 0 96 = 847735008 := advance (by decide) h5 b_111_5
  have h7 : block 530 525 231 1220 111 0 97 = 847875723 := advance (by decide) h6 b_111_6
  exact h7
private theorem b_112_0 : block 530 525 231 1220 112 0 16 = 219179683 := by decide +kernel
private theorem b_112_1 : block 530 525 231 1220 112 16 32 = 192937500 := by decide +kernel
private theorem b_112_2 : block 530 525 231 1220 112 32 48 = 164186609 := by decide +kernel
private theorem b_112_3 : block 530 525 231 1220 112 48 64 = 131409703 := by decide +kernel
private theorem b_112_4 : block 530 525 231 1220 112 64 80 = 88331161 := by decide +kernel
private theorem b_112_5 : block 530 525 231 1220 112 80 95 = 31413600 := by decide +kernel
private theorem row_112 : row 530 525 231 1220 112 = 827458256 := by
  rw [row_eq_block 530 525 231 1220 112]
  have h0 : block 530 525 231 1220 112 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 112 0 16 = 219179683 := advance (by decide) h0 b_112_0
  have h2 : block 530 525 231 1220 112 0 32 = 412117183 := advance (by decide) h1 b_112_1
  have h3 : block 530 525 231 1220 112 0 48 = 576303792 := advance (by decide) h2 b_112_2
  have h4 : block 530 525 231 1220 112 0 64 = 707713495 := advance (by decide) h3 b_112_3
  have h5 : block 530 525 231 1220 112 0 80 = 796044656 := advance (by decide) h4 b_112_4
  have h6 : block 530 525 231 1220 112 0 95 = 827458256 := advance (by decide) h5 b_112_5
  exact h6

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (104 + r)) 9 = 8189400988 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 1 = 993238074 := advanceRow h0 row_104
  have h2 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 2 = 1965468684 := advanceRow h1 row_105
  have h3 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 3 = 2916726404 := advanceRow h2 row_106
  have h4 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 4 = 3847144995 := advanceRow h3 row_107
  have h5 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 5 = 4756763876 := advanceRow h4 row_108
  have h6 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 6 = 5645722928 := advanceRow h5 row_109
  have h7 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 7 = 6514067009 := advanceRow h6 row_110
  have h8 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 8 = 7361942732 := advanceRow h7 row_111
  have h9 : sumTo (fun r => row 530 525 231 1220 (104 + r)) 9 = 8189400988 := advanceRow h8 row_112
  exact h9

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank52
