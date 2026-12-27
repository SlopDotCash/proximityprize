/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 73..76 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank46
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_73_0 : block 530 525 231 1220 73 0 16 = 259548271 := by decide +kernel
private theorem b_73_1 : block 530 525 231 1220 73 16 32 = 244714446 := by decide +kernel
private theorem b_73_2 : block 530 525 231 1220 73 32 48 = 229501859 := by decide +kernel
private theorem b_73_3 : block 530 525 231 1220 73 48 64 = 213794031 := by decide +kernel
private theorem b_73_4 : block 530 525 231 1220 73 64 80 = 197469208 := by decide +kernel
private theorem b_73_5 : block 530 525 231 1220 73 80 96 = 178873888 := by decide +kernel
private theorem b_73_6 : block 530 525 231 1220 73 96 112 = 153333735 := by decide +kernel
private theorem b_73_7 : block 530 525 231 1220 73 112 128 = 118006873 := by decide +kernel
private theorem b_73_8 : block 530 525 231 1220 73 128 144 = 70446624 := by decide +kernel
private theorem b_73_9 : block 530 525 231 1220 73 144 154 = 13456491 := by decide +kernel
private theorem row_73 : row 530 525 231 1220 73 = 1679145426 := by
  rw [row_eq_block 530 525 231 1220 73]
  have h0 : block 530 525 231 1220 73 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 73 0 16 = 259548271 := advance (by decide) h0 b_73_0
  have h2 : block 530 525 231 1220 73 0 32 = 504262717 := advance (by decide) h1 b_73_1
  have h3 : block 530 525 231 1220 73 0 48 = 733764576 := advance (by decide) h2 b_73_2
  have h4 : block 530 525 231 1220 73 0 64 = 947558607 := advance (by decide) h3 b_73_3
  have h5 : block 530 525 231 1220 73 0 80 = 1145027815 := advance (by decide) h4 b_73_4
  have h6 : block 530 525 231 1220 73 0 96 = 1323901703 := advance (by decide) h5 b_73_5
  have h7 : block 530 525 231 1220 73 0 112 = 1477235438 := advance (by decide) h6 b_73_6
  have h8 : block 530 525 231 1220 73 0 128 = 1595242311 := advance (by decide) h7 b_73_7
  have h9 : block 530 525 231 1220 73 0 144 = 1665688935 := advance (by decide) h8 b_73_8
  have h10 : block 530 525 231 1220 73 0 154 = 1679145426 := advance (by decide) h9 b_73_9
  exact h10
private theorem b_74_0 : block 530 525 231 1220 74 0 16 = 258755163 := by decide +kernel
private theorem b_74_1 : block 530 525 231 1220 74 16 32 = 243823376 := by decide +kernel
private theorem b_74_2 : block 530 525 231 1220 74 32 48 = 228458213 := by decide +kernel
private theorem b_74_3 : block 530 525 231 1220 74 48 64 = 212543195 := by decide +kernel
private theorem b_74_4 : block 530 525 231 1220 74 64 80 = 195951573 := by decide +kernel
private theorem b_74_5 : block 530 525 231 1220 74 80 96 = 176831392 := by decide +kernel
private theorem b_74_6 : block 530 525 231 1220 74 96 112 = 150478183 := by decide +kernel
private theorem b_74_7 : block 530 525 231 1220 74 112 128 = 114108889 := by decide +kernel
private theorem b_74_8 : block 530 525 231 1220 74 128 144 = 65276832 := by decide +kernel
private theorem b_74_9 : block 530 525 231 1220 74 144 152 = 9762768 := by decide +kernel
private theorem row_74 : row 530 525 231 1220 74 = 1655989584 := by
  rw [row_eq_block 530 525 231 1220 74]
  have h0 : block 530 525 231 1220 74 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 74 0 16 = 258755163 := advance (by decide) h0 b_74_0
  have h2 : block 530 525 231 1220 74 0 32 = 502578539 := advance (by decide) h1 b_74_1
  have h3 : block 530 525 231 1220 74 0 48 = 731036752 := advance (by decide) h2 b_74_2
  have h4 : block 530 525 231 1220 74 0 64 = 943579947 := advance (by decide) h3 b_74_3
  have h5 : block 530 525 231 1220 74 0 80 = 1139531520 := advance (by decide) h4 b_74_4
  have h6 : block 530 525 231 1220 74 0 96 = 1316362912 := advance (by decide) h5 b_74_5
  have h7 : block 530 525 231 1220 74 0 112 = 1466841095 := advance (by decide) h6 b_74_6
  have h8 : block 530 525 231 1220 74 0 128 = 1580949984 := advance (by decide) h7 b_74_7
  have h9 : block 530 525 231 1220 74 0 144 = 1646226816 := advance (by decide) h8 b_74_8
  have h10 : block 530 525 231 1220 74 0 152 = 1655989584 := advance (by decide) h9 b_74_9
  exact h10
private theorem b_75_0 : block 530 525 231 1220 75 0 16 = 257965895 := by decide +kernel
private theorem b_75_1 : block 530 525 231 1220 75 16 32 = 242925906 := by decide +kernel
private theorem b_75_2 : block 530 525 231 1220 75 32 48 = 227397927 := by decide +kernel
private theorem b_75_3 : block 530 525 231 1220 75 48 64 = 211265479 := by decide +kernel
private theorem b_75_4 : block 530 525 231 1220 75 64 80 = 194393073 := by decide +kernel
private theorem b_75_5 : block 530 525 231 1220 75 80 96 = 174717984 := by decide +kernel
private theorem b_75_6 : block 530 525 231 1220 75 96 112 = 147529191 := by decide +kernel
private theorem b_75_7 : block 530 525 231 1220 75 112 128 = 110094937 := by decide +kernel
private theorem b_75_8 : block 530 525 231 1220 75 128 144 = 59968544 := by decide +kernel
private theorem b_75_9 : block 530 525 231 1220 75 144 151 = 6693879 := by decide +kernel
private theorem row_75 : row 530 525 231 1220 75 = 1632952815 := by
  rw [row_eq_block 530 525 231 1220 75]
  have h0 : block 530 525 231 1220 75 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 75 0 16 = 257965895 := advance (by decide) h0 b_75_0
  have h2 : block 530 525 231 1220 75 0 32 = 500891801 := advance (by decide) h1 b_75_1
  have h3 : block 530 525 231 1220 75 0 48 = 728289728 := advance (by decide) h2 b_75_2
  have h4 : block 530 525 231 1220 75 0 64 = 939555207 := advance (by decide) h3 b_75_3
  have h5 : block 530 525 231 1220 75 0 80 = 1133948280 := advance (by decide) h4 b_75_4
  have h6 : block 530 525 231 1220 75 0 96 = 1308666264 := advance (by decide) h5 b_75_5
  have h7 : block 530 525 231 1220 75 0 112 = 1456195455 := advance (by decide) h6 b_75_6
  have h8 : block 530 525 231 1220 75 0 128 = 1566290392 := advance (by decide) h7 b_75_7
  have h9 : block 530 525 231 1220 75 0 144 = 1626258936 := advance (by decide) h8 b_75_8
  have h10 : block 530 525 231 1220 75 0 151 = 1632952815 := advance (by decide) h9 b_75_9
  exact h10
private theorem b_76_0 : block 530 525 231 1220 76 0 16 = 257179123 := by decide +kernel
private theorem b_76_1 : block 530 525 231 1220 76 16 32 = 242020692 := by decide +kernel
private theorem b_76_2 : block 530 525 231 1220 76 32 48 = 226319657 := by decide +kernel
private theorem b_76_3 : block 530 525 231 1220 76 48 64 = 209959539 := by decide +kernel
private theorem b_76_4 : block 530 525 231 1220 76 64 80 = 192793634 := by decide +kernel
private theorem b_76_5 : block 530 525 231 1220 76 80 96 = 172540512 := by decide +kernel
private theorem b_76_6 : block 530 525 231 1220 76 96 112 = 144495655 := by decide +kernel
private theorem b_76_7 : block 530 525 231 1220 76 112 128 = 105975961 := by decide +kernel
private theorem b_76_8 : block 530 525 231 1220 76 128 144 = 54534752 := by decide +kernel
private theorem b_76_9 : block 530 525 231 1220 76 144 149 = 4129700 := by decide +kernel
private theorem row_76 : row 530 525 231 1220 76 = 1609949225 := by
  rw [row_eq_block 530 525 231 1220 76]
  have h0 : block 530 525 231 1220 76 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 76 0 16 = 257179123 := advance (by decide) h0 b_76_0
  have h2 : block 530 525 231 1220 76 0 32 = 499199815 := advance (by decide) h1 b_76_1
  have h3 : block 530 525 231 1220 76 0 48 = 725519472 := advance (by decide) h2 b_76_2
  have h4 : block 530 525 231 1220 76 0 64 = 935479011 := advance (by decide) h3 b_76_3
  have h5 : block 530 525 231 1220 76 0 80 = 1128272645 := advance (by decide) h4 b_76_4
  have h6 : block 530 525 231 1220 76 0 96 = 1300813157 := advance (by decide) h5 b_76_5
  have h7 : block 530 525 231 1220 76 0 112 = 1445308812 := advance (by decide) h6 b_76_6
  have h8 : block 530 525 231 1220 76 0 128 = 1551284773 := advance (by decide) h7 b_76_7
  have h9 : block 530 525 231 1220 76 0 144 = 1605819525 := advance (by decide) h8 b_76_8
  have h10 : block 530 525 231 1220 76 0 149 = 1609949225 := advance (by decide) h9 b_76_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (73 + r)) 4 = 6578037050 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (73 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (73 + r)) 1 = 1679145426 := advanceRow h0 row_73
  have h2 : sumTo (fun r => row 530 525 231 1220 (73 + r)) 2 = 3335135010 := advanceRow h1 row_74
  have h3 : sumTo (fun r => row 530 525 231 1220 (73 + r)) 3 = 4968087825 := advanceRow h2 row_75
  have h4 : sumTo (fun r => row 530 525 231 1220 (73 + r)) 4 = 6578037050 := advanceRow h3 row_76
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank46
