/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank5

/-! Kernel values of the local-rank slices 65 through 86 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_65 : row 65 = 1210646820 := by decide +kernel
private theorem row_66 : row 66 = 1188188902 := by decide +kernel
private theorem row_67 : row 67 = 1165848918 := by decide +kernel
private theorem row_68 : row 68 = 1143532715 := by decide +kernel
private theorem row_69 : row 69 = 1121338067 := by decide +kernel
private theorem row_70 : row 70 = 1099170203 := by decide +kernel
private theorem row_71 : row 71 = 1077128127 := by decide +kernel
private theorem row_72 : row 72 = 1055116432 := by decide +kernel
private theorem row_73 : row 73 = 1033235370 := by decide +kernel
private theorem row_74 : row 74 = 1011388880 := by decide +kernel
private theorem row_75 : row 75 = 989678480 := by decide +kernel
private theorem row_76 : row 76 = 968007437 := by decide +kernel
private theorem row_77 : row 77 = 946478553 := by decide +kernel
private theorem row_78 : row 78 = 924994405 := by decide +kernel
private theorem row_79 : row 79 = 903659097 := by decide +kernel
private theorem row_80 : row 80 = 882374498 := by decide +kernel
private theorem row_81 : row 81 = 861246032 := by decide +kernel
private theorem row_82 : row 82 = 840174842 := by decide +kernel
private theorem row_83 : row 83 = 819267690 := by decide +kernel
private theorem row_84 : row 84 = 798424975 := by decide +kernel
private theorem row_85 : row 85 = 777754815 := by decide +kernel
private theorem row_86 : row 86 = 757156847 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (65 + a)) 22 = 21574812105 := by
  have h0 : sumTo (fun a => row (65 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (65 + a)) 1 = 1210646820 :=
    advance h0 row_65
  have h2 : sumTo (fun a => row (65 + a)) 2 = 2398835722 :=
    advance h1 row_66
  have h3 : sumTo (fun a => row (65 + a)) 3 = 3564684640 :=
    advance h2 row_67
  have h4 : sumTo (fun a => row (65 + a)) 4 = 4708217355 :=
    advance h3 row_68
  have h5 : sumTo (fun a => row (65 + a)) 5 = 5829555422 :=
    advance h4 row_69
  have h6 : sumTo (fun a => row (65 + a)) 6 = 6928725625 :=
    advance h5 row_70
  have h7 : sumTo (fun a => row (65 + a)) 7 = 8005853752 :=
    advance h6 row_71
  have h8 : sumTo (fun a => row (65 + a)) 8 = 9060970184 :=
    advance h7 row_72
  have h9 : sumTo (fun a => row (65 + a)) 9 = 10094205554 :=
    advance h8 row_73
  have h10 : sumTo (fun a => row (65 + a)) 10 = 11105594434 :=
    advance h9 row_74
  have h11 : sumTo (fun a => row (65 + a)) 11 = 12095272914 :=
    advance h10 row_75
  have h12 : sumTo (fun a => row (65 + a)) 12 = 13063280351 :=
    advance h11 row_76
  have h13 : sumTo (fun a => row (65 + a)) 13 = 14009758904 :=
    advance h12 row_77
  have h14 : sumTo (fun a => row (65 + a)) 14 = 14934753309 :=
    advance h13 row_78
  have h15 : sumTo (fun a => row (65 + a)) 15 = 15838412406 :=
    advance h14 row_79
  have h16 : sumTo (fun a => row (65 + a)) 16 = 16720786904 :=
    advance h15 row_80
  have h17 : sumTo (fun a => row (65 + a)) 17 = 17582032936 :=
    advance h16 row_81
  have h18 : sumTo (fun a => row (65 + a)) 18 = 18422207778 :=
    advance h17 row_82
  have h19 : sumTo (fun a => row (65 + a)) 19 = 19241475468 :=
    advance h18 row_83
  have h20 : sumTo (fun a => row (65 + a)) 20 = 20039900443 :=
    advance h19 row_84
  have h21 : sumTo (fun a => row (65 + a)) 21 = 20817655258 :=
    advance h20 row_85
  have h22 : sumTo (fun a => row (65 + a)) 22 = 21574812105 :=
    advance h21 row_86
  exact h22

#print axioms block
end ProximityGap.WeightedProfileQuarterRank6
