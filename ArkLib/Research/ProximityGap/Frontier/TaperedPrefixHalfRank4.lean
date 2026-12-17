/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank3

/-! Kernel values of the local-rank slices 66 through 87 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_66 : row 66 = 801484303 := by decide +kernel
private theorem row_67 : row 67 = 775992489 := by decide +kernel
private theorem row_68 : row 68 = 750676130 := by decide +kernel
private theorem row_69 : row 69 = 725682566 := by decide +kernel
private theorem row_70 : row 70 = 700878480 := by decide +kernel
private theorem row_71 : row 71 = 676412857 := by decide +kernel
private theorem row_72 : row 72 = 652151313 := by decide +kernel
private theorem row_73 : row 73 = 628244496 := by decide +kernel
private theorem row_74 : row 74 = 604556937 := by decide +kernel
private theorem row_75 : row 75 = 581240965 := by decide +kernel
private theorem row_76 : row 76 = 558160008 := by decide +kernel
private theorem row_77 : row 77 = 535468094 := by decide +kernel
private theorem row_78 : row 78 = 513027530 := by decide +kernel
private theorem row_79 : row 79 = 490994061 := by decide +kernel
private theorem row_80 : row 80 = 469228855 := by decide +kernel
private theorem row_81 : row 81 = 447889392 := by decide +kernel
private theorem row_82 : row 82 = 426835683 := by decide +kernel
private theorem row_83 : row 83 = 406226961 := by decide +kernel
private theorem row_84 : row 84 = 385922062 := by decide +kernel
private theorem row_85 : row 85 = 366081990 := by decide +kernel
private theorem row_86 : row 86 = 346564388 := by decide +kernel
private theorem row_87 : row 87 = 327532049 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (66 + a)) 22 = 12171251609 := by
  have h0 : sumTo (fun a => row (66 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (66 + a)) 1 = 801484303 :=
    advance h0 row_66
  have h2 : sumTo (fun a => row (66 + a)) 2 = 1577476792 :=
    advance h1 row_67
  have h3 : sumTo (fun a => row (66 + a)) 3 = 2328152922 :=
    advance h2 row_68
  have h4 : sumTo (fun a => row (66 + a)) 4 = 3053835488 :=
    advance h3 row_69
  have h5 : sumTo (fun a => row (66 + a)) 5 = 3754713968 :=
    advance h4 row_70
  have h6 : sumTo (fun a => row (66 + a)) 6 = 4431126825 :=
    advance h5 row_71
  have h7 : sumTo (fun a => row (66 + a)) 7 = 5083278138 :=
    advance h6 row_72
  have h8 : sumTo (fun a => row (66 + a)) 8 = 5711522634 :=
    advance h7 row_73
  have h9 : sumTo (fun a => row (66 + a)) 9 = 6316079571 :=
    advance h8 row_74
  have h10 : sumTo (fun a => row (66 + a)) 10 = 6897320536 :=
    advance h9 row_75
  have h11 : sumTo (fun a => row (66 + a)) 11 = 7455480544 :=
    advance h10 row_76
  have h12 : sumTo (fun a => row (66 + a)) 12 = 7990948638 :=
    advance h11 row_77
  have h13 : sumTo (fun a => row (66 + a)) 13 = 8503976168 :=
    advance h12 row_78
  have h14 : sumTo (fun a => row (66 + a)) 14 = 8994970229 :=
    advance h13 row_79
  have h15 : sumTo (fun a => row (66 + a)) 15 = 9464199084 :=
    advance h14 row_80
  have h16 : sumTo (fun a => row (66 + a)) 16 = 9912088476 :=
    advance h15 row_81
  have h17 : sumTo (fun a => row (66 + a)) 17 = 10338924159 :=
    advance h16 row_82
  have h18 : sumTo (fun a => row (66 + a)) 18 = 10745151120 :=
    advance h17 row_83
  have h19 : sumTo (fun a => row (66 + a)) 19 = 11131073182 :=
    advance h18 row_84
  have h20 : sumTo (fun a => row (66 + a)) 20 = 11497155172 :=
    advance h19 row_85
  have h21 : sumTo (fun a => row (66 + a)) 21 = 11843719560 :=
    advance h20 row_86
  have h22 : sumTo (fun a => row (66 + a)) 22 = 12171251609 :=
    advance h21 row_87
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixHalfRank4
