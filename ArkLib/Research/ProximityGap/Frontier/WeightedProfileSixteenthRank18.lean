/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank17

/-! Kernel values of the local-rank slices 110 through 126 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank18
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_110 : row 110 = 1525998701 := by decide +kernel
private theorem row_111 : row 111 = 1504181273 := by decide +kernel
private theorem row_112 : row 112 = 1482393914 := by decide +kernel
private theorem row_113 : row 113 = 1460716536 := by decide +kernel
private theorem row_114 : row 114 = 1439065522 := by decide +kernel
private theorem row_115 : row 115 = 1417521786 := by decide +kernel
private theorem row_116 : row 116 = 1396001303 := by decide +kernel
private theorem row_117 : row 117 = 1374586007 := by decide +kernel
private theorem row_118 : row 118 = 1353191447 := by decide +kernel
private theorem row_119 : row 119 = 1331900595 := by decide +kernel
private theorem row_120 : row 120 = 1310628556 := by decide +kernel
private theorem row_121 : row 121 = 1289459358 := by decide +kernel
private theorem row_122 : row 122 = 1268307644 := by decide +kernel
private theorem row_123 : row 123 = 1247258516 := by decide +kernel
private theorem row_124 : row 124 = 1226226137 := by decide +kernel
private theorem row_125 : row 125 = 1205296701 := by decide +kernel
private theorem row_126 : row 126 = 1184383873 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (110 + a)) 17 = 23017117869 := by
  have h0 : sumTo (fun a => row (110 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (110 + a)) 1 = 1525998701 :=
    advance h0 row_110
  have h2 : sumTo (fun a => row (110 + a)) 2 = 3030179974 :=
    advance h1 row_111
  have h3 : sumTo (fun a => row (110 + a)) 3 = 4512573888 :=
    advance h2 row_112
  have h4 : sumTo (fun a => row (110 + a)) 4 = 5973290424 :=
    advance h3 row_113
  have h5 : sumTo (fun a => row (110 + a)) 5 = 7412355946 :=
    advance h4 row_114
  have h6 : sumTo (fun a => row (110 + a)) 6 = 8829877732 :=
    advance h5 row_115
  have h7 : sumTo (fun a => row (110 + a)) 7 = 10225879035 :=
    advance h6 row_116
  have h8 : sumTo (fun a => row (110 + a)) 8 = 11600465042 :=
    advance h7 row_117
  have h9 : sumTo (fun a => row (110 + a)) 9 = 12953656489 :=
    advance h8 row_118
  have h10 : sumTo (fun a => row (110 + a)) 10 = 14285557084 :=
    advance h9 row_119
  have h11 : sumTo (fun a => row (110 + a)) 11 = 15596185640 :=
    advance h10 row_120
  have h12 : sumTo (fun a => row (110 + a)) 12 = 16885644998 :=
    advance h11 row_121
  have h13 : sumTo (fun a => row (110 + a)) 13 = 18153952642 :=
    advance h12 row_122
  have h14 : sumTo (fun a => row (110 + a)) 14 = 19401211158 :=
    advance h13 row_123
  have h15 : sumTo (fun a => row (110 + a)) 15 = 20627437295 :=
    advance h14 row_124
  have h16 : sumTo (fun a => row (110 + a)) 16 = 21832733996 :=
    advance h15 row_125
  have h17 : sumTo (fun a => row (110 + a)) 17 = 23017117869 :=
    advance h16 row_126
  exact h17

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank18
