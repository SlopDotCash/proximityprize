/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank7

/-! Kernel values of the local-rank slices 109 through 130 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank8
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_109 : row 109 = 357968571 := by decide +kernel
private theorem row_110 : row 110 = 341364231 := by decide +kernel
private theorem row_111 : row 111 = 325094923 := by decide +kernel
private theorem row_112 : row 112 = 309047556 := by decide +kernel
private theorem row_113 : row 113 = 293352102 := by decide +kernel
private theorem row_114 : row 114 = 277894456 := by decide +kernel
private theorem row_115 : row 115 = 262806216 := by decide +kernel
private theorem row_116 : row 116 = 247972245 := by decide +kernel
private theorem row_117 : row 117 = 233525785 := by decide +kernel
private theorem row_118 : row 118 = 219350649 := by decide +kernel
private theorem row_119 : row 119 = 205581741 := by decide +kernel
private theorem row_120 : row 120 = 192101806 := by decide +kernel
private theorem row_121 : row 121 = 179047428 := by decide +kernel
private theorem row_122 : row 122 = 166300266 := by decide +kernel
private theorem row_123 : row 123 = 153998602 := by decide +kernel
private theorem row_124 : row 124 = 142022991 := by decide +kernel
private theorem row_125 : row 125 = 130513431 := by decide +kernel
private theorem row_126 : row 126 = 119349355 := by decide +kernel
private theorem row_127 : row 127 = 108672495 := by decide +kernel
private theorem row_128 : row 128 = 98361144 := by decide +kernel
private theorem row_129 : row 129 = 88558786 := by decide +kernel
private theorem row_130 : row 130 = 79142556 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (109 + a)) 22 = 4532027335 := by
  have h0 : sumTo (fun a => row (109 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (109 + a)) 1 = 357968571 :=
    advance h0 row_109
  have h2 : sumTo (fun a => row (109 + a)) 2 = 699332802 :=
    advance h1 row_110
  have h3 : sumTo (fun a => row (109 + a)) 3 = 1024427725 :=
    advance h2 row_111
  have h4 : sumTo (fun a => row (109 + a)) 4 = 1333475281 :=
    advance h3 row_112
  have h5 : sumTo (fun a => row (109 + a)) 5 = 1626827383 :=
    advance h4 row_113
  have h6 : sumTo (fun a => row (109 + a)) 6 = 1904721839 :=
    advance h5 row_114
  have h7 : sumTo (fun a => row (109 + a)) 7 = 2167528055 :=
    advance h6 row_115
  have h8 : sumTo (fun a => row (109 + a)) 8 = 2415500300 :=
    advance h7 row_116
  have h9 : sumTo (fun a => row (109 + a)) 9 = 2649026085 :=
    advance h8 row_117
  have h10 : sumTo (fun a => row (109 + a)) 10 = 2868376734 :=
    advance h9 row_118
  have h11 : sumTo (fun a => row (109 + a)) 11 = 3073958475 :=
    advance h10 row_119
  have h12 : sumTo (fun a => row (109 + a)) 12 = 3266060281 :=
    advance h11 row_120
  have h13 : sumTo (fun a => row (109 + a)) 13 = 3445107709 :=
    advance h12 row_121
  have h14 : sumTo (fun a => row (109 + a)) 14 = 3611407975 :=
    advance h13 row_122
  have h15 : sumTo (fun a => row (109 + a)) 15 = 3765406577 :=
    advance h14 row_123
  have h16 : sumTo (fun a => row (109 + a)) 16 = 3907429568 :=
    advance h15 row_124
  have h17 : sumTo (fun a => row (109 + a)) 17 = 4037942999 :=
    advance h16 row_125
  have h18 : sumTo (fun a => row (109 + a)) 18 = 4157292354 :=
    advance h17 row_126
  have h19 : sumTo (fun a => row (109 + a)) 19 = 4265964849 :=
    advance h18 row_127
  have h20 : sumTo (fun a => row (109 + a)) 20 = 4364325993 :=
    advance h19 row_128
  have h21 : sumTo (fun a => row (109 + a)) 21 = 4452884779 :=
    advance h20 row_129
  have h22 : sumTo (fun a => row (109 + a)) 22 = 4532027335 :=
    advance h21 row_130
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank8
