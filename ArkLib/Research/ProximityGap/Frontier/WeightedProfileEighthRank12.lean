/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank11

/-! Kernel values of the local-rank slices 116 through 137 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank12
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_116 : row 116 = 704371430 := by decide +kernel
private theorem row_117 : row 117 = 685210252 := by decide +kernel
private theorem row_118 : row 118 = 666123458 := by decide +kernel
private theorem row_119 : row 119 = 647216730 := by decide +kernel
private theorem row_120 : row 120 = 628392951 := by decide +kernel
private theorem row_121 : row 121 = 609759183 := by decide +kernel
private theorem row_122 : row 122 = 591217523 := by decide +kernel
private theorem row_123 : row 123 = 572876431 := by decide +kernel
private theorem row_124 : row 124 = 554637200 := by decide +kernel
private theorem row_125 : row 125 = 536609706 := by decide +kernel
private theorem row_126 : row 126 = 518694420 := by decide +kernel
private theorem row_127 : row 127 = 501002652 := by decide +kernel
private theorem row_128 : row 128 = 483434033 := by decide +kernel
private theorem row_129 : row 129 = 466101325 := by decide +kernel
private theorem row_130 : row 130 = 448903301 := by decide +kernel
private theorem row_131 : row 131 = 431954193 := by decide +kernel
private theorem row_132 : row 132 = 415151898 := by decide +kernel
private theorem row_133 : row 133 = 398612136 := by decide +kernel
private theorem row_134 : row 134 = 382231910 := by decide +kernel
private theorem row_135 : row 135 = 366128446 := by decide +kernel
private theorem row_136 : row 136 = 350197835 := by decide +kernel
private theorem row_137 : row 137 = 334558827 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (116 + a)) 22 = 11293385840 := by
  have h0 : sumTo (fun a => row (116 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (116 + a)) 1 = 704371430 :=
    advance h0 row_116
  have h2 : sumTo (fun a => row (116 + a)) 2 = 1389581682 :=
    advance h1 row_117
  have h3 : sumTo (fun a => row (116 + a)) 3 = 2055705140 :=
    advance h2 row_118
  have h4 : sumTo (fun a => row (116 + a)) 4 = 2702921870 :=
    advance h3 row_119
  have h5 : sumTo (fun a => row (116 + a)) 5 = 3331314821 :=
    advance h4 row_120
  have h6 : sumTo (fun a => row (116 + a)) 6 = 3941074004 :=
    advance h5 row_121
  have h7 : sumTo (fun a => row (116 + a)) 7 = 4532291527 :=
    advance h6 row_122
  have h8 : sumTo (fun a => row (116 + a)) 8 = 5105167958 :=
    advance h7 row_123
  have h9 : sumTo (fun a => row (116 + a)) 9 = 5659805158 :=
    advance h8 row_124
  have h10 : sumTo (fun a => row (116 + a)) 10 = 6196414864 :=
    advance h9 row_125
  have h11 : sumTo (fun a => row (116 + a)) 11 = 6715109284 :=
    advance h10 row_126
  have h12 : sumTo (fun a => row (116 + a)) 12 = 7216111936 :=
    advance h11 row_127
  have h13 : sumTo (fun a => row (116 + a)) 13 = 7699545969 :=
    advance h12 row_128
  have h14 : sumTo (fun a => row (116 + a)) 14 = 8165647294 :=
    advance h13 row_129
  have h15 : sumTo (fun a => row (116 + a)) 15 = 8614550595 :=
    advance h14 row_130
  have h16 : sumTo (fun a => row (116 + a)) 16 = 9046504788 :=
    advance h15 row_131
  have h17 : sumTo (fun a => row (116 + a)) 17 = 9461656686 :=
    advance h16 row_132
  have h18 : sumTo (fun a => row (116 + a)) 18 = 9860268822 :=
    advance h17 row_133
  have h19 : sumTo (fun a => row (116 + a)) 19 = 10242500732 :=
    advance h18 row_134
  have h20 : sumTo (fun a => row (116 + a)) 20 = 10608629178 :=
    advance h19 row_135
  have h21 : sumTo (fun a => row (116 + a)) 21 = 10958827013 :=
    advance h20 row_136
  have h22 : sumTo (fun a => row (116 + a)) 22 = 11293385840 :=
    advance h21 row_137
  exact h22

#print axioms block
end ProximityGap.WeightedProfileEighthRank12
