/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank7

/-! Kernel values of the local-rank slices 109 through 130 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank8
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_109 : row 109 = 330389937 := by decide +kernel
private theorem row_110 : row 110 = 314437133 := by decide +kernel
private theorem row_111 : row 111 = 298823297 := by decide +kernel
private theorem row_112 : row 112 = 283436522 := by decide +kernel
private theorem row_113 : row 113 = 268405800 := by decide +kernel
private theorem row_114 : row 114 = 253618210 := by decide +kernel
private theorem row_115 : row 115 = 239204370 := by decide +kernel
private theorem row_116 : row 116 = 225050327 := by decide +kernel
private theorem row_117 : row 117 = 211288343 := by decide +kernel
private theorem row_118 : row 118 = 197803415 := by decide +kernel
private theorem row_119 : row 119 = 184729467 := by decide +kernel
private theorem row_120 : row 120 = 171950428 := by decide +kernel
private theorem row_121 : row 121 = 159601902 := by decide +kernel
private theorem row_122 : row 122 = 147566732 := by decide +kernel
private theorem row_123 : row 123 = 135982220 := by decide +kernel
private theorem row_124 : row 124 = 124730105 := by decide +kernel
private theorem row_125 : row 125 = 113949405 := by decide +kernel
private theorem row_126 : row 126 = 103520737 := by decide +kernel
private theorem row_127 : row 127 = 93584853 := by decide +kernel
private theorem row_128 : row 128 = 84021230 := by decide +kernel
private theorem row_129 : row 129 = 74972372 := by decide +kernel
private theorem row_130 : row 130 = 66316598 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (109 + a)) 22 = 4083383403 := by
  have h0 : sumTo (fun a => row (109 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (109 + a)) 1 = 330389937 :=
    advance h0 row_109
  have h2 : sumTo (fun a => row (109 + a)) 2 = 644827070 :=
    advance h1 row_110
  have h3 : sumTo (fun a => row (109 + a)) 3 = 943650367 :=
    advance h2 row_111
  have h4 : sumTo (fun a => row (109 + a)) 4 = 1227086889 :=
    advance h3 row_112
  have h5 : sumTo (fun a => row (109 + a)) 5 = 1495492689 :=
    advance h4 row_113
  have h6 : sumTo (fun a => row (109 + a)) 6 = 1749110899 :=
    advance h5 row_114
  have h7 : sumTo (fun a => row (109 + a)) 7 = 1988315269 :=
    advance h6 row_115
  have h8 : sumTo (fun a => row (109 + a)) 8 = 2213365596 :=
    advance h7 row_116
  have h9 : sumTo (fun a => row (109 + a)) 9 = 2424653939 :=
    advance h8 row_117
  have h10 : sumTo (fun a => row (109 + a)) 10 = 2622457354 :=
    advance h9 row_118
  have h11 : sumTo (fun a => row (109 + a)) 11 = 2807186821 :=
    advance h10 row_119
  have h12 : sumTo (fun a => row (109 + a)) 12 = 2979137249 :=
    advance h11 row_120
  have h13 : sumTo (fun a => row (109 + a)) 13 = 3138739151 :=
    advance h12 row_121
  have h14 : sumTo (fun a => row (109 + a)) 14 = 3286305883 :=
    advance h13 row_122
  have h15 : sumTo (fun a => row (109 + a)) 15 = 3422288103 :=
    advance h14 row_123
  have h16 : sumTo (fun a => row (109 + a)) 16 = 3547018208 :=
    advance h15 row_124
  have h17 : sumTo (fun a => row (109 + a)) 17 = 3660967613 :=
    advance h16 row_125
  have h18 : sumTo (fun a => row (109 + a)) 18 = 3764488350 :=
    advance h17 row_126
  have h19 : sumTo (fun a => row (109 + a)) 19 = 3858073203 :=
    advance h18 row_127
  have h20 : sumTo (fun a => row (109 + a)) 20 = 3942094433 :=
    advance h19 row_128
  have h21 : sumTo (fun a => row (109 + a)) 21 = 4017066805 :=
    advance h20 row_129
  have h22 : sumTo (fun a => row (109 + a)) 22 = 4083383403 :=
    advance h21 row_130
  exact h22

#print axioms block
end ProximityGap.WeightedProfileQuarterRank8
