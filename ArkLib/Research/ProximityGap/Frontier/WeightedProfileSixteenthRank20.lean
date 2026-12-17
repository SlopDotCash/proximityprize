/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank19

/-! Kernel values of the local-rank slices 149 through 170 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank20
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_149 : row 149 = 723193455 := by decide +kernel
private theorem row_150 : row 150 = 704171071 := by decide +kernel
private theorem row_151 : row 151 = 685311963 := by decide +kernel
private theorem row_152 : row 152 = 666521684 := by decide +kernel
private theorem row_153 : row 153 = 647903606 := by decide +kernel
private theorem row_154 : row 154 = 629362532 := by decide +kernel
private theorem row_155 : row 155 = 611003196 := by decide +kernel
private theorem row_156 : row 156 = 592729633 := by decide +kernel
private theorem row_157 : row 157 = 574647957 := by decide +kernel
private theorem row_158 : row 158 = 556661417 := by decide +kernel
private theorem row_159 : row 159 = 538877525 := by decide +kernel
private theorem row_160 : row 160 = 521198726 := by decide +kernel
private theorem row_161 : row 161 = 503733948 := by decide +kernel
private theorem row_162 : row 162 = 486384814 := by decide +kernel
private theorem row_163 : row 163 = 469261686 := by decide +kernel
private theorem row_164 : row 164 = 452265347 := by decide +kernel
private theorem row_165 : row 165 = 435507611 := by decide +kernel
private theorem row_166 : row 166 = 418888403 := by decide +kernel
private theorem row_167 : row 167 = 402521007 := by decide +kernel
private theorem row_168 : row 168 = 386304472 := by decide +kernel
private theorem row_169 : row 169 = 370353570 := by decide +kernel
private theorem row_170 : row 170 = 354566456 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (149 + a)) 22 = 11731370079 := by
  have h0 : sumTo (fun a => row (149 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (149 + a)) 1 = 723193455 :=
    advance h0 row_149
  have h2 : sumTo (fun a => row (149 + a)) 2 = 1427364526 :=
    advance h1 row_150
  have h3 : sumTo (fun a => row (149 + a)) 3 = 2112676489 :=
    advance h2 row_151
  have h4 : sumTo (fun a => row (149 + a)) 4 = 2779198173 :=
    advance h3 row_152
  have h5 : sumTo (fun a => row (149 + a)) 5 = 3427101779 :=
    advance h4 row_153
  have h6 : sumTo (fun a => row (149 + a)) 6 = 4056464311 :=
    advance h5 row_154
  have h7 : sumTo (fun a => row (149 + a)) 7 = 4667467507 :=
    advance h6 row_155
  have h8 : sumTo (fun a => row (149 + a)) 8 = 5260197140 :=
    advance h7 row_156
  have h9 : sumTo (fun a => row (149 + a)) 9 = 5834845097 :=
    advance h8 row_157
  have h10 : sumTo (fun a => row (149 + a)) 10 = 6391506514 :=
    advance h9 row_158
  have h11 : sumTo (fun a => row (149 + a)) 11 = 6930384039 :=
    advance h10 row_159
  have h12 : sumTo (fun a => row (149 + a)) 12 = 7451582765 :=
    advance h11 row_160
  have h13 : sumTo (fun a => row (149 + a)) 13 = 7955316713 :=
    advance h12 row_161
  have h14 : sumTo (fun a => row (149 + a)) 14 = 8441701527 :=
    advance h13 row_162
  have h15 : sumTo (fun a => row (149 + a)) 15 = 8910963213 :=
    advance h14 row_163
  have h16 : sumTo (fun a => row (149 + a)) 16 = 9363228560 :=
    advance h15 row_164
  have h17 : sumTo (fun a => row (149 + a)) 17 = 9798736171 :=
    advance h16 row_165
  have h18 : sumTo (fun a => row (149 + a)) 18 = 10217624574 :=
    advance h17 row_166
  have h19 : sumTo (fun a => row (149 + a)) 19 = 10620145581 :=
    advance h18 row_167
  have h20 : sumTo (fun a => row (149 + a)) 20 = 11006450053 :=
    advance h19 row_168
  have h21 : sumTo (fun a => row (149 + a)) 21 = 11376803623 :=
    advance h20 row_169
  have h22 : sumTo (fun a => row (149 + a)) 22 = 11731370079 :=
    advance h21 row_170
  exact h22

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank20
