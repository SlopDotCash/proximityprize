/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank20

/-! Kernel values of the local-rank slices 171 through 192 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank21
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_171 : row 171 = 339059408 := by decide +kernel
private theorem row_172 : row 172 = 323729669 := by decide +kernel
private theorem row_173 : row 173 = 308695041 := by decide +kernel
private theorem row_174 : row 174 = 293851837 := by decide +kernel
private theorem row_175 : row 175 = 279319401 := by decide +kernel
private theorem row_176 : row 176 = 264993098 := by decide +kernel
private theorem row_177 : row 177 = 250993832 := by decide +kernel
private theorem row_178 : row 178 = 237216002 := by decide +kernel
private theorem row_179 : row 179 = 223782090 := by decide +kernel
private theorem row_180 : row 180 = 210585511 := by decide +kernel
private theorem row_181 : row 181 = 197750343 := by decide +kernel
private theorem row_182 : row 182 = 185168999 := by decide +kernel
private theorem row_183 : row 183 = 172967171 := by decide +kernel
private theorem row_184 : row 184 = 161036252 := by decide +kernel
private theorem row_185 : row 185 = 149503566 := by decide +kernel
private theorem row_186 : row 186 = 138259468 := by decide +kernel
private theorem row_187 : row 187 = 127432932 := by decide +kernel
private theorem row_188 : row 188 = 116913257 := by decide +kernel
private theorem row_189 : row 189 = 106831085 := by decide +kernel
private theorem row_190 : row 190 = 97074641 := by decide +kernel
private theorem row_191 : row 191 = 87776253 := by decide +kernel
private theorem row_192 : row 192 = 78823054 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (171 + a)) 22 = 4351762910 := by
  have h0 : sumTo (fun a => row (171 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (171 + a)) 1 = 339059408 :=
    advance h0 row_171
  have h2 : sumTo (fun a => row (171 + a)) 2 = 662789077 :=
    advance h1 row_172
  have h3 : sumTo (fun a => row (171 + a)) 3 = 971484118 :=
    advance h2 row_173
  have h4 : sumTo (fun a => row (171 + a)) 4 = 1265335955 :=
    advance h3 row_174
  have h5 : sumTo (fun a => row (171 + a)) 5 = 1544655356 :=
    advance h4 row_175
  have h6 : sumTo (fun a => row (171 + a)) 6 = 1809648454 :=
    advance h5 row_176
  have h7 : sumTo (fun a => row (171 + a)) 7 = 2060642286 :=
    advance h6 row_177
  have h8 : sumTo (fun a => row (171 + a)) 8 = 2297858288 :=
    advance h7 row_178
  have h9 : sumTo (fun a => row (171 + a)) 9 = 2521640378 :=
    advance h8 row_179
  have h10 : sumTo (fun a => row (171 + a)) 10 = 2732225889 :=
    advance h9 row_180
  have h11 : sumTo (fun a => row (171 + a)) 11 = 2929976232 :=
    advance h10 row_181
  have h12 : sumTo (fun a => row (171 + a)) 12 = 3115145231 :=
    advance h11 row_182
  have h13 : sumTo (fun a => row (171 + a)) 13 = 3288112402 :=
    advance h12 row_183
  have h14 : sumTo (fun a => row (171 + a)) 14 = 3449148654 :=
    advance h13 row_184
  have h15 : sumTo (fun a => row (171 + a)) 15 = 3598652220 :=
    advance h14 row_185
  have h16 : sumTo (fun a => row (171 + a)) 16 = 3736911688 :=
    advance h15 row_186
  have h17 : sumTo (fun a => row (171 + a)) 17 = 3864344620 :=
    advance h16 row_187
  have h18 : sumTo (fun a => row (171 + a)) 18 = 3981257877 :=
    advance h17 row_188
  have h19 : sumTo (fun a => row (171 + a)) 19 = 4088088962 :=
    advance h18 row_189
  have h20 : sumTo (fun a => row (171 + a)) 20 = 4185163603 :=
    advance h19 row_190
  have h21 : sumTo (fun a => row (171 + a)) 21 = 4272939856 :=
    advance h20 row_191
  have h22 : sumTo (fun a => row (171 + a)) 22 = 4351762910 :=
    advance h21 row_192
  exact h22

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank21
