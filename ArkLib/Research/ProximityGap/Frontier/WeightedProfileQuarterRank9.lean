/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank8

/-! Kernel values of the local-rank slices 131 through 144 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileQuarterRank9
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_131 : row 131 = 58198182 := by decide +kernel
private theorem row_132 : row 132 = 50494267 := by decide +kernel
private theorem row_133 : row 133 = 43350915 := by decide +kernel
private theorem row_134 : row 134 = 36644075 := by decide +kernel
private theorem row_135 : row 135 = 30521615 := by decide +kernel
private theorem row_136 : row 136 = 24858272 := by decide +kernel
private theorem row_137 : row 137 = 19803738 := by decide +kernel
private theorem row_138 : row 138 = 15231520 := by decide +kernel
private theorem row_139 : row 139 = 11293152 := by decide +kernel
private theorem row_140 : row 140 = 7860893 := by decide +kernel
private theorem row_141 : row 141 = 5088137 := by decide +kernel
private theorem row_142 : row 142 = 2845877 := by decide +kernel
private theorem row_143 : row 143 = 1289385 := by decide +kernel
private theorem row_144 : row 144 = 288370 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (131 + a)) 14 = 307768398 := by
  have h0 : sumTo (fun a => row (131 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (131 + a)) 1 = 58198182 :=
    advance h0 row_131
  have h2 : sumTo (fun a => row (131 + a)) 2 = 108692449 :=
    advance h1 row_132
  have h3 : sumTo (fun a => row (131 + a)) 3 = 152043364 :=
    advance h2 row_133
  have h4 : sumTo (fun a => row (131 + a)) 4 = 188687439 :=
    advance h3 row_134
  have h5 : sumTo (fun a => row (131 + a)) 5 = 219209054 :=
    advance h4 row_135
  have h6 : sumTo (fun a => row (131 + a)) 6 = 244067326 :=
    advance h5 row_136
  have h7 : sumTo (fun a => row (131 + a)) 7 = 263871064 :=
    advance h6 row_137
  have h8 : sumTo (fun a => row (131 + a)) 8 = 279102584 :=
    advance h7 row_138
  have h9 : sumTo (fun a => row (131 + a)) 9 = 290395736 :=
    advance h8 row_139
  have h10 : sumTo (fun a => row (131 + a)) 10 = 298256629 :=
    advance h9 row_140
  have h11 : sumTo (fun a => row (131 + a)) 11 = 303344766 :=
    advance h10 row_141
  have h12 : sumTo (fun a => row (131 + a)) 12 = 306190643 :=
    advance h11 row_142
  have h13 : sumTo (fun a => row (131 + a)) 13 = 307480028 :=
    advance h12 row_143
  have h14 : sumTo (fun a => row (131 + a)) 14 = 307768398 :=
    advance h13 row_144
  exact h14

#print axioms block
end ProximityGap.WeightedProfileQuarterRank9
