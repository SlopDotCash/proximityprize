/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank8

/-! Kernel values of the local-rank slices 131 through 145 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank9
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_131 : row 131 = 70257708 := by decide +kernel
private theorem row_132 : row 132 = 61780201 := by decide +kernel
private theorem row_133 : row 133 = 53857077 := by decide +kernel
private theorem row_134 : row 134 = 46363101 := by decide +kernel
private theorem row_135 : row 135 = 39447121 := by decide +kernel
private theorem row_136 : row 136 = 32982690 := by decide +kernel
private theorem row_137 : row 137 = 27120480 := by decide +kernel
private theorem row_138 : row 138 = 21732814 := by decide +kernel
private theorem row_139 : row 139 = 16972206 := by decide +kernel
private theorem row_140 : row 140 = 12709731 := by decide +kernel
private theorem row_141 : row 141 = 9099763 := by decide +kernel
private theorem row_142 : row 142 = 6012111 := by decide +kernel
private theorem row_143 : row 143 = 3603027 := by decide +kernel
private theorem row_144 : row 144 = 1741036 := by decide +kernel
private theorem row_145 : row 145 = 584286 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (131 + a)) 15 = 404263352 := by
  have h0 : sumTo (fun a => row (131 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (131 + a)) 1 = 70257708 :=
    advance h0 row_131
  have h2 : sumTo (fun a => row (131 + a)) 2 = 132037909 :=
    advance h1 row_132
  have h3 : sumTo (fun a => row (131 + a)) 3 = 185894986 :=
    advance h2 row_133
  have h4 : sumTo (fun a => row (131 + a)) 4 = 232258087 :=
    advance h3 row_134
  have h5 : sumTo (fun a => row (131 + a)) 5 = 271705208 :=
    advance h4 row_135
  have h6 : sumTo (fun a => row (131 + a)) 6 = 304687898 :=
    advance h5 row_136
  have h7 : sumTo (fun a => row (131 + a)) 7 = 331808378 :=
    advance h6 row_137
  have h8 : sumTo (fun a => row (131 + a)) 8 = 353541192 :=
    advance h7 row_138
  have h9 : sumTo (fun a => row (131 + a)) 9 = 370513398 :=
    advance h8 row_139
  have h10 : sumTo (fun a => row (131 + a)) 10 = 383223129 :=
    advance h9 row_140
  have h11 : sumTo (fun a => row (131 + a)) 11 = 392322892 :=
    advance h10 row_141
  have h12 : sumTo (fun a => row (131 + a)) 12 = 398335003 :=
    advance h11 row_142
  have h13 : sumTo (fun a => row (131 + a)) 13 = 401938030 :=
    advance h12 row_143
  have h14 : sumTo (fun a => row (131 + a)) 14 = 403679066 :=
    advance h13 row_144
  have h15 : sumTo (fun a => row (131 + a)) 15 = 404263352 :=
    advance h14 row_145
  exact h15

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank9
