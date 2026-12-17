/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank5

/-! Kernel values of the local-rank slices 110 through 117 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_110 : row 110 = 26678590 := by decide +kernel
private theorem row_111 : row 111 = 20821017 := by decide +kernel
private theorem row_112 : row 112 = 15581847 := by decide +kernel
private theorem row_113 : row 113 = 11148856 := by decide +kernel
private theorem row_114 : row 114 = 7361187 := by decide +kernel
private theorem row_115 : row 115 = 4408665 := by decide +kernel
private theorem row_116 : row 116 = 2128978 := by decide +kernel
private theorem row_117 : row 117 = 714018 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (110 + a)) 8 = 88843158 := by
  have h0 : sumTo (fun a => row (110 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (110 + a)) 1 = 26678590 :=
    advance h0 row_110
  have h2 : sumTo (fun a => row (110 + a)) 2 = 47499607 :=
    advance h1 row_111
  have h3 : sumTo (fun a => row (110 + a)) 3 = 63081454 :=
    advance h2 row_112
  have h4 : sumTo (fun a => row (110 + a)) 4 = 74230310 :=
    advance h3 row_113
  have h5 : sumTo (fun a => row (110 + a)) 5 = 81591497 :=
    advance h4 row_114
  have h6 : sumTo (fun a => row (110 + a)) 6 = 86000162 :=
    advance h5 row_115
  have h7 : sumTo (fun a => row (110 + a)) 7 = 88129140 :=
    advance h6 row_116
  have h8 : sumTo (fun a => row (110 + a)) 8 = 88843158 :=
    advance h7 row_117
  exact h8

#print axioms block
end ProximityGap.TaperedPrefixHalfRank6
