/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank0

/-! Kernel values of the local-rank slices 12 through 26 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_12 : row 12 = 2290494526 := by decide +kernel
private theorem row_13 : row 13 = 2259281850 := by decide +kernel
private theorem row_14 : row 14 = 2228195964 := by decide +kernel
private theorem row_15 : row 15 = 2197127811 := by decide +kernel
private theorem row_16 : row 16 = 2166185798 := by decide +kernel
private theorem row_17 : row 17 = 2135260299 := by decide +kernel
private theorem row_18 : row 18 = 2104460886 := by decide +kernel
private theorem row_19 : row 19 = 2073677346 := by decide +kernel
private theorem row_20 : row 20 = 2043020434 := by decide +kernel
private theorem row_21 : row 21 = 2012379332 := by decide +kernel
private theorem row_22 : row 22 = 1981865996 := by decide +kernel
private theorem row_23 : row 23 = 1951368985 := by decide +kernel
private theorem row_24 : row 24 = 1921001474 := by decide +kernel
private theorem row_25 : row 25 = 1890651381 := by decide +kernel
private theorem row_26 : row 26 = 1860433118 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (12 + a)) 15 = 31115405200 := by
  have h0 : sumTo (fun a => row (12 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (12 + a)) 1 = 2290494526 :=
    advance h0 row_12
  have h2 : sumTo (fun a => row (12 + a)) 2 = 4549776376 :=
    advance h1 row_13
  have h3 : sumTo (fun a => row (12 + a)) 3 = 6777972340 :=
    advance h2 row_14
  have h4 : sumTo (fun a => row (12 + a)) 4 = 8975100151 :=
    advance h3 row_15
  have h5 : sumTo (fun a => row (12 + a)) 5 = 11141285949 :=
    advance h4 row_16
  have h6 : sumTo (fun a => row (12 + a)) 6 = 13276546248 :=
    advance h5 row_17
  have h7 : sumTo (fun a => row (12 + a)) 7 = 15381007134 :=
    advance h6 row_18
  have h8 : sumTo (fun a => row (12 + a)) 8 = 17454684480 :=
    advance h7 row_19
  have h9 : sumTo (fun a => row (12 + a)) 9 = 19497704914 :=
    advance h8 row_20
  have h10 : sumTo (fun a => row (12 + a)) 10 = 21510084246 :=
    advance h9 row_21
  have h11 : sumTo (fun a => row (12 + a)) 11 = 23491950242 :=
    advance h10 row_22
  have h12 : sumTo (fun a => row (12 + a)) 12 = 25443319227 :=
    advance h11 row_23
  have h13 : sumTo (fun a => row (12 + a)) 13 = 27364320701 :=
    advance h12 row_24
  have h14 : sumTo (fun a => row (12 + a)) 14 = 29254972082 :=
    advance h13 row_25
  have h15 : sumTo (fun a => row (12 + a)) 15 = 31115405200 :=
    advance h14 row_26
  exact h15

#print axioms block
end ProximityGap.WeightedProfileHalfRank1
