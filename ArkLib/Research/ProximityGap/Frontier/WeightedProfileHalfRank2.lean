/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank1

/-! Kernel values of the local-rank slices 27 through 46 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_27 : row 27 = 1830233944 := by decide +kernel
private theorem row_28 : row 28 = 1800169526 := by decide +kernel
private theorem row_29 : row 29 = 1770126446 := by decide +kernel
private theorem row_30 : row 30 = 1740221644 := by decide +kernel
private theorem row_31 : row 31 = 1710341007 := by decide +kernel
private theorem row_32 : row 32 = 1680602766 := by decide +kernel
private theorem row_33 : row 33 = 1650892095 := by decide +kernel
private theorem row_34 : row 34 = 1621328534 := by decide +kernel
private theorem row_35 : row 35 = 1591796526 := by decide +kernel
private theorem row_36 : row 36 = 1562416938 := by decide +kernel
private theorem row_37 : row 37 = 1533073464 := by decide +kernel
private theorem row_38 : row 38 = 1503888316 := by decide +kernel
private theorem row_39 : row 39 = 1474744421 := by decide +kernel
private theorem row_40 : row 40 = 1445765354 := by decide +kernel
private theorem row_41 : row 41 = 1416833257 := by decide +kernel
private theorem row_42 : row 42 = 1388073086 := by decide +kernel
private theorem row_43 : row 43 = 1359366180 := by decide +kernel
private theorem row_44 : row 44 = 1330838894 := by decide +kernel
private theorem row_45 : row 45 = 1302371746 := by decide +kernel
private theorem row_46 : row 46 = 1274092508 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (27 + a)) 20 = 30987176652 := by
  have h0 : sumTo (fun a => row (27 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (27 + a)) 1 = 1830233944 :=
    advance h0 row_27
  have h2 : sumTo (fun a => row (27 + a)) 2 = 3630403470 :=
    advance h1 row_28
  have h3 : sumTo (fun a => row (27 + a)) 3 = 5400529916 :=
    advance h2 row_29
  have h4 : sumTo (fun a => row (27 + a)) 4 = 7140751560 :=
    advance h3 row_30
  have h5 : sumTo (fun a => row (27 + a)) 5 = 8851092567 :=
    advance h4 row_31
  have h6 : sumTo (fun a => row (27 + a)) 6 = 10531695333 :=
    advance h5 row_32
  have h7 : sumTo (fun a => row (27 + a)) 7 = 12182587428 :=
    advance h6 row_33
  have h8 : sumTo (fun a => row (27 + a)) 8 = 13803915962 :=
    advance h7 row_34
  have h9 : sumTo (fun a => row (27 + a)) 9 = 15395712488 :=
    advance h8 row_35
  have h10 : sumTo (fun a => row (27 + a)) 10 = 16958129426 :=
    advance h9 row_36
  have h11 : sumTo (fun a => row (27 + a)) 11 = 18491202890 :=
    advance h10 row_37
  have h12 : sumTo (fun a => row (27 + a)) 12 = 19995091206 :=
    advance h11 row_38
  have h13 : sumTo (fun a => row (27 + a)) 13 = 21469835627 :=
    advance h12 row_39
  have h14 : sumTo (fun a => row (27 + a)) 14 = 22915600981 :=
    advance h13 row_40
  have h15 : sumTo (fun a => row (27 + a)) 15 = 24332434238 :=
    advance h14 row_41
  have h16 : sumTo (fun a => row (27 + a)) 16 = 25720507324 :=
    advance h15 row_42
  have h17 : sumTo (fun a => row (27 + a)) 17 = 27079873504 :=
    advance h16 row_43
  have h18 : sumTo (fun a => row (27 + a)) 18 = 28410712398 :=
    advance h17 row_44
  have h19 : sumTo (fun a => row (27 + a)) 19 = 29713084144 :=
    advance h18 row_45
  have h20 : sumTo (fun a => row (27 + a)) 20 = 30987176652 :=
    advance h19 row_46
  exact h20

#print axioms block
end ProximityGap.WeightedProfileHalfRank2
