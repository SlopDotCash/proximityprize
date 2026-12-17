/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank1

/-! Kernel values of the local-rank slices 25 through 43 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_25 : row 25 = 1989471840 := by decide +kernel
private theorem row_26 : row 26 = 1958310733 := by decide +kernel
private theorem row_27 : row 27 = 1927281069 := by decide +kernel
private theorem row_28 : row 28 = 1896267780 := by decide +kernel
private theorem row_29 : row 29 = 1865389086 := by decide +kernel
private theorem row_30 : row 30 = 1834529230 := by decide +kernel
private theorem row_31 : row 31 = 1803807717 := by decide +kernel
private theorem row_32 : row 32 = 1773108083 := by decide +kernel
private theorem row_33 : row 33 = 1742551136 := by decide +kernel
private theorem row_34 : row 34 = 1712019687 := by decide +kernel
private theorem row_35 : row 35 = 1681635865 := by decide +kernel
private theorem row_36 : row 36 = 1651281738 := by decide +kernel
private theorem row_37 : row 37 = 1621080774 := by decide +kernel
private theorem row_38 : row 38 = 1590914280 := by decide +kernel
private theorem row_39 : row 39 = 1560907081 := by decide +kernel
private theorem row_40 : row 40 = 1530939705 := by decide +kernel
private theorem row_41 : row 41 = 1501138352 := by decide +kernel
private theorem row_42 : row 42 = 1471382753 := by decide +kernel
private theorem row_43 : row 43 = 1441800501 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (25 + a)) 19 = 32553817410 := by
  have h0 : sumTo (fun a => row (25 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (25 + a)) 1 = 1989471840 :=
    advance h0 row_25
  have h2 : sumTo (fun a => row (25 + a)) 2 = 3947782573 :=
    advance h1 row_26
  have h3 : sumTo (fun a => row (25 + a)) 3 = 5875063642 :=
    advance h2 row_27
  have h4 : sumTo (fun a => row (25 + a)) 4 = 7771331422 :=
    advance h3 row_28
  have h5 : sumTo (fun a => row (25 + a)) 5 = 9636720508 :=
    advance h4 row_29
  have h6 : sumTo (fun a => row (25 + a)) 6 = 11471249738 :=
    advance h5 row_30
  have h7 : sumTo (fun a => row (25 + a)) 7 = 13275057455 :=
    advance h6 row_31
  have h8 : sumTo (fun a => row (25 + a)) 8 = 15048165538 :=
    advance h7 row_32
  have h9 : sumTo (fun a => row (25 + a)) 9 = 16790716674 :=
    advance h8 row_33
  have h10 : sumTo (fun a => row (25 + a)) 10 = 18502736361 :=
    advance h9 row_34
  have h11 : sumTo (fun a => row (25 + a)) 11 = 20184372226 :=
    advance h10 row_35
  have h12 : sumTo (fun a => row (25 + a)) 12 = 21835653964 :=
    advance h11 row_36
  have h13 : sumTo (fun a => row (25 + a)) 13 = 23456734738 :=
    advance h12 row_37
  have h14 : sumTo (fun a => row (25 + a)) 14 = 25047649018 :=
    advance h13 row_38
  have h15 : sumTo (fun a => row (25 + a)) 15 = 26608556099 :=
    advance h14 row_39
  have h16 : sumTo (fun a => row (25 + a)) 16 = 28139495804 :=
    advance h15 row_40
  have h17 : sumTo (fun a => row (25 + a)) 17 = 29640634156 :=
    advance h16 row_41
  have h18 : sumTo (fun a => row (25 + a)) 18 = 31112016909 :=
    advance h17 row_42
  have h19 : sumTo (fun a => row (25 + a)) 19 = 32553817410 :=
    advance h18 row_43
  exact h19

#print axioms block
end ProximityGap.TaperedPrefixHalfRank2
