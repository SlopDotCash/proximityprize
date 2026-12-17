/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank4

/-! Kernel values of the local-rank slices 48 through 64 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_48 : row 48 = 1664908084 := by decide +kernel
private theorem row_49 : row 49 = 1640815926 := by decide +kernel
private theorem row_50 : row 50 = 1616748456 := by decide +kernel
private theorem row_51 : row 51 = 1592794168 := by decide +kernel
private theorem row_52 : row 52 = 1568862021 := by decide +kernel
private theorem row_53 : row 53 = 1545041577 := by decide +kernel
private theorem row_54 : row 54 = 1521241321 := by decide +kernel
private theorem row_55 : row 55 = 1497551901 := by decide +kernel
private theorem row_56 : row 56 = 1473881310 := by decide +kernel
private theorem row_57 : row 57 = 1450321300 := by decide +kernel
private theorem row_58 : row 58 = 1426779354 := by decide +kernel
private theorem row_59 : row 59 = 1403348346 := by decide +kernel
private theorem row_60 : row 60 = 1379935231 := by decide +kernel
private theorem row_61 : row 61 = 1356634023 := by decide +kernel
private theorem row_62 : row 62 = 1333351131 := by decide +kernel
private theorem row_63 : row 63 = 1310181727 := by decide +kernel
private theorem row_64 : row 64 = 1287031656 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (48 + a)) 17 = 25069427532 := by
  have h0 : sumTo (fun a => row (48 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (48 + a)) 1 = 1664908084 :=
    advance h0 row_48
  have h2 : sumTo (fun a => row (48 + a)) 2 = 3305724010 :=
    advance h1 row_49
  have h3 : sumTo (fun a => row (48 + a)) 3 = 4922472466 :=
    advance h2 row_50
  have h4 : sumTo (fun a => row (48 + a)) 4 = 6515266634 :=
    advance h3 row_51
  have h5 : sumTo (fun a => row (48 + a)) 5 = 8084128655 :=
    advance h4 row_52
  have h6 : sumTo (fun a => row (48 + a)) 6 = 9629170232 :=
    advance h5 row_53
  have h7 : sumTo (fun a => row (48 + a)) 7 = 11150411553 :=
    advance h6 row_54
  have h8 : sumTo (fun a => row (48 + a)) 8 = 12647963454 :=
    advance h7 row_55
  have h9 : sumTo (fun a => row (48 + a)) 9 = 14121844764 :=
    advance h8 row_56
  have h10 : sumTo (fun a => row (48 + a)) 10 = 15572166064 :=
    advance h9 row_57
  have h11 : sumTo (fun a => row (48 + a)) 11 = 16998945418 :=
    advance h10 row_58
  have h12 : sumTo (fun a => row (48 + a)) 12 = 18402293764 :=
    advance h11 row_59
  have h13 : sumTo (fun a => row (48 + a)) 13 = 19782228995 :=
    advance h12 row_60
  have h14 : sumTo (fun a => row (48 + a)) 14 = 21138863018 :=
    advance h13 row_61
  have h15 : sumTo (fun a => row (48 + a)) 15 = 22472214149 :=
    advance h14 row_62
  have h16 : sumTo (fun a => row (48 + a)) 16 = 23782395876 :=
    advance h15 row_63
  have h17 : sumTo (fun a => row (48 + a)) 17 = 25069427532 :=
    advance h16 row_64
  exact h17

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank5
