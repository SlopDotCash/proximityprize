/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank0

/-! Kernel values of the local-rank slices 11 through 24 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_11 : row 11 = 2432672997 := by decide +kernel
private theorem row_12 : row 12 = 2400535768 := by decide +kernel
private theorem row_13 : row 13 = 2368524606 := by decide +kernel
private theorem row_14 : row 14 = 2336528762 := by decide +kernel
private theorem row_15 : row 15 = 2304657965 := by decide +kernel
private theorem row_16 : row 16 = 2272800903 := by decide +kernel
private theorem row_17 : row 17 = 2241068464 := by decide +kernel
private theorem row_18 : row 18 = 2209348755 := by decide +kernel
private theorem row_19 : row 19 = 2177753841 := by decide +kernel
private theorem row_20 : row 20 = 2146171230 := by decide +kernel
private theorem row_21 : row 21 = 2114714182 := by decide +kernel
private theorem row_22 : row 22 = 2083269588 := by decide +kernel
private theorem row_23 : row 23 = 2051951921 := by decide +kernel
private theorem row_24 : row 24 = 2020647437 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (11 + a)) 14 = 31160646419 := by
  have h0 : sumTo (fun a => row (11 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (11 + a)) 1 = 2432672997 :=
    advance h0 row_11
  have h2 : sumTo (fun a => row (11 + a)) 2 = 4833208765 :=
    advance h1 row_12
  have h3 : sumTo (fun a => row (11 + a)) 3 = 7201733371 :=
    advance h2 row_13
  have h4 : sumTo (fun a => row (11 + a)) 4 = 9538262133 :=
    advance h3 row_14
  have h5 : sumTo (fun a => row (11 + a)) 5 = 11842920098 :=
    advance h4 row_15
  have h6 : sumTo (fun a => row (11 + a)) 6 = 14115721001 :=
    advance h5 row_16
  have h7 : sumTo (fun a => row (11 + a)) 7 = 16356789465 :=
    advance h6 row_17
  have h8 : sumTo (fun a => row (11 + a)) 8 = 18566138220 :=
    advance h7 row_18
  have h9 : sumTo (fun a => row (11 + a)) 9 = 20743892061 :=
    advance h8 row_19
  have h10 : sumTo (fun a => row (11 + a)) 10 = 22890063291 :=
    advance h9 row_20
  have h11 : sumTo (fun a => row (11 + a)) 11 = 25004777473 :=
    advance h10 row_21
  have h12 : sumTo (fun a => row (11 + a)) 12 = 27088047061 :=
    advance h11 row_22
  have h13 : sumTo (fun a => row (11 + a)) 13 = 29139998982 :=
    advance h12 row_23
  have h14 : sumTo (fun a => row (11 + a)) 14 = 31160646419 :=
    advance h13 row_24
  exact h14

#print axioms block
end ProximityGap.TaperedPrefixHalfRank1
