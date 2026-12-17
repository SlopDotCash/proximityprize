/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank7

/-! Kernel values of the local-rank slices 53 through 63 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank8
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_53 : row 53 = 2077991196 := by decide +kernel
private theorem row_54 : row 54 = 2053358130 := by decide +kernel
private theorem row_55 : row 55 = 2028910026 := by decide +kernel
private theorem row_56 : row 56 = 2004565415 := by decide +kernel
private theorem row_57 : row 57 = 1980396127 := by decide +kernel
private theorem row_58 : row 58 = 1956320483 := by decide +kernel
private theorem row_59 : row 59 = 1932411135 := by decide +kernel
private theorem row_60 : row 60 = 1908586176 := by decide +kernel
private theorem row_61 : row 61 = 1884919098 := by decide +kernel
private theorem row_62 : row 62 = 1861327748 := by decide +kernel
private theorem row_63 : row 63 = 1837886476 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (53 + a)) 11 = 21526672010 := by
  have h0 : sumTo (fun a => row (53 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (53 + a)) 1 = 2077991196 :=
    advance h0 row_53
  have h2 : sumTo (fun a => row (53 + a)) 2 = 4131349326 :=
    advance h1 row_54
  have h3 : sumTo (fun a => row (53 + a)) 3 = 6160259352 :=
    advance h2 row_55
  have h4 : sumTo (fun a => row (53 + a)) 4 = 8164824767 :=
    advance h3 row_56
  have h5 : sumTo (fun a => row (53 + a)) 5 = 10145220894 :=
    advance h4 row_57
  have h6 : sumTo (fun a => row (53 + a)) 6 = 12101541377 :=
    advance h5 row_58
  have h7 : sumTo (fun a => row (53 + a)) 7 = 14033952512 :=
    advance h6 row_59
  have h8 : sumTo (fun a => row (53 + a)) 8 = 15942538688 :=
    advance h7 row_60
  have h9 : sumTo (fun a => row (53 + a)) 9 = 17827457786 :=
    advance h8 row_61
  have h10 : sumTo (fun a => row (53 + a)) 10 = 19688785534 :=
    advance h9 row_62
  have h11 : sumTo (fun a => row (53 + a)) 11 = 21526672010 :=
    advance h10 row_63
  exact h11

#print axioms block
end ProximityGap.WeightedProfileEighthRank8
