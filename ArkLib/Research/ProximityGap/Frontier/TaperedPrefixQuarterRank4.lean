/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank3

/-! Kernel values of the local-rank slices 35 through 47 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_35 : row 35 = 1985536596 := by decide +kernel
private theorem row_36 : row 36 = 1960324465 := by decide +kernel
private theorem row_37 : row 37 = 1935253005 := by decide +kernel
private theorem row_38 : row 38 = 1910233989 := by decide +kernel
private theorem row_39 : row 39 = 1885349881 := by decide +kernel
private theorem row_40 : row 40 = 1860512106 := by decide +kernel
private theorem row_41 : row 41 = 1835804088 := by decide +kernel
private theorem row_42 : row 42 = 1811136886 := by decide +kernel
private theorem row_43 : row 43 = 1786594902 := by decide +kernel
private theorem row_44 : row 44 = 1762088811 := by decide +kernel
private theorem row_45 : row 45 = 1737704011 := by decide +kernel
private theorem row_46 : row 46 = 1713350775 := by decide +kernel
private theorem row_47 : row 47 = 1689115515 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (35 + a)) 13 = 23873005030 := by
  have h0 : sumTo (fun a => row (35 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (35 + a)) 1 = 1985536596 :=
    advance h0 row_35
  have h2 : sumTo (fun a => row (35 + a)) 2 = 3945861061 :=
    advance h1 row_36
  have h3 : sumTo (fun a => row (35 + a)) 3 = 5881114066 :=
    advance h2 row_37
  have h4 : sumTo (fun a => row (35 + a)) 4 = 7791348055 :=
    advance h3 row_38
  have h5 : sumTo (fun a => row (35 + a)) 5 = 9676697936 :=
    advance h4 row_39
  have h6 : sumTo (fun a => row (35 + a)) 6 = 11537210042 :=
    advance h5 row_40
  have h7 : sumTo (fun a => row (35 + a)) 7 = 13373014130 :=
    advance h6 row_41
  have h8 : sumTo (fun a => row (35 + a)) 8 = 15184151016 :=
    advance h7 row_42
  have h9 : sumTo (fun a => row (35 + a)) 9 = 16970745918 :=
    advance h8 row_43
  have h10 : sumTo (fun a => row (35 + a)) 10 = 18732834729 :=
    advance h9 row_44
  have h11 : sumTo (fun a => row (35 + a)) 11 = 20470538740 :=
    advance h10 row_45
  have h12 : sumTo (fun a => row (35 + a)) 12 = 22183889515 :=
    advance h11 row_46
  have h13 : sumTo (fun a => row (35 + a)) 13 = 23873005030 :=
    advance h12 row_47
  exact h13

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank4
