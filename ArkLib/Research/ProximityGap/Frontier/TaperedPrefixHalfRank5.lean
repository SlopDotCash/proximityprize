/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank4

/-! Kernel values of the local-rank slices 88 through 109 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixHalfRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_88 : row 88 = 308841405 := by decide +kernel
private theorem row_89 : row 89 = 290657056 := by decide +kernel
private theorem row_90 : row 90 = 272834205 := by decide +kernel
private theorem row_91 : row 91 = 255539277 := by decide +kernel
private theorem row_92 : row 92 = 238626232 := by decide +kernel
private theorem row_93 : row 93 = 222263346 := by decide +kernel
private theorem row_94 : row 94 = 206303322 := by decide +kernel
private theorem row_95 : row 95 = 190916305 := by decide +kernel
private theorem row_96 : row 96 = 175953723 := by decide +kernel
private theorem row_97 : row 97 = 161587608 := by decide +kernel
private theorem row_98 : row 98 = 147668095 := by decide +kernel
private theorem row_99 : row 99 = 134369121 := by decide +kernel
private theorem row_100 : row 100 = 121539510 := by decide +kernel
private theorem row_101 : row 101 = 109355122 := by decide +kernel
private theorem row_102 : row 102 = 97663452 := by decide +kernel
private theorem row_103 : row 103 = 86642301 := by decide +kernel
private theorem row_104 : row 104 = 76137817 := by decide +kernel
private theorem row_105 : row 105 = 66329760 := by decide +kernel
private theorem row_106 : row 106 = 57062913 := by decide +kernel
private theorem row_107 : row 107 = 48519013 := by decide +kernel
private theorem row_108 : row 108 = 40541460 := by decide +kernel
private theorem row_109 : row 109 = 33313986 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (88 + a)) 22 = 3342665029 := by
  have h0 : sumTo (fun a => row (88 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (88 + a)) 1 = 308841405 :=
    advance h0 row_88
  have h2 : sumTo (fun a => row (88 + a)) 2 = 599498461 :=
    advance h1 row_89
  have h3 : sumTo (fun a => row (88 + a)) 3 = 872332666 :=
    advance h2 row_90
  have h4 : sumTo (fun a => row (88 + a)) 4 = 1127871943 :=
    advance h3 row_91
  have h5 : sumTo (fun a => row (88 + a)) 5 = 1366498175 :=
    advance h4 row_92
  have h6 : sumTo (fun a => row (88 + a)) 6 = 1588761521 :=
    advance h5 row_93
  have h7 : sumTo (fun a => row (88 + a)) 7 = 1795064843 :=
    advance h6 row_94
  have h8 : sumTo (fun a => row (88 + a)) 8 = 1985981148 :=
    advance h7 row_95
  have h9 : sumTo (fun a => row (88 + a)) 9 = 2161934871 :=
    advance h8 row_96
  have h10 : sumTo (fun a => row (88 + a)) 10 = 2323522479 :=
    advance h9 row_97
  have h11 : sumTo (fun a => row (88 + a)) 11 = 2471190574 :=
    advance h10 row_98
  have h12 : sumTo (fun a => row (88 + a)) 12 = 2605559695 :=
    advance h11 row_99
  have h13 : sumTo (fun a => row (88 + a)) 13 = 2727099205 :=
    advance h12 row_100
  have h14 : sumTo (fun a => row (88 + a)) 14 = 2836454327 :=
    advance h13 row_101
  have h15 : sumTo (fun a => row (88 + a)) 15 = 2934117779 :=
    advance h14 row_102
  have h16 : sumTo (fun a => row (88 + a)) 16 = 3020760080 :=
    advance h15 row_103
  have h17 : sumTo (fun a => row (88 + a)) 17 = 3096897897 :=
    advance h16 row_104
  have h18 : sumTo (fun a => row (88 + a)) 18 = 3163227657 :=
    advance h17 row_105
  have h19 : sumTo (fun a => row (88 + a)) 19 = 3220290570 :=
    advance h18 row_106
  have h20 : sumTo (fun a => row (88 + a)) 20 = 3268809583 :=
    advance h19 row_107
  have h21 : sumTo (fun a => row (88 + a)) 21 = 3309351043 :=
    advance h20 row_108
  have h22 : sumTo (fun a => row (88 + a)) 22 = 3342665029 :=
    advance h21 row_109
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixHalfRank5
