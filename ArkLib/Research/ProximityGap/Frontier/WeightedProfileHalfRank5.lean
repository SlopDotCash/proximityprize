/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank4

/-! Kernel values of the local-rank slices 91 through 112 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_91 : row 91 = 222747993 := by decide +kernel
private theorem row_92 : row 92 = 207063256 := by decide +kernel
private theorem row_93 : row 93 = 191777730 := by decide +kernel
private theorem row_94 : row 94 = 177058674 := by decide +kernel
private theorem row_95 : row 95 = 162760312 := by decide +kernel
private theorem row_96 : row 96 = 149051778 := by decide +kernel
private theorem row_97 : row 97 = 135786015 := by decide +kernel
private theorem row_98 : row 98 = 123134050 := by decide +kernel
private theorem row_99 : row 99 = 110947527 := by decide +kernel
private theorem row_100 : row 100 = 99399384 := by decide +kernel
private theorem row_101 : row 101 = 88339948 := by decide +kernel
private theorem row_102 : row 102 = 77944086 := by decide +kernel
private theorem row_103 : row 103 = 68060790 := by decide +kernel
private theorem row_104 : row 104 = 58866874 := by decide +kernel
private theorem row_105 : row 105 = 50209977 := by decide +kernel
private theorem row_106 : row 106 = 42268878 := by decide +kernel
private theorem row_107 : row 107 = 34889845 := by decide +kernel
private theorem row_108 : row 108 = 28253640 := by decide +kernel
private theorem row_109 : row 109 = 22205142 := by decide +kernel
private theorem row_110 : row 110 = 16927114 := by decide +kernel
private theorem row_111 : row 111 = 12263028 := by decide +kernel
private theorem row_112 : row 112 = 8397666 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (91 + a)) 22 = 2088353707 := by
  have h0 : sumTo (fun a => row (91 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (91 + a)) 1 = 222747993 :=
    advance h0 row_91
  have h2 : sumTo (fun a => row (91 + a)) 2 = 429811249 :=
    advance h1 row_92
  have h3 : sumTo (fun a => row (91 + a)) 3 = 621588979 :=
    advance h2 row_93
  have h4 : sumTo (fun a => row (91 + a)) 4 = 798647653 :=
    advance h3 row_94
  have h5 : sumTo (fun a => row (91 + a)) 5 = 961407965 :=
    advance h4 row_95
  have h6 : sumTo (fun a => row (91 + a)) 6 = 1110459743 :=
    advance h5 row_96
  have h7 : sumTo (fun a => row (91 + a)) 7 = 1246245758 :=
    advance h6 row_97
  have h8 : sumTo (fun a => row (91 + a)) 8 = 1369379808 :=
    advance h7 row_98
  have h9 : sumTo (fun a => row (91 + a)) 9 = 1480327335 :=
    advance h8 row_99
  have h10 : sumTo (fun a => row (91 + a)) 10 = 1579726719 :=
    advance h9 row_100
  have h11 : sumTo (fun a => row (91 + a)) 11 = 1668066667 :=
    advance h10 row_101
  have h12 : sumTo (fun a => row (91 + a)) 12 = 1746010753 :=
    advance h11 row_102
  have h13 : sumTo (fun a => row (91 + a)) 13 = 1814071543 :=
    advance h12 row_103
  have h14 : sumTo (fun a => row (91 + a)) 14 = 1872938417 :=
    advance h13 row_104
  have h15 : sumTo (fun a => row (91 + a)) 15 = 1923148394 :=
    advance h14 row_105
  have h16 : sumTo (fun a => row (91 + a)) 16 = 1965417272 :=
    advance h15 row_106
  have h17 : sumTo (fun a => row (91 + a)) 17 = 2000307117 :=
    advance h16 row_107
  have h18 : sumTo (fun a => row (91 + a)) 18 = 2028560757 :=
    advance h17 row_108
  have h19 : sumTo (fun a => row (91 + a)) 19 = 2050765899 :=
    advance h18 row_109
  have h20 : sumTo (fun a => row (91 + a)) 20 = 2067693013 :=
    advance h19 row_110
  have h21 : sumTo (fun a => row (91 + a)) 21 = 2079956041 :=
    advance h20 row_111
  have h22 : sumTo (fun a => row (91 + a)) 22 = 2088353707 :=
    advance h21 row_112
  exact h22

#print axioms block
end ProximityGap.WeightedProfileHalfRank5
