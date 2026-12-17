/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank16

/-! Kernel values of the local-rank slices 97 through 109 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank17
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_97 : row 97 = 1817425932 := by decide +kernel
private theorem row_98 : row 98 = 1794420062 := by decide +kernel
private theorem row_99 : row 99 = 1771560230 := by decide +kernel
private theorem row_100 : row 100 = 1748765171 := by decide +kernel
private theorem row_101 : row 101 = 1726109163 := by decide +kernel
private theorem row_102 : row 102 = 1703510659 := by decide +kernel
private theorem row_103 : row 103 = 1681044831 := by decide +kernel
private theorem row_104 : row 104 = 1658629832 := by decide +kernel
private theorem row_105 : row 105 = 1636341746 := by decide +kernel
private theorem row_106 : row 106 = 1614098408 := by decide +kernel
private theorem row_107 : row 107 = 1591976832 := by decide +kernel
private theorem row_108 : row 108 = 1569894517 := by decide +kernel
private theorem row_109 : row 109 = 1547929425 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (97 + a)) 13 = 21861706808 := by
  have h0 : sumTo (fun a => row (97 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (97 + a)) 1 = 1817425932 :=
    advance h0 row_97
  have h2 : sumTo (fun a => row (97 + a)) 2 = 3611845994 :=
    advance h1 row_98
  have h3 : sumTo (fun a => row (97 + a)) 3 = 5383406224 :=
    advance h2 row_99
  have h4 : sumTo (fun a => row (97 + a)) 4 = 7132171395 :=
    advance h3 row_100
  have h5 : sumTo (fun a => row (97 + a)) 5 = 8858280558 :=
    advance h4 row_101
  have h6 : sumTo (fun a => row (97 + a)) 6 = 10561791217 :=
    advance h5 row_102
  have h7 : sumTo (fun a => row (97 + a)) 7 = 12242836048 :=
    advance h6 row_103
  have h8 : sumTo (fun a => row (97 + a)) 8 = 13901465880 :=
    advance h7 row_104
  have h9 : sumTo (fun a => row (97 + a)) 9 = 15537807626 :=
    advance h8 row_105
  have h10 : sumTo (fun a => row (97 + a)) 10 = 17151906034 :=
    advance h9 row_106
  have h11 : sumTo (fun a => row (97 + a)) 11 = 18743882866 :=
    advance h10 row_107
  have h12 : sumTo (fun a => row (97 + a)) 12 = 20313777383 :=
    advance h11 row_108
  have h13 : sumTo (fun a => row (97 + a)) 13 = 21861706808 :=
    advance h12 row_109
  exact h13

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank17
