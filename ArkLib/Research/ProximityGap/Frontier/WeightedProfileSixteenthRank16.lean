/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank15

/-! Kernel values of the local-rank slices 86 through 96 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank16
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_86 : row 86 = 2078556143 := by decide +kernel
private theorem row_87 : row 87 = 2054119307 := by decide +kernel
private theorem row_88 : row 88 = 2029803332 := by decide +kernel
private theorem row_89 : row 89 = 2005677510 := by decide +kernel
private theorem row_90 : row 90 = 1981661716 := by decide +kernel
private theorem row_91 : row 91 = 1957826028 := by decide +kernel
private theorem row_92 : row 92 = 1934090129 := by decide +kernel
private theorem row_93 : row 93 = 1910524901 := by decide +kernel
private theorem row_94 : row 94 = 1887049817 := by decide +kernel
private theorem row_95 : row 95 = 1863736581 := by decide +kernel
private theorem row_96 : row 96 = 1840504438 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (86 + a)) 11 = 21543549902 := by
  have h0 : sumTo (fun a => row (86 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (86 + a)) 1 = 2078556143 :=
    advance h0 row_86
  have h2 : sumTo (fun a => row (86 + a)) 2 = 4132675450 :=
    advance h1 row_87
  have h3 : sumTo (fun a => row (86 + a)) 3 = 6162478782 :=
    advance h2 row_88
  have h4 : sumTo (fun a => row (86 + a)) 4 = 8168156292 :=
    advance h3 row_89
  have h5 : sumTo (fun a => row (86 + a)) 5 = 10149818008 :=
    advance h4 row_90
  have h6 : sumTo (fun a => row (86 + a)) 6 = 12107644036 :=
    advance h5 row_91
  have h7 : sumTo (fun a => row (86 + a)) 7 = 14041734165 :=
    advance h6 row_92
  have h8 : sumTo (fun a => row (86 + a)) 8 = 15952259066 :=
    advance h7 row_93
  have h9 : sumTo (fun a => row (86 + a)) 9 = 17839308883 :=
    advance h8 row_94
  have h10 : sumTo (fun a => row (86 + a)) 10 = 19703045464 :=
    advance h9 row_95
  have h11 : sumTo (fun a => row (86 + a)) 11 = 21543549902 :=
    advance h10 row_96
  exact h11

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank16
