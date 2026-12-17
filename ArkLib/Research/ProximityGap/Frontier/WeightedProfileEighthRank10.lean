/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank9

/-! Kernel values of the local-rank slices 77 through 93 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank10
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_77 : row 77 = 1519210902 := by decide +kernel
private theorem row_78 : row 78 = 1497018408 := by decide +kernel
private theorem row_79 : row 79 = 1474935600 := by decide +kernel
private theorem row_80 : row 80 = 1452877301 := by decide +kernel
private theorem row_81 : row 81 = 1430926393 := by decide +kernel
private theorem row_82 : row 82 = 1408997273 := by decide +kernel
private theorem row_83 : row 83 = 1387173861 := by decide +kernel
private theorem row_84 : row 84 = 1365370110 := by decide +kernel
private theorem row_85 : row 85 = 1343670996 := by decide +kernel
private theorem row_86 : row 86 = 1321990010 := by decide +kernel
private theorem row_87 : row 87 = 1300413202 := by decide +kernel
private theorem row_88 : row 88 = 1278853583 := by decide +kernel
private theorem row_89 : row 89 = 1257398295 := by decide +kernel
private theorem row_90 : row 90 = 1235959851 := by decide +kernel
private theorem row_91 : row 91 = 1214626503 := by decide +kernel
private theorem row_92 : row 92 = 1193310248 := by decide +kernel
private theorem row_93 : row 93 = 1172100466 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (77 + a)) 17 = 22854833002 := by
  have h0 : sumTo (fun a => row (77 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (77 + a)) 1 = 1519210902 :=
    advance h0 row_77
  have h2 : sumTo (fun a => row (77 + a)) 2 = 3016229310 :=
    advance h1 row_78
  have h3 : sumTo (fun a => row (77 + a)) 3 = 4491164910 :=
    advance h2 row_79
  have h4 : sumTo (fun a => row (77 + a)) 4 = 5944042211 :=
    advance h3 row_80
  have h5 : sumTo (fun a => row (77 + a)) 5 = 7374968604 :=
    advance h4 row_81
  have h6 : sumTo (fun a => row (77 + a)) 6 = 8783965877 :=
    advance h5 row_82
  have h7 : sumTo (fun a => row (77 + a)) 7 = 10171139738 :=
    advance h6 row_83
  have h8 : sumTo (fun a => row (77 + a)) 8 = 11536509848 :=
    advance h7 row_84
  have h9 : sumTo (fun a => row (77 + a)) 9 = 12880180844 :=
    advance h8 row_85
  have h10 : sumTo (fun a => row (77 + a)) 10 = 14202170854 :=
    advance h9 row_86
  have h11 : sumTo (fun a => row (77 + a)) 11 = 15502584056 :=
    advance h10 row_87
  have h12 : sumTo (fun a => row (77 + a)) 12 = 16781437639 :=
    advance h11 row_88
  have h13 : sumTo (fun a => row (77 + a)) 13 = 18038835934 :=
    advance h12 row_89
  have h14 : sumTo (fun a => row (77 + a)) 14 = 19274795785 :=
    advance h13 row_90
  have h15 : sumTo (fun a => row (77 + a)) 15 = 20489422288 :=
    advance h14 row_91
  have h16 : sumTo (fun a => row (77 + a)) 16 = 21682732536 :=
    advance h15 row_92
  have h17 : sumTo (fun a => row (77 + a)) 17 = 22854833002 :=
    advance h16 row_93
  exact h17

#print axioms block
end ProximityGap.WeightedProfileEighthRank10
