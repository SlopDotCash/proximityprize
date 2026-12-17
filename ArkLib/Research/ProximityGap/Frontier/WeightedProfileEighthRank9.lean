/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank8

/-! Kernel values of the local-rank slices 64 through 76 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank9
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_64 : row 64 = 1814512865 := by decide +kernel
private theorem row_65 : row 65 = 1791282141 := by decide +kernel
private theorem row_66 : row 66 = 1768111605 := by decide +kernel
private theorem row_67 : row 67 = 1745077377 := by decide +kernel
private theorem row_68 : row 68 = 1722096458 := by decide +kernel
private theorem row_69 : row 69 = 1699245880 := by decide +kernel
private theorem row_70 : row 70 = 1676442326 := by decide +kernel
private theorem row_71 : row 71 = 1653763758 := by decide +kernel
private theorem row_72 : row 72 = 1631126523 := by decide +kernel
private theorem row_73 : row 73 = 1608609531 := by decide +kernel
private theorem row_74 : row 74 = 1586128775 := by decide +kernel
private theorem row_75 : row 75 = 1563764131 := by decide +kernel
private theorem row_76 : row 76 = 1541431220 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (64 + a)) 13 = 21801592590 := by
  have h0 : sumTo (fun a => row (64 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (64 + a)) 1 = 1814512865 :=
    advance h0 row_64
  have h2 : sumTo (fun a => row (64 + a)) 2 = 3605795006 :=
    advance h1 row_65
  have h3 : sumTo (fun a => row (64 + a)) 3 = 5373906611 :=
    advance h2 row_66
  have h4 : sumTo (fun a => row (64 + a)) 4 = 7118983988 :=
    advance h3 row_67
  have h5 : sumTo (fun a => row (64 + a)) 5 = 8841080446 :=
    advance h4 row_68
  have h6 : sumTo (fun a => row (64 + a)) 6 = 10540326326 :=
    advance h5 row_69
  have h7 : sumTo (fun a => row (64 + a)) 7 = 12216768652 :=
    advance h6 row_70
  have h8 : sumTo (fun a => row (64 + a)) 8 = 13870532410 :=
    advance h7 row_71
  have h9 : sumTo (fun a => row (64 + a)) 9 = 15501658933 :=
    advance h8 row_72
  have h10 : sumTo (fun a => row (64 + a)) 10 = 17110268464 :=
    advance h9 row_73
  have h11 : sumTo (fun a => row (64 + a)) 11 = 18696397239 :=
    advance h10 row_74
  have h12 : sumTo (fun a => row (64 + a)) 12 = 20260161370 :=
    advance h11 row_75
  have h13 : sumTo (fun a => row (64 + a)) 13 = 21801592590 :=
    advance h12 row_76
  exact h13

#print axioms block
end ProximityGap.WeightedProfileEighthRank9
