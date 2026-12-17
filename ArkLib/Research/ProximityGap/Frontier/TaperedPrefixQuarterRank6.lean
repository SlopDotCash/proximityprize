/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank5

/-! Kernel values of the local-rank slices 65 through 86 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_65 : row 65 = 1263997266 := by decide +kernel
private theorem row_66 : row 66 = 1240983820 := by decide +kernel
private theorem row_67 : row 67 = 1218088860 := by decide +kernel
private theorem row_68 : row 68 = 1195217049 := by decide +kernel
private theorem row_69 : row 69 = 1172467141 := by decide +kernel
private theorem row_70 : row 70 = 1149743181 := by decide +kernel
private theorem row_71 : row 71 = 1127145153 := by decide +kernel
private theorem row_72 : row 72 = 1104576466 := by decide +kernel
private theorem row_73 : row 73 = 1082138352 := by decide +kernel
private theorem row_74 : row 74 = 1059733566 := by decide +kernel
private theorem row_75 : row 75 = 1037464606 := by decide +kernel
private theorem row_76 : row 76 = 1015233555 := by decide +kernel
private theorem row_77 : row 77 = 993144195 := by decide +kernel
private theorem row_78 : row 78 = 971097919 := by decide +kernel
private theorem row_79 : row 79 = 949199811 := by decide +kernel
private theorem row_80 : row 80 = 927350556 := by decide +kernel
private theorem row_81 : row 81 = 905656558 := by decide +kernel
private theorem row_82 : row 82 = 884017776 := by decide +kernel
private theorem row_83 : row 83 = 862541952 := by decide +kernel
private theorem row_84 : row 84 = 841128301 := by decide +kernel
private theorem row_85 : row 85 = 819885921 := by decide +kernel
private theorem row_86 : row 86 = 798713265 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (65 + a)) 22 = 22619525269 := by
  have h0 : sumTo (fun a => row (65 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (65 + a)) 1 = 1263997266 :=
    advance h0 row_65
  have h2 : sumTo (fun a => row (65 + a)) 2 = 2504981086 :=
    advance h1 row_66
  have h3 : sumTo (fun a => row (65 + a)) 3 = 3723069946 :=
    advance h2 row_67
  have h4 : sumTo (fun a => row (65 + a)) 4 = 4918286995 :=
    advance h3 row_68
  have h5 : sumTo (fun a => row (65 + a)) 5 = 6090754136 :=
    advance h4 row_69
  have h6 : sumTo (fun a => row (65 + a)) 6 = 7240497317 :=
    advance h5 row_70
  have h7 : sumTo (fun a => row (65 + a)) 7 = 8367642470 :=
    advance h6 row_71
  have h8 : sumTo (fun a => row (65 + a)) 8 = 9472218936 :=
    advance h7 row_72
  have h9 : sumTo (fun a => row (65 + a)) 9 = 10554357288 :=
    advance h8 row_73
  have h10 : sumTo (fun a => row (65 + a)) 10 = 11614090854 :=
    advance h9 row_74
  have h11 : sumTo (fun a => row (65 + a)) 11 = 12651555460 :=
    advance h10 row_75
  have h12 : sumTo (fun a => row (65 + a)) 12 = 13666789015 :=
    advance h11 row_76
  have h13 : sumTo (fun a => row (65 + a)) 13 = 14659933210 :=
    advance h12 row_77
  have h14 : sumTo (fun a => row (65 + a)) 14 = 15631031129 :=
    advance h13 row_78
  have h15 : sumTo (fun a => row (65 + a)) 15 = 16580230940 :=
    advance h14 row_79
  have h16 : sumTo (fun a => row (65 + a)) 16 = 17507581496 :=
    advance h15 row_80
  have h17 : sumTo (fun a => row (65 + a)) 17 = 18413238054 :=
    advance h16 row_81
  have h18 : sumTo (fun a => row (65 + a)) 18 = 19297255830 :=
    advance h17 row_82
  have h19 : sumTo (fun a => row (65 + a)) 19 = 20159797782 :=
    advance h18 row_83
  have h20 : sumTo (fun a => row (65 + a)) 20 = 21000926083 :=
    advance h19 row_84
  have h21 : sumTo (fun a => row (65 + a)) 21 = 21820812004 :=
    advance h20 row_85
  have h22 : sumTo (fun a => row (65 + a)) 22 = 22619525269 :=
    advance h21 row_86
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank6
