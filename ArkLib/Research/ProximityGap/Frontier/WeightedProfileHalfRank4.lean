/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank3

/-! Kernel values of the local-rank slices 69 through 90 at rate 1/2.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileHalfRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileHalfRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_69 : row 69 = 668904096 := by decide +kernel
private theorem row_70 : row 70 = 645211484 := by decide +kernel
private theorem row_71 : row 71 = 621720957 := by decide +kernel
private theorem row_72 : row 72 = 598580346 := by decide +kernel
private theorem row_73 : row 73 = 575656785 := by decide +kernel
private theorem row_74 : row 74 = 553099774 := by decide +kernel
private theorem row_75 : row 75 = 530775357 := by decide +kernel
private theorem row_76 : row 76 = 508834728 := by decide +kernel
private theorem row_77 : row 77 = 487142830 := by decide +kernel
private theorem row_78 : row 78 = 465852570 := by decide +kernel
private theorem row_79 : row 79 = 444827772 := by decide +kernel
private theorem row_80 : row 80 = 424223074 := by decide +kernel
private theorem row_81 : row 81 = 403901163 := by decide +kernel
private theorem row_82 : row 82 = 384018426 := by decide +kernel
private theorem row_83 : row 83 = 364436395 := by decide +kernel
private theorem row_84 : row 84 = 345313224 := by decide +kernel
private theorem row_85 : row 85 = 326509272 := by decide +kernel
private theorem row_86 : row 86 = 308184478 := by decide +kernel
private theorem row_87 : row 87 = 290198010 := by decide +kernel
private theorem row_88 : row 88 = 272711610 := by decide +kernel
private theorem row_89 : row 89 = 255583237 := by decide +kernel
private theorem row_90 : row 90 = 238976454 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (69 + a)) 22 = 9714662042 := by
  have h0 : sumTo (fun a => row (69 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (69 + a)) 1 = 668904096 :=
    advance h0 row_69
  have h2 : sumTo (fun a => row (69 + a)) 2 = 1314115580 :=
    advance h1 row_70
  have h3 : sumTo (fun a => row (69 + a)) 3 = 1935836537 :=
    advance h2 row_71
  have h4 : sumTo (fun a => row (69 + a)) 4 = 2534416883 :=
    advance h3 row_72
  have h5 : sumTo (fun a => row (69 + a)) 5 = 3110073668 :=
    advance h4 row_73
  have h6 : sumTo (fun a => row (69 + a)) 6 = 3663173442 :=
    advance h5 row_74
  have h7 : sumTo (fun a => row (69 + a)) 7 = 4193948799 :=
    advance h6 row_75
  have h8 : sumTo (fun a => row (69 + a)) 8 = 4702783527 :=
    advance h7 row_76
  have h9 : sumTo (fun a => row (69 + a)) 9 = 5189926357 :=
    advance h8 row_77
  have h10 : sumTo (fun a => row (69 + a)) 10 = 5655778927 :=
    advance h9 row_78
  have h11 : sumTo (fun a => row (69 + a)) 11 = 6100606699 :=
    advance h10 row_79
  have h12 : sumTo (fun a => row (69 + a)) 12 = 6524829773 :=
    advance h11 row_80
  have h13 : sumTo (fun a => row (69 + a)) 13 = 6928730936 :=
    advance h12 row_81
  have h14 : sumTo (fun a => row (69 + a)) 14 = 7312749362 :=
    advance h13 row_82
  have h15 : sumTo (fun a => row (69 + a)) 15 = 7677185757 :=
    advance h14 row_83
  have h16 : sumTo (fun a => row (69 + a)) 16 = 8022498981 :=
    advance h15 row_84
  have h17 : sumTo (fun a => row (69 + a)) 17 = 8349008253 :=
    advance h16 row_85
  have h18 : sumTo (fun a => row (69 + a)) 18 = 8657192731 :=
    advance h17 row_86
  have h19 : sumTo (fun a => row (69 + a)) 19 = 8947390741 :=
    advance h18 row_87
  have h20 : sumTo (fun a => row (69 + a)) 20 = 9220102351 :=
    advance h19 row_88
  have h21 : sumTo (fun a => row (69 + a)) 21 = 9475685588 :=
    advance h20 row_89
  have h22 : sumTo (fun a => row (69 + a)) 22 = 9714662042 :=
    advance h21 row_90
  exact h22

#print axioms block
end ProximityGap.WeightedProfileHalfRank4
