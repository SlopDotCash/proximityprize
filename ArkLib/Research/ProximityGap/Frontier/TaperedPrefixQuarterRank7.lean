/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank6

/-! Kernel values of the local-rank slices 87 through 108 at rate 1/4.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.TaperedPrefixQuarterRank7
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open TaperedPrefixQuarterRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_87 : row 87 = 777720805 := by decide +kernel
private theorem row_88 : row 88 = 756806214 := by decide +kernel
private theorem row_89 : row 89 = 736081356 := by decide +kernel
private theorem row_90 : row 90 = 715443106 := by decide +kernel
private theorem row_91 : row 91 = 695004738 := by decide +kernel
private theorem row_92 : row 92 = 674662311 := by decide +kernel
private theorem row_93 : row 93 = 654530527 := by decide +kernel
private theorem row_94 : row 94 = 634504611 := by decide +kernel
private theorem row_95 : row 95 = 614700711 := by decide +kernel
private theorem row_96 : row 96 = 595013200 := by decide +kernel
private theorem row_97 : row 97 = 575559690 := by decide +kernel
private theorem row_98 : row 98 = 556233684 := by decide +kernel
private theorem row_99 : row 99 = 537154276 := by decide +kernel
private theorem row_100 : row 100 = 518214081 := by decide +kernel
private theorem row_101 : row 101 = 499533693 := by decide +kernel
private theorem row_102 : row 102 = 481004821 := by decide +kernel
private theorem row_103 : row 103 = 462749577 := by decide +kernel
private theorem row_104 : row 104 = 444658746 := by decide +kernel
private theorem row_105 : row 105 = 426855976 := by decide +kernel
private theorem row_106 : row 106 = 409231110 := by decide +kernel
private theorem row_107 : row 107 = 391909350 := by decide +kernel
private theorem row_108 : row 108 = 374779579 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (87 + a)) 22 = 12532352162 := by
  have h0 : sumTo (fun a => row (87 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (87 + a)) 1 = 777720805 :=
    advance h0 row_87
  have h2 : sumTo (fun a => row (87 + a)) 2 = 1534527019 :=
    advance h1 row_88
  have h3 : sumTo (fun a => row (87 + a)) 3 = 2270608375 :=
    advance h2 row_89
  have h4 : sumTo (fun a => row (87 + a)) 4 = 2986051481 :=
    advance h3 row_90
  have h5 : sumTo (fun a => row (87 + a)) 5 = 3681056219 :=
    advance h4 row_91
  have h6 : sumTo (fun a => row (87 + a)) 6 = 4355718530 :=
    advance h5 row_92
  have h7 : sumTo (fun a => row (87 + a)) 7 = 5010249057 :=
    advance h6 row_93
  have h8 : sumTo (fun a => row (87 + a)) 8 = 5644753668 :=
    advance h7 row_94
  have h9 : sumTo (fun a => row (87 + a)) 9 = 6259454379 :=
    advance h8 row_95
  have h10 : sumTo (fun a => row (87 + a)) 10 = 6854467579 :=
    advance h9 row_96
  have h11 : sumTo (fun a => row (87 + a)) 11 = 7430027269 :=
    advance h10 row_97
  have h12 : sumTo (fun a => row (87 + a)) 12 = 7986260953 :=
    advance h11 row_98
  have h13 : sumTo (fun a => row (87 + a)) 13 = 8523415229 :=
    advance h12 row_99
  have h14 : sumTo (fun a => row (87 + a)) 14 = 9041629310 :=
    advance h13 row_100
  have h15 : sumTo (fun a => row (87 + a)) 15 = 9541163003 :=
    advance h14 row_101
  have h16 : sumTo (fun a => row (87 + a)) 16 = 10022167824 :=
    advance h15 row_102
  have h17 : sumTo (fun a => row (87 + a)) 17 = 10484917401 :=
    advance h16 row_103
  have h18 : sumTo (fun a => row (87 + a)) 18 = 10929576147 :=
    advance h17 row_104
  have h19 : sumTo (fun a => row (87 + a)) 19 = 11356432123 :=
    advance h18 row_105
  have h20 : sumTo (fun a => row (87 + a)) 20 = 11765663233 :=
    advance h19 row_106
  have h21 : sumTo (fun a => row (87 + a)) 21 = 12157572583 :=
    advance h20 row_107
  have h22 : sumTo (fun a => row (87 + a)) 22 = 12532352162 :=
    advance h21 row_108
  exact h22

#print axioms block
end ProximityGap.TaperedPrefixQuarterRank7
