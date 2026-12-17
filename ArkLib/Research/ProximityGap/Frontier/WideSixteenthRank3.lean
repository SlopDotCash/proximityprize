/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Exact local-rank slices 60 through 76; splitting bounds verifier memory.
The rank is an upper bound supplied by triangular contact, not an exact-rank claim. -/
set_option autoImplicit false
namespace ProximityGap.WideSixteenthRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 190 (594 + 1 - a - j - i) (TriangularThree.allowance 228 i j a))
    (228 + 1 - 3 * a - 2 * j)) ((228 - 3 * a) / 2 + 1)

private theorem row_60 : row 60 = 8336937 := by decide +kernel
private theorem row_61 : row 61 = 7507396 := by decide +kernel
private theorem row_62 : row 62 = 6712098 := by decide +kernel
private theorem row_63 : row 63 = 5938926 := by decide +kernel
private theorem row_64 : row 64 = 5205301 := by decide +kernel
private theorem row_65 : row 65 = 4498959 := by decide +kernel
private theorem row_66 : row 66 = 3838080 := by decide +kernel
private theorem row_67 : row 67 = 3210235 := by decide +kernel
private theorem row_68 : row 68 = 2634381 := by decide +kernel
private theorem row_69 : row 69 = 2097906 := by decide +kernel
private theorem row_70 : row 70 = 1620562 := by decide +kernel
private theorem row_71 : row 71 = 1189536 := by decide +kernel
private theorem row_72 : row 72 = 825393 := by decide +kernel
private theorem row_73 : row 73 = 515101 := by decide +kernel
private theorem row_74 : row 74 = 280056 := by decide +kernel
private theorem row_75 : row 75 = 106989 := by decide +kernel
private theorem row_76 : row 76 = 18145 := by decide +kernel

-- Prove the addition step for a variable function. Reducing the concrete
-- row function again during the sum would recompute the entire block.
private theorem addRow {f : ℕ → ℕ} {n a b : ℕ} (ha : sumTo f n = a)
    (hb : f n = b) : sumTo f (n + 1) = a + b := by
  rw [sumTo, ha, hb]

/-- Kernel-checked sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (60 + a)) 17 = 54536001 := by
  have h : sumTo (fun a => row (60 + a)) 0 = 0 := rfl
  have h := addRow h row_60
  have h := addRow h row_61
  have h := addRow h row_62
  have h := addRow h row_63
  have h := addRow h row_64
  have h := addRow h row_65
  have h := addRow h row_66
  have h := addRow h row_67
  have h := addRow h row_68
  have h := addRow h row_69
  have h := addRow h row_70
  have h := addRow h row_71
  have h := addRow h row_72
  have h := addRow h row_73
  have h := addRow h row_74
  have h := addRow h row_75
  exact addRow h row_76

#print axioms block
end ProximityGap.WideSixteenthRank3
