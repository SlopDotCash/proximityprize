/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Exact local-rank slices 20 through 39; splitting bounds verifier memory.
The rank is an upper bound supplied by triangular contact, not an exact-rank claim. -/
set_option autoImplicit false
namespace ProximityGap.WideSixteenthRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 190 (594 + 1 - a - j - i) (TriangularThree.allowance 228 i j a))
    (228 + 1 - 3 * a - 2 * j)) ((228 - 3 * a) / 2 + 1)

private theorem row_20 : row 20 = 53423148 := by decide +kernel
private theorem row_21 : row 21 = 51929298 := by decide +kernel
private theorem row_22 : row 22 = 50462982 := by decide +kernel
private theorem row_23 : row 23 = 49015344 := by decide +kernel
private theorem row_24 : row 24 = 47596416 := by decide +kernel
private theorem row_25 : row 25 = 46197375 := by decide +kernel
private theorem row_26 : row 26 = 44828472 := by decide +kernel
private theorem row_27 : row 27 = 43480899 := by decide +kernel
private theorem row_28 : row 28 = 42165144 := by decide +kernel
private theorem row_29 : row 29 = 40872396 := by decide +kernel
private theorem row_30 : row 30 = 39612162 := by decide +kernel
private theorem row_31 : row 31 = 38372326 := by decide +kernel
private theorem row_32 : row 32 = 37160613 := by decide +kernel
private theorem row_33 : row 33 = 35964951 := by decide +kernel
private theorem row_34 : row 34 = 34793536 := by decide +kernel
private theorem row_35 : row 35 = 33634419 := by decide +kernel
private theorem row_36 : row 36 = 32496285 := by decide +kernel
private theorem row_37 : row 37 = 31367290 := by decide +kernel
private theorem row_38 : row 38 = 30256626 := by decide +kernel
private theorem row_39 : row 39 = 29152536 := by decide +kernel

-- Prove the addition step for a variable function. Reducing the concrete
-- row function again during the sum would recompute the entire block.
private theorem addRow {f : ℕ → ℕ} {n a b : ℕ} (ha : sumTo f n = a)
    (hb : f n = b) : sumTo f (n + 1) = a + b := by
  rw [sumTo, ha, hb]

/-- Kernel-checked sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (20 + a)) 20 = 812782218 := by
  have h : sumTo (fun a => row (20 + a)) 0 = 0 := rfl
  have h := addRow h row_20
  have h := addRow h row_21
  have h := addRow h row_22
  have h := addRow h row_23
  have h := addRow h row_24
  have h := addRow h row_25
  have h := addRow h row_26
  have h := addRow h row_27
  have h := addRow h row_28
  have h := addRow h row_29
  have h := addRow h row_30
  have h := addRow h row_31
  have h := addRow h row_32
  have h := addRow h row_33
  have h := addRow h row_34
  have h := addRow h row_35
  have h := addRow h row_36
  have h := addRow h row_37
  have h := addRow h row_38
  exact addRow h row_39

#print axioms block
end ProximityGap.WideSixteenthRank1
