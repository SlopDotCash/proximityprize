/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The order-eight branch of seven-cubic rigidity

Seven distinct degree-at-most-three evaluation words each have exactly five
hits on a common eight-site word, over every field with `y^4 = -1` and `2 ≠ 0`.
The exhaustive inverse classification and upper bound are written/exact replay,
not claimed as Lean consequences of this module.
-/
set_option autoImplicit false
namespace ProximityGap.SixteenCubicSevenRigidity
variable {F : Type*} [Field F]

def cubic (c : Fin 4 → F) (x : F) : F := c 0+c 1*x+c 2*x^2+c 3*x^3

def center (y : F) : Fin 8 → F := ![-8*y, -8*(y^2+y^3), 8, 0, 0, 0, 0, 0]

def decoder (y : F) : Fin 7 → Fin 4 → F :=
  ![![-2 * y^3 - 2 * y, 2 * y^3 - 4 * y^2 - 2 * y, -2 * y^3 - 2 * y - 4, 2 * y^3 - 2 * y],
    ![2 - 2 * y, -2 * y^2 - 2 * y, -2 * y - 2, 2 * y^2 - 2 * y],
    ![-4 * y^2, -4 * y^2, -4, -4],
    ![4 - 4 * y, -4 * y^3 - 4, 4 * y^3 - 4 * y^2, 4 * y^2 - 4 * y],
    ![2 - 2 * y^2, -2 * y^2 - 4 * y + 2, 2 * y^2 - 4 * y - 2, 2 * y^2 - 2],
    ![-4 * y^3, -4 * y, -4 * y, 4 * y^3],
    ![0, 0, 0, 0]]

def supports : Fin 7 → Finset (Fin 8) :=
  ![{1, 2, 3, 5, 6}, {0, 2, 4, 5, 6}, {1, 2, 3, 4, 7}, {0, 2, 3, 5, 7}, {0, 1, 4, 5, 7}, {0, 1, 3, 6, 7}, {3, 4, 5, 6, 7}]

def residual (y : F) : Fin 7 → Fin 8 → F :=
  ![![-4 * y^2 - 4, 0, 0, 0, -8 * y^3 + 4 * y^2 - 4, 0, 0, 8 * y^2 - 8 * y],
    ![0, 4 * y^3 + 4 * y^2 - 4 * y + 4, 0, 4 * y^3 + 4, 0, 0, 0, 4 * y^2 - 4 * y],
    ![-8 * y^2 + 8 * y - 8, 0, 0, 0, 0, 8 * y^3 - 8 * y^2, -8 * y^2, 0],
    ![0, 8 * y^3 + 8 * y^2 - 16 * y + 16, 0, 0, 8 * y^3 - 8 * y^2 + 8, 0, -8 * y^3 + 8 * y^2 - 8 * y, 0],
    ![0, 0, -4 * y^3 + 4 * y, 8 * y^3 + 8, 0, 0, 4 * y^3 - 8 * y^2 + 4 * y, 0],
    ![0, 0, -8 * y^3 + 8 * y - 8, 0, -8 * y^3, -8 * y^3 + 8 * y^2, 0, 0],
    ![8 * y, 8 * y^3 + 8 * y^2, -8, 0, 0, 0, 0, 0]]

theorem residual_identity (y : F) (hy : y^4+1 = 0) (h : Fin 7) (i : Fin 8) :
    cubic (decoder y h) (y^i.val) - center y i = residual y h i := by
  fin_cases h <;> fin_cases i
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^2 - 2 * y) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^5 - 4 * y^3 - 2 * y - 8) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^8 - 2 * y^6 - 2 * y^5 - 2 * y^4 - 2 * y^3 - 2 * y) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^11 - 2 * y^9 - 4 * y^7 - 4 * y^4 + 6 * y^3 - 4 * y^2 - 2 * y + 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^14 - 2 * y^12 - 2 * y^10 - 2 * y^9 + 2 * y^8 - 2 * y^7 - 2 * y^6 + 2 * y^5 - 2 * y^3 - 2 * y) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^17 - 2 * y^15 - 2 * y^13 - 4 * y^8 + 2 * y^5 - 2 * y^3 - 2 * y) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^20 - 2 * y^18 - 2 * y^16 + 2 * y^14 - 2 * y^13 + 2 * y^12 - 2 * y^11 - 6 * y^10 + 2 * y^9 - 2 * y^8 + 2 * y^7 + 8 * y^6 - 6 * y^5 - 2 * y^3 - 8 * y^2 + 6 * y) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y - 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^4 - 2 * y^3 - 2 * y - 6) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^7 - 2 * y^6 - 4 * y^3 - 2 * y - 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^10 - 2 * y^9 - 2 * y^6 - 2 * y^4 - 2 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^13 - 2 * y^12 - 2 * y^9 + 2 * y^8 - 2 * y^7 - 2 * y^6 + 2 * y^5 - 2 * y^4 - 2 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^16 - 2 * y^15 - 2 * y^12 + 2 * y^11 - 2 * y^9 - 2 * y^7 + 2 * y^5 - 2 * y^4 - 2 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^19 - 2 * y^18 - 2 * y^15 + 2 * y^14 - 4 * y^10 + 4 * y^6 - 2 * y^5 - 2 * y^4 - 4 * y^2 + 2 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^2 - 8) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^5 - 4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^8 - 4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^11 + 4 * y^7 - 4 * y^6 - 8 * y^3 + 4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^14 + 4 * y^10 - 4 * y^8 - 4 * y^6 + 4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (-4 * y^17 + 4 * y^13 - 4 * y^10 - 4 * y^9 + 4 * y^6 - 4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (8 * y - 12) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^4 - 4 * y^2 - 4 * y - 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^7 - 4 * y^6 + 4 * y^5 - 4 * y^4 - 4 * y^3 - 4 * y + 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^10 - 4 * y^9 + 4 * y^7 - 8 * y^6 + 4 * y^5 - 8 * y^3 + 8 * y^2 - 4 * y - 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^13 - 4 * y^12 - 4 * y^4 - 4 * y + 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^16 - 4 * y^15 - 4 * y^12 + 8 * y^11 - 4 * y^10 + 4 * y^8 - 8 * y^7 + 4 * y^6 - 4 * y^5 - 4 * y^4 + 8 * y^3 - 8 * y^2 + 4 * y + 4) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^19 - 4 * y^18 - 4 * y^15 + 4 * y^14 + 4 * y^13 - 4 * y^12 + 4 * y^11 - 4 * y^10 - 4 * y^9 + 4 * y^8 - 4 * y^7 + 4 * y^5 - 4 * y^4 - 4 * y + 4) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^4 - 4 * y - 6) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^7 - 2 * y^5 + 2 * y^4 - 6 * y^3 - 2 * y^2 - 6) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^10 - 2 * y^8 - 4 * y^5 - 2 * y^2 + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^13 - 2 * y^11 - 2 * y^9 + 2 * y^8 - 2 * y^7 - 2 * y^6 + 2 * y^5 - 2 * y^4 - 2 * y^2 + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^16 - 2 * y^14 - 2 * y^12 + 4 * y^10 - 4 * y^9 - 4 * y^6 + 4 * y^5 - 2 * y^4 - 4 * y^3 + 6 * y^2 - 4 * y + 2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (2 * y^19 - 2 * y^17 - 2 * y^15 + 2 * y^13 + 2 * y^12 - 2 * y^11 - 2 * y^10 - 2 * y^9 - 2 * y^8 + 2 * y^7 + 2 * y^6 - 2 * y^4 - 2 * y^2 + 2) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^5 - 8 * y) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^8 - 4 * y^4 - 4 * y^3) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^11 - 4 * y^7 - 4 * y^5 + 4 * y^3) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^14 - 4 * y^10 - 4 * y^7 + 4 * y^6 + 4 * y^3 - 8 * y^2) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^17 - 4 * y^13 - 4 * y^3) * hy
  · norm_num [cubic, decoder, center, residual]
    linear_combination (4 * y^20 - 4 * y^16 + 4 * y^12 - 4 * y^11 - 4 * y^8 + 4 * y^7 - 4 * y^3) * hy
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring
  · norm_num [cubic, decoder, center, residual] <;> ring

theorem residual_zero_iff (y : F) (hy : y^4+1 = 0) (hodd : (2:F) ≠ 0)
    (h : Fin 7) (i : Fin 8) : residual y h i = 0 ↔ i ∈ supports h := by
  fin_cases h <;> fin_cases i
  · have hn : (-4 * y^2 - 4 : F) ≠ 0 := by
      intro hz
      have hp : (-4 * y^2 - 4) * (y^2 - 1) = (2:F)^3 := by
        linear_combination (-4) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (-8 * y^3 + 4 * y^2 - 4 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^3 + 4 * y^2 - 4) * (y^2 + 2 * y + 1) = (2:F)^3 := by
        linear_combination (-8 * y - 12) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (8 * y^2 - 8 * y : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^2 - 8 * y) * (y^3 - y^2 - y - 1) = (2:F)^4 := by
        linear_combination (8 * y - 16) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · have hn : (4 * y^3 + 4 * y^2 - 4 * y + 4 : F) ≠ 0 := by
      intro hz
      have hp : (4 * y^3 + 4 * y^2 - 4 * y + 4) * (-y^2 - y) = (2:F)^3 := by
        linear_combination (-4 * y - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · have hn : (4 * y^3 + 4 : F) ≠ 0 := by
      intro hz
      have hp : (4 * y^3 + 4) * (-y^3 - y^2 - y + 1) = (2:F)^3 := by
        linear_combination (-4 * y^2 - 4 * y - 4) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (4 * y^2 - 4 * y : F) ≠ 0 := by
      intro hz
      have hp : (4 * y^2 - 4 * y) * (y^3 - y^2 - y - 1) = (2:F)^3 := by
        linear_combination (4 * y - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (-8 * y^2 + 8 * y - 8 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^2 + 8 * y - 8) * (y^3 + y^2 - 1) = (2:F)^3 := by
        linear_combination (-8 * y) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (8 * y^3 - 8 * y^2 : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^3 - 8 * y^2) * (y^3 + y^2 - y - 1) = (2:F)^4 := by
        linear_combination (8 * y^2 - 16) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (-8 * y^2 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^2) * (y^2) = (2:F)^3 := by
        linear_combination (-8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (8 * y^3 + 8 * y^2 - 16 * y + 16 : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^3 + 8 * y^2 - 16 * y + 16) * (-y^3 - 3 * y^2 - 3 * y - 1) = (2:F)^4 := by
        linear_combination (-8 * y^2 - 32 * y - 32) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (8 * y^3 - 8 * y^2 + 8 : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^3 - 8 * y^2 + 8) * (y^2 + y + 1) = (2:F)^3 := by
        linear_combination (8 * y) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · have hn : (-8 * y^3 + 8 * y^2 - 8 * y : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^3 + 8 * y^2 - 8 * y) * (y^3 + y^2 + y) = (2:F)^3 := by
        linear_combination (-8 * y^2 - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (-4 * y^3 + 4 * y : F) ≠ 0 := by
      intro hz
      have hp : (-4 * y^3 + 4 * y) * (-y^3 + y) = (2:F)^3 := by
        linear_combination (4 * y^2 - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (8 * y^3 + 8 : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^3 + 8) * (-y^3 - y^2 - y + 1) = (2:F)^4 := by
        linear_combination (-8 * y^2 - 8 * y - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (4 * y^3 - 8 * y^2 + 4 * y : F) ≠ 0 := by
      intro hz
      have hp : (4 * y^3 - 8 * y^2 + 4 * y) * (y^3 + 2 * y^2 + y) = (2:F)^3 := by
        linear_combination (4 * y^2 - 8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (-8 * y^3 + 8 * y - 8 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^3 + 8 * y - 8) * (-y^3 + y + 1) = (2:F)^3 := by
        linear_combination (8 * y^2 - 16) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · have hn : (-8 * y^3 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^3) * (y) = (2:F)^3 := by
        linear_combination (-8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (-8 * y^3 + 8 * y^2 : F) ≠ 0 := by
      intro hz
      have hp : (-8 * y^3 + 8 * y^2) * (-y^3 - y^2 + y + 1) = (2:F)^4 := by
        linear_combination (8 * y^2 - 16) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · have hn : (8 * y : F) ≠ 0 := by
      intro hz
      have hp : (8 * y) * (-y^3) = (2:F)^3 := by
        linear_combination (-8) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (8 * y^3 + 8 * y^2 : F) ≠ 0 := by
      intro hz
      have hp : (8 * y^3 + 8 * y^2) * (y^3 - y^2 - y + 1) = (2:F)^4 := by
        linear_combination (8 * y^2 - 16) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 4 hodd) hp.symm
    simpa [residual, supports] using hn
  · have hn : (-8 : F) ≠ 0 := by
      intro hz
      have hp : (-8) * (-1) = (2:F)^3 := by
        linear_combination (0) * hy
      rw [hz, zero_mul] at hp
      exact (pow_ne_zero 3 hodd) hp.symm
    simpa [residual, supports] using hn
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]
  · norm_num [residual, supports]

/-- Exact full agreement sets, not just five prescribed hits. -/
theorem full_support (y : F) (hy : y^4+1 = 0) (hodd : (2:F) ≠ 0)
    (h : Fin 7) (i : Fin 8) :
    cubic (decoder y h) (y^i.val) = center y i ↔ i ∈ supports h := by
  rw [← sub_eq_zero, residual_identity y hy]
  exact residual_zero_iff y hy hodd h i

theorem five_hits (h : Fin 7) : (supports h).card = 5 := by
  fin_cases h <;> norm_num [supports]

theorem supports_injective : Function.Injective supports := by decide

/-- The seven evaluated cubic words are pairwise distinct over every odd field. -/
theorem seven_distinct (y : F) (hy : y^4+1 = 0) (hodd : (2:F) ≠ 0) :
    Function.Injective (fun h : Fin 7 => fun i : Fin 8 =>
      cubic (decoder y h) (y^i.val)) := by
  intro a b hab
  apply supports_injective
  ext i
  rw [← full_support y hy hodd a i, ← full_support y hy hodd b i]
  have he := congrFun hab i
  change cubic (decoder y a) (y^i.val) = cubic (decoder y b) (y^i.val) at he
  rw [he]

#print axioms residual_identity
#print axioms residual_zero_iff
#print axioms full_support
#print axioms five_hits
#print axioms supports_injective
#print axioms seven_distinct
end ProximityGap.SixteenCubicSevenRigidity
