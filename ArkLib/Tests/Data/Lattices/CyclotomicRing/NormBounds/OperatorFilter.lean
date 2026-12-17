/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/
import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.OperatorFilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Acceptance tests for the odd-root filter

Two fourth-root tables exercise the boundary and the margin. A rounded eighth-root
table distinguishes the two checked frequencies for the polynomial $1-X$.

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.OperatorFilter

open ArkLib.Lattices.CyclotomicModulus OperatorFilter

private def exactTable : Table 2 where
  scale := 1
  scale_pos := by decide
  error := 0
  cosine := ![1, 0, -1, 0]
  sine := ![0, 1, 0, -1]

private theorem accurate : exactTable.Accurate Complex.I := by
  intro t
  fin_cases t <;> norm_num [exactTable, pow_succ, Complex.I_mul_I]

private theorem period : Complex.I ^ (2 * 2) = 1 := by
  norm_num [pow_succ, Complex.I_mul_I]

example : accepts exactTable ![0, -1] 1 1 = true := by decide

example : ‖NegacyclicSpectrum.spectrum Complex.I ![0, -1] 1‖ ≤ (1 : ℝ) / 1 :=
  norm_spectrum_le_of_accepts (p := 1) (q := 1) accurate period (by decide) 1 (by decide)

private def inexactTable : Table 2 where
  scale := 16
  scale_pos := by decide
  error := 1
  cosine := ![16, 1, -16, -1]
  sine := ![0, 15, 0, -15]

private theorem inexactAccurate : inexactTable.Accurate Complex.I := by
  intro t
  fin_cases t <;> norm_num [inexactTable, pow_succ, Complex.I_mul_I]

example : accepts inexactTable ![0, -1] 1 1 = false := by decide

example : accepts inexactTable ![0, -1] 5 4 = true := by
  apply accepts_of_norm_spectrum_lt inexactAccurate period (by decide) (s := 3) (by decide)
  intro k _
  norm_num [inexactTable, NegacyclicSpectrum.spectrum, Fin.sum_univ_two, norm_pow]

example : accepts (Table.rounded 2 Complex.I 16 (by decide)) ![0, -1] 5 4 = true := by
  apply accepts_of_norm_spectrum_lt (Table.accurate_rounded _ _ _ _) period (by decide) (s := 3)
  · norm_num [radius, Table.rounded, Fin.sum_univ_two]
  intro k _
  norm_num [Table.rounded, NegacyclicSpectrum.spectrum, Fin.sum_univ_two, norm_pow]

example : ({ inexactTable with error := 2 } : Table 2).Accurate Complex.I := by
  apply Table.accurate_of_sub_rounded_le _ _ (δ := 1) (by decide)
  intro t
  fin_cases t <;> norm_num [inexactTable, Table.rounded, pow_succ, Complex.I_mul_I,
    round_eq_iff, Set.mem_Ico]

private def roundedTable : Table 4 where
  scale := 16
  scale_pos := by decide
  error := 1
  cosine := ![16, 11, 0, -11, -16, -11, 0, 11]
  sine := ![0, 11, 16, 11, 0, -11, -16, -11]

example : radius roundedTable ![0, -2, 1, -1] = 4 := by
  rw [radius_eq_of_counts (u := 2) (v := 1) _ _ (by decide) (by decide) (by decide)]
  decide

private def check (p q : ℕ) := accepts roundedTable ![1, -1, 0, 0] p q

example : upperSq roundedTable ![1, -1, 0, 0] 0 = 218 := by decide
example : upperSq roundedTable ![1, -1, 0, 0] 1 = 1010 := by decide
example : check 2 1 = true := by decide
example : check 3 2 = false := by decide
example : check 1 0 = false := by decide

/-- info: [true, false, false] -/
#guard_msgs in
#eval [check 2 1, check 3 2, check 1 0]

example :
    ∑ j : Fin 2, ((![2, -1] j : ℤ) : ℝ) ^ 2 ≤
      ((1 : ℝ) / 1) ^ 2 * ∑ j : Fin 2, ((![1, 2] j : ℤ) : ℝ) ^ 2 := by
  refine sum_sq_le_of_accepts (d := 2) (c := ![0, -1]) (p := 1) (q := 1)
    (by decide) Complex.isPrimitiveRoot_I accurate (by decide) ?_
  refine ⟨-2, ?_⟩
  norm_num [NegacyclicSpectrum.reprPoly, Fin.sum_univ_two]
  ring

end ArkLibTest.OperatorFilter
