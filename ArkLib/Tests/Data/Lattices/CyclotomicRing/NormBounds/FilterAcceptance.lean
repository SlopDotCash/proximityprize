/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (7e83bf8da0bafca1c870d11c4a80c3d463337ddb).
-/
import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.FilterAcceptance
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Acceptance counts from two moments

The squared magnitudes are zero and four. The polynomial $x(5-x)/4$ majorizes
the tail starting at one and gives the exact number of accepted challenges.
Two quadratic Bernstein expansions certify the bounds on $[0,4]$ and $[1,4]$.

Splitting $[-1,1]$ at zero gives nonnegative Bernstein expansions for $x^2$ on
both halves, even though the middle weight is negative on the full interval.

The Table 12 estimates use conservative upper bounds for the marginal tails in
[DBKVBGLZT26, Appendix H.3]. The bounds are 0.02391 at degree 64 and 0.008121 at degree 128.

## References

* [Dao, Q. et al., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

namespace ArkLibTest.FilterAcceptance

open ArkLib.Lattices.CyclotomicModulus OperatorFilter

private def table : Table 2 where
  scale := 2
  scale_pos := by decide
  error := 0
  cosine := ![2, 0, -2, 0]
  sine := ![0, 2, 0, -2]

private theorem accurate : table.Accurate Complex.I := by
  intro t
  fin_cases t <;> norm_num [table, pow_succ, Complex.I_mul_I]

private theorem period : Complex.I ^ (2 * 2) = 1 := by
  norm_num [pow_succ, Complex.I_mul_I]

private def family : Finset (Fin 2 → ℤ) := {![0, 0], ![0, 2]}

private theorem distinct : (![0, 0] : Fin 2 → ℤ) ≠ ![0, 2] := by decide

example : accepts table ![0, 0] 3 2 = true := by decide
example : accepts table ![0, 2] 3 2 = false := by decide

example : (1 : ℝ) ≤ (family.filter fun c ↦ accepts table c 3 2).card := by
  have floor := card_accepts_ge_of_moments (C := family) (p := 3) (q := 2) (s := 1)
    (τ := 1) (B := 4) (I := {1, 2}) (coeff := fun i ↦ if i = 1 then 5 / 4 else -1 / 4)
    (M := fun i ↦ 4 ^ i / 2) accurate period (by decide)
    (by simp [radius, table]) (by norm_num [table]) (by norm_num)
    (by
      intro k _ c hc
      simp only [family, Finset.mem_insert, Finset.mem_singleton] at hc
      refine (norm_spectrum_sq_le_sum_abs_sq Complex.norm_I c k).trans ?_
      rcases hc with rfl | rfl <;> norm_num [Fin.sum_univ_two])
    (by
      intro k _ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;>
        norm_num [family, distinct, NegacyclicSpectrum.spectrum, Fin.sum_univ_two,
          norm_mul, norm_pow])
    (by
      apply le_sum_of_bernstein 2 (fun i ↦ if i = 0 then 0 else if i = 1 then 5 / 16 else 1 / 16)
      · intro i _
        split_ifs <;> norm_num
      · apply Polynomial.funext
        intro x
        norm_num [Polynomial.eval_finsetSum, Finset.sum_range_succ]
        ring)
    (by
      apply le_sum_of_bernstein 2 (fun i ↦ if i = 1 then 1 / 4 else 0)
      · intro i _
        split_ifs <;> norm_num
      · apply Polynomial.funext
        intro x
        norm_num [Polynomial.eval_finsetSum, Finset.sum_range_succ]
        ring)
  have size : family.card = 2 := by decide
  norm_num [size] at floor
  exact_mod_cast Finset.card_pos.mpr floor

example : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ ∑ i ∈ ({2} : Finset ℕ), (1 : ℝ) * x ^ i := by
  rw [← Set.Icc_union_Icc_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num) zero_le_one,
    Set.forall_mem_union]
  constructor
  · apply le_sum_of_bernstein 2 (fun i ↦ if i = 0 then 1 else 0)
    · intro i _
      split_ifs <;> norm_num
    · apply Polynomial.funext
      intro x
      norm_num [Polynomial.eval_finsetSum, Finset.sum_range_succ]
  · apply le_sum_of_bernstein 2 (fun i ↦ if i = 2 then 1 else 0)
    · intro i _
      split_ifs <;> norm_num
    · apply Polynomial.funext
      intro x
      norm_num [Polynomial.eval_finsetSum, Finset.sum_range_succ]

end ArkLibTest.FilterAcceptance

namespace ArkLibTest.TableTwelve

open ArkLib.Lattices.CyclotomicModulus.OperatorFilter
open ArkLib.Lattices.CyclotomicModulus.NegacyclicSpectrum

private theorem margin_of_radius_le {d : ℕ} {a : Table d} {c : Fin d → ℤ} {r s : ℤ}
    (hr : radius a c ≤ r) (hs : 8 * r ^ 2 < s ^ 2) : 8 * radius a c ^ 2 < s ^ 2 := by
  have hpos : 0 ≤ radius a c := by unfold radius; positivity
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hr 2) (by decide)) hs

/-- The degree-64 marginal tail bound guarantees at least $2^{128}$ accepted challenges. -/
theorem card64 (a : Table 64) (ζ : ℂ) (C : Finset (Fin 64 → ℤ))
    (ha : a.Accurate ζ) (hζ : ζ ^ (2 * 64) = 1) (hscale : a.scale = 2 ^ 48)
    (hr : ∀ c ∈ C, radius a c ≤ 212)
    (hsize : C.card = Nat.choose 64 42 * Nat.choose 42 11 * 2 ^ 42)
    (htail : ∀ k ∈ Finset.range 32,
      ((C.filter fun c ↦ (18 - 600 / (2 : ℝ) ^ 48) ^ 2 ≤ ‖spectrum ζ c k‖ ^ 2).card : ℝ) ≤
        C.card * (2391 / 100000)) :
    2 ^ 128 ≤ (C.filter fun c ↦ accepts a c 18 1).card := by
  have hc : C.card = 1512629743948280609404551579217617223680 := by
    rw [hsize, Nat.choose_eq_factorial_div_factorial (by decide),
      Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have h := card_accepts_ge_of_tail (C := C) (p := 18) (q := 1) (s := 600)
    (τ := 18 - 600 / (2 : ℝ) ^ 48) (bound := 2391 / 100000) ha hζ (by decide)
    (fun c h ↦ margin_of_radius_le (hr c h) (by norm_num))
    (by rw [hscale]; norm_num) (by norm_num) htail
  rw [hc] at h
  have hfloor : (2 : ℝ) ^ 128 ≤ ((C.filter fun c ↦ accepts a c 18 1).card : ℝ) :=
    le_trans (by norm_num) h
  exact_mod_cast hfloor

/-- The degree-128 marginal tail bound guarantees at least $2^{128}$ accepted challenges. -/
theorem card128 (a : Table 128) (ζ : ℂ) (C : Finset (Fin 128 → ℤ))
    (ha : a.Accurate ζ) (hζ : ζ ^ (2 * 128) = 1) (hscale : a.scale = 2 ^ 48)
    (hr : ∀ c ∈ C, radius a c ≤ 124)
    (hsize : C.card = Nat.choose 128 31 * Nat.choose 31 0 * 2 ^ 31)
    (htail : ∀ k ∈ Finset.range 64,
      ((C.filter fun c ↦ (13 - 351 / (2 : ℝ) ^ 48) ^ 2 ≤ ‖spectrum ζ c k‖ ^ 2).card : ℝ) ≤
        C.card * (8121 / 1000000)) :
    2 ^ 128 ≤ (C.filter fun c ↦ accepts a c 13 1).card := by
  have hc : C.card = 1046949673839956231392050469602223718400 := by
    rw [hsize, Nat.choose_eq_factorial_div_factorial (by decide),
      Nat.choose_eq_factorial_div_factorial (by decide)]
    decide +kernel
  have h := card_accepts_ge_of_tail (C := C) (p := 13) (q := 1) (s := 351)
    (τ := 13 - 351 / (2 : ℝ) ^ 48) (bound := 8121 / 1000000) ha hζ (by decide)
    (fun c h ↦ margin_of_radius_le (hr c h) (by norm_num))
    (by rw [hscale]; norm_num) (by norm_num) htail
  rw [hc] at h
  have hfloor : (2 : ℝ) ^ 128 ≤ ((C.filter fun c ↦ accepts a c 13 1).card : ℝ) :=
    le_trans (by norm_num) h
  exact_mod_cast hfloor

end ArkLibTest.TableTwelve
