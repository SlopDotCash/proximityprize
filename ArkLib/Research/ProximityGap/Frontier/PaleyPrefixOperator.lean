/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleySignedSquareRoot
import Mathlib.Algebra.BigOperators.Module

/-!
# From signed Paley prefix estimates to an operator bound

The input is a real vector on arbitrary target sites. Order the source sites by decreasing
absolute response. A separate determinant width is available for every prefix. The sum of
squares of the successive increments of a majorant bounds the squared operator norm.
-/

namespace ProximityGap.PaleyPrefixOperator

open Finset PaleySignedHankelDegree PaleySignedSquareRoot

/-- Abel summation needs monotonicity only on the vector being bounded. -/
theorem sum_sq_le_of_prefix (n : ℕ) (z d : ℕ → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hmono : ∀ i, i + 1 < n → z (i + 1) ≤ z i)
    (hprefix : ∀ j ≤ n, ∑ i ∈ range j, z i ≤ ∑ i ∈ range j, d i) :
    ∑ i ∈ range n, z i ^ 2 ≤ ∑ i ∈ range n, d i ^ 2 := by
  have hpair : ∑ i ∈ range n, z i * z i ≤ ∑ i ∈ range n, z i * d i := by
    have hleft := sum_range_by_parts z z n
    have hright := sum_range_by_parts z d n
    simp only [smul_eq_mul] at hleft hright
    rw [hleft, hright]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (hprefix n le_rfl) (hz _)) ?_
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    exact mul_le_mul_of_nonpos_left (hprefix (i + 1) (by omega))
      (sub_nonpos.mpr (hmono i (by omega)))
  have hdiff : 0 ≤ ∑ i ∈ range n, (z i - d i) ^ 2 :=
    sum_nonneg fun i _ => sq_nonneg _
  simp only [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum] at hdiff
  simp only [← sq] at hpair
  linarith

variable {p : ℕ} [Fact p.Prime]

/-- A common ceiling for the zero-width counting bound and positive determinant widths. -/
def budget (p b j x : ℕ) : ℕ :=
  b * (j - 2 * x)^2 + 4 * x * (p / 2 + j - 2 * x)

private theorem width_bound (hp : p ≠ 2) (A B : Finset (ZMod p)) (w : ZMod p → ℤ)
    (hw : ∀ u ∈ A, w u = 1 ∨ w u = -1) (ha : A.card ≤ p / 2 + 1)
    (x : ℕ) (hx : x = 0 ∨ 2 * x < A.card) :
    ∑ b ∈ B, signedShiftSum A w b ^ 2 ≤ (budget p B.card A.card x : ℤ) := by
  by_cases hx0 : x = 0
  · subst x
    have hval (b : ZMod p) : |signedShiftSum A w b| ≤ (A.card : ℤ) := by
      unfold signedShiftSum
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _u ∈ A, (1 : ℤ) := by
          refine sum_le_sum fun u hu => ?_
          have hs : |w u| = 1 := by rcases hw u hu with h | h <;> simp [h]
          rw [abs_mul, hs, one_mul]
          by_cases h : b + u = 0
          · simp [h]
          · rcases quadraticChar_dichotomy h with h' | h' <;> simp [h']
        _ = _ := by simp
    calc
      _ ≤ ∑ _b ∈ B, (A.card : ℤ) ^ 2 := by
        exact sum_le_sum fun b _ => sq_le_sq.mpr ((hval b).trans (le_abs_self _))
      _ = _ := by simp [budget]
  have hlt := hx.resolve_left hx0
  have h := signed_row_sum_sq_le hp A B w hw (by omega) ha (x := x) (by omega) hlt.le
  have hbase : (∑ b ∈ B, ((A.card : ℤ) - (if -b ∈ A then (1 : ℤ) else 0) - 2 * x)^2)
      ≤ ∑ _b ∈ B, ((A.card : ℤ) - 2 * x)^2 := by
    refine sum_le_sum fun b _ => ?_
    split_ifs <;> exact pow_le_pow_left₀ (by omega) (by omega) 2
  have hdeg : degreeBudget (p / 2) A.card x (minorityCount A w) ≤
      x * (p / 2 + A.card - 2 * x) := Nat.sub_le _ _
  refine h.trans ((add_le_add hbase
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hdeg) (by decide : (0 : ℤ) ≤ 4))).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  unfold budget
  push_cast [Nat.cast_sub (by omega : 2 * x ≤ A.card),
    Nat.cast_sub (by omega : 2 * x ≤ p / 2 + A.card)]
  exact le_of_eq (by ring)

/-- Response to a real input on the columns, using the sum convention. -/
noncomputable def response (B : Finset (ZMod p)) (v : ZMod p → ℝ) (u : ZMod p) : ℝ :=
  ∑ b ∈ B, v b * (quadraticChar (ZMod p) (b + u) : ℝ)

private theorem abs_response_sum_sq (hp : p ≠ 2) (A B : Finset (ZMod p))
    (v : ZMod p → ℝ) (ha : A.card ≤ p / 2 + 1)
    (x : ℕ) (hx : x = 0 ∨ 2 * x < A.card) :
    (∑ u ∈ A, |response B v u|)^2 ≤
      (∑ b ∈ B, v b ^ 2) * (budget p B.card A.card x : ℝ) := by
  classical
  let w (u : ZMod p) : ℤ := if 0 ≤ response B v u then 1 else -1
  have hw (u : ZMod p) (_ : u ∈ A) : w u = 1 ∨ w u = -1 := by
    unfold w
    split <;> simp
  have hsign (u : ZMod p) : |response B v u| = (w u : ℝ) * response B v u := by
    unfold w
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]
  have hswap : ∑ u ∈ A, |response B v u| =
      ∑ b ∈ B, v b * (signedShiftSum A w b : ℝ) := by
    simp only [hsign]
    simp only [response, signedShiftSum, Int.cast_sum, Int.cast_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun u _ => ?_
    ring
  rw [hswap]
  refine (sum_mul_sq_le_sq_mul_sq B v (fun b => (signedShiftSum A w b : ℝ))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun b _ => sq_nonneg _)
  exact_mod_cast width_bound hp A B w hw ha x hx

/-- An operator bound for every real input, with the output sites enumerated in decreasing
order of absolute response. The profile may use a different width at every prefix. -/
theorem response_energy_le (hp : p ≠ 2) (B : Finset (ZMod p)) (v : ZMod p → ℝ)
    (n : ℕ) (hn : n ≤ p / 2 + 1) (u : ℕ → ZMod p) (hu : Set.InjOn u ↑(range n))
    (hsort : ∀ i, i + 1 < n → |response B v (u (i + 1))| ≤ |response B v (u i)|)
    (x : ℕ → ℕ) (hx : ∀ j ≤ n, x j = 0 ∨ 2 * x j < j) (r : ℕ → ℝ)
    (hr : ∀ j ≤ n, Real.sqrt (budget p B.card j (x j)) ≤ ∑ i ∈ range j, r i) :
    ∑ i ∈ range n, response B v (u i) ^ 2 ≤
      (∑ b ∈ B, v b ^ 2) * ∑ i ∈ range n, r i ^ 2 := by
  let E := ∑ b ∈ B, v b ^ 2
  have hE : 0 ≤ E := sum_nonneg fun b _ => sq_nonneg _
  have hpre (j : ℕ) (hj : j ≤ n) :
      ∑ i ∈ range j, |response B v (u i)| ≤ ∑ i ∈ range j, Real.sqrt E * r i := by
    have hj' : Set.InjOn u ↑(range j) := hu.mono (coe_subset.mpr (range_mono hj))
    have hcard : ((range j).image u).card = j := by
      rw [card_image_of_injOn hj', card_range]
    have h := abs_response_sum_sq hp ((range j).image u) B v
      (by rw [hcard]; omega) (x j) (by rw [hcard]; exact hx j hj)
    rw [hcard, sum_image hj'] at h
    rw [← mul_sum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hr j hj) (Real.sqrt_nonneg E))
    rw [← Real.sqrt_mul hE]
    exact Real.le_sqrt_of_sq_le h
  have h := sum_sq_le_of_prefix n (fun i => |response B v (u i)|)
    (fun i => Real.sqrt E * r i) (fun _ => abs_nonneg _) hsort hpre
  simpa only [sq_abs, mul_pow, Real.sq_sqrt hE, ← mul_sum, E] using h

#print axioms sum_sq_le_of_prefix
#print axioms response_energy_le

end ProximityGap.PaleyPrefixOperator
