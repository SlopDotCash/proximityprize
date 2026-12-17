/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Generalizes the jet cap and padded products in patternrecognition9-del's
ProximityPrize/SubmissionBinaryLower/ExteriorBreaker6419.lean,
proximity-prize/proximity-prize@6ae079efd5208d13b46cdaf9ed412c3a15c3c647.
The weighted determinant bound applies in every characteristic.
-/

import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Weighted supports of resultants

If the coefficient of X^k in F has support below j = A - w*k + l*i,
and similarly G with intercept B, the Sylvester determinant of declared
degrees m and n has intercept n*A + m*B - w*m*n. Each row occurs exactly
once in every determinant term, so all terms have the same bound.

For a linear F this also handles a product with a power of another linear
polynomial. A cancellation in the resultant of the two linear factors
saves one unit of intercept per power. The final corollary gives the
slope-one exterior bound J + 3*s + i without a characteristic assumption.
-/

namespace ArkLib.ProximityGap.Frontier.JetResultant

open Polynomial Finset
open scoped Polynomial BigOperators

variable {R : Type*} [CommRing R]

/-- Every exponent pair (i,j) in the support of p satisfies j ≤ b + l*i. -/
def JetCap (p : R[X][X]) (l b : ℤ) : Prop :=
  ∀ i j : ℕ, (p.coeff j).coeff i ≠ 0 → (j : ℤ) ≤ b + l * i

namespace JetCap

variable {p q : R[X][X]} {l b c : ℤ}

theorem zero : JetCap (0 : R[X][X]) l b := by
  intro i j h
  simp at h

theorem constant (x : R[X]) (hl : 0 ≤ l) : JetCap (C x) l 0 := by
  intro i j h
  by_cases hj : j = 0
  · subst j
    simp only [Nat.cast_zero, zero_add]
    exact mul_nonneg hl (Nat.cast_nonneg i)
  · simp [coeff_C, hj] at h

theorem mono (hp : JetCap p l b) (h : b ≤ c) : JetCap p l c :=
  fun i j hij => (hp i j hij).trans (add_le_add_left h _)

theorem mul (hp : JetCap p l b) (hq : JetCap q l c) : JetCap (p * q) l (b + c) := by
  intro i j h
  rw [coeff_mul, finsetSum_coeff] at h
  obtain ⟨ab,hab,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h
  obtain ⟨xy,hxy,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h₁ := left_ne_zero_of_mul h
  have h₂ := right_ne_zero_of_mul h
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hab,
    ← Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, Nat.cast_add, Nat.cast_add, mul_add]
  linarith only [hp _ _ h₁, hq _ _ h₂]

theorem pow (hp : JetCap p l b) (hl : 0 ≤ l) (n : ℕ) : JetCap (p ^ n) l (n * b) := by
  induction n with
  | zero => simpa using (constant (R := R) 1 hl)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hp

theorem sum {ι : Type*} (s : Finset ι) (f : ι → R[X][X])
    (h : ∀ x ∈ s, JetCap (f x) l b) : JetCap (∑ x ∈ s, f x) l b := by
  intro i j he
  rw [finsetSum_coeff, finsetSum_coeff] at he
  obtain ⟨x,hx,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  exact h x hx i j hne

theorem prod {ι : Type*} (s : Finset ι) (f : ι → R[X][X]) (a : ι → ℤ)
    (hl : 0 ≤ l) (h : ∀ x ∈ s, JetCap (f x) l (a x)) :
    JetCap (∏ x ∈ s, f x) l (∑ x ∈ s, a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (R := R) 1 hl)
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact (h x (mem_insert_self _ _)).mul (ih fun y hy => h y (mem_insert_of_mem hy))

/-- A row weight and a column weight contribute their sums to a determinant. -/
theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R[X][X])
    (row col : ι → ℤ) (hl : 0 ≤ l)
    (h : ∀ i j, JetCap (M i j) l (row i + col j)) :
    JetCap M.det l ((∑ i, row i) + ∑ j, col j) := by
  classical
  rw [Matrix.det_apply]
  apply sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : JetCap (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R[X][X]) l 0 := by
    simpa using constant (R := R) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : R[X]) hl
  have hprod := prod univ (fun j => M (σ j) j) (fun j => row (σ j) + col j) hl
    (fun j _ => h (σ j) j)
  rw [Finset.sum_add_distrib, Equiv.sum_comp σ] at hprod
  simpa only [zero_add] using hsign.mul hprod

end JetCap

/-- The support bound works with declared degrees, including padding by zero. -/
theorem jetCap_resultant (F G : R[X][X][X]) (m n : ℕ) (A B w l : ℤ)
    (hl : 0 ≤ l)
    (hf : ∀ k ≤ m, JetCap (F.coeff k) l (A - w*k))
    (hg : ∀ k ≤ n, JetCap (G.coeff k) l (B - w*k)) :
    JetCap (resultant F G m n) l (n*A + m*B - w*m*n) := by
  let row := fun i : Fin (m+n) => -(w * i.val)
  let col := fun j : Fin (m+n) => w * j.val + if j.val < m then B else A - w*m
  have hsum : (∑ i, row i) + ∑ j, col j = n*A + m*B - w*m*n := by
    dsimp [row, col]
    rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, neg_add_cancel_left,
      Fin.sum_univ_add]
    simp
    ring
  rw [← hsum, resultant]
  apply JetCap.det _ row col hl
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    split_ifs with h
    · convert hg (i.val-k.val) (by omega) using 1
      simp only [row, col, Fin.val_castAdd, ite_eq_left k.isLt, Nat.cast_sub h.1]
      ring
    · exact JetCap.zero
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    split_ifs with h
    · convert hf (i.val-k.val) (by omega) using 1
      simp only [row, col, Fin.val_natAdd, ite_eq_right (by omega : ¬ m+k.val < m),
        Nat.cast_add, Nat.cast_sub h.1]
      ring
    · exact JetCap.zero

private theorem padded_mul1 {R : Type*} [CommRing R] (F G H : R[X]) (n m : ℕ)
    (hn : G.natDegree ≤ n) (hm : H.natDegree ≤ m) (hf : F.natDegree ≤ 1) :
    resultant F (G * H) 1 (n + m) = resultant F G 1 n * resultant F H 1 m := by
  let g := G.natDegree
  let h := H.natDegree
  have nr : n = g + (n - g) := by dsimp only [g]; omega
  have mr : m = h + (m - h) := by dsimp only [h]; omega
  have lhs : n + m = (g + h) + ((n - g) + (m - h)) := by dsimp only [g, h]; omega
  have mul := resultant_mul_right F G H 1 hf
  rw [lhs, resultant_add_right_deg _ _ _ _ _ natDegree_mul_le, mul]
  rw [nr, resultant_add_right_deg _ _ _ _ _ (by rfl : G.natDegree ≤ g)]
  rw [mr, resultant_add_right_deg _ _ _ _ _ (by rfl : H.natDegree ≤ h)]
  simp only [← nr, ← mr, pow_add]
  ring

private theorem padded_pow1 {R : Type*} [CommRing R] (F H : R[X]) (n : ℕ)
    (hH : H.natDegree ≤ 1) (hf : F.natDegree ≤ 1) :
    resultant F (H ^ n) 1 n = (resultant F H 1 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padded_mul1 F (H ^ n) H n 1 ((natDegree_pow_le_of_le n hH).trans (by simp)) hH hf,
      ih, pow_succ]

/-- A shear factor pays the smaller intercept A-1 when its linear resultant does.
The other factor only needs total degree at most J in its two outer variables. -/
theorem jetCap_sheared (F L G : R[X][X][X]) (J s e : ℕ) (A w l : ℤ)
    (he : e ≤ s) (hl : 0 ≤ l) (hw : 1 ≤ w)
    (hF : F.natDegree ≤ 1) (hL : L.natDegree ≤ 1) (hG : G.natDegree ≤ s-e)
    (hdeg : ∀ k ≤ s-e, ∀ j, (G.coeff k).coeff j ≠ 0 → k+j ≤ J)
    (hf : ∀ k ≤ 1, JetCap (F.coeff k) l (A - w*k))
    (hshear : JetCap (resultant F L 1 1) l (A-1)) :
    JetCap (resultant F (L ^ e * G) 1 s) l (J + (A-1)*s) := by
  have hg : ∀ k ≤ s-e, JetCap (G.coeff k) l ((J + (w-1)*↑(s-e)) - w*k) := by
    intro k hk i j hij
    have hnj : (G.coeff k).coeff j ≠ 0 := fun h => hij (by simp [h])
    have hj : (k : ℤ) + j ≤ J := by exact_mod_cast hdeg k hk j hnj
    have hc : (k : ℤ) ≤ ↑(s-e) := by exact_mod_cast hk
    linarith only [hj, mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hw),
      mul_nonneg hl (Nat.cast_nonneg (α := ℤ) i)]
  have hres := jetCap_resultant F G 1 (s-e) A _ w l hl hf hg
  have hp := padded_mul1 F (L ^ e) G e (s-e)
    ((natDegree_pow_le_of_le e hL).trans (by simp)) hG hF
  rw [Nat.add_sub_of_le he] at hp
  rw [hp, padded_pow1 F L e hL hF]
  apply ((hshear.pow hl e).mul hres).mono
  rw [Nat.cast_sub he]
  exact le_of_eq (by push_cast; ring)

/-- The shear test only uses the four coefficients of the linear factors.
In characteristic two this is the sum of the cross products. -/
theorem resultant_linear (F L : R[X]) :
    resultant F L 1 1 = L.coeff 0 * F.coeff 1 - F.coeff 0 * L.coeff 1 := by
  rw [resultant, Matrix.det_fin_two]
  rfl

/-- With intercepts four, two and three, a graded shear has slope one. -/
theorem jetCap_exterior (F L G : R[X][X][X]) (J s e : ℕ)
    (he : e ≤ s) (hF : F.natDegree ≤ 1) (hL : L.natDegree ≤ 1)
    (hG : G.natDegree ≤ s-e)
    (hdeg : ∀ k ≤ s-e, ∀ j, (G.coeff k).coeff j ≠ 0 → k+j ≤ J)
    (hc : JetCap (F.coeff 0) 1 4) (hx : JetCap (F.coeff 1) 1 2)
    (hshear : JetCap (L.coeff 0 * F.coeff 1 - F.coeff 0 * L.coeff 1) 1 3)
    (i j : ℕ) (h : J + 3*s + i < j) :
    ((resultant F (L ^ e * G) 1 s).coeff j).coeff i = 0 := by
  by_contra hne
  have hf : ∀ k ≤ 1, JetCap (F.coeff k) 1 (4 - 2*k) := by
    intro k hk
    interval_cases k
    · simpa using hc
    · simpa using hx
  rw [← resultant_linear] at hshear
  have hcap := jetCap_sheared F L G J s e 4 2 1 he (by decide) (by decide)
    hF hL hG hdeg hf hshear i j hne
  omega

end ArkLib.ProximityGap.Frontier.JetResultant
