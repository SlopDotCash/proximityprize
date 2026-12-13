/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetInitial
import ArkLib.Research.ProximityGap.Frontier.LocatorJetHermite
import ArkLib.Research.ProximityGap.Frontier.LocatorJetRank
import Mathlib.Tactic.FieldSimp

/-! # Differentiating truncated exponential relations

The exponential is a polynomial representative of a jet. Differentiation
may lose an initial coefficient per derivative, accounted for by multiplying
the row of order i by X^i. The frequency parameter a is reciprocal.
-/
set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetExponential
open Finset Polynomial Matrix LocatorJetBlocks LocatorJetInitial LocatorJetHermite

variable {K : Type*} [Field K] {d : ℕ}

/-- Truncated exponential of bX through degree J. -/
def expJet (J : ℕ) (b : K) : K[X] :=
  ∑ t ∈ range (J+1), monomial t (b^t / (t.factorial : K))

theorem exp_coeff (J : ℕ) (b : K) {n : ℕ} (hn : n ≤ J) :
    (expJet J b).coeff n = b^n / (n.factorial : K) := by
  unfold expJet
  rw [finsetSum_coeff, sum_eq_single_of_mem n (mem_range.mpr (by omega))]
  · simp
  · intro j _ he
    simp [coeff_monomial, he]

theorem exp_constant (J : ℕ) (b : K) : (expJet J b).coeff 0 = 1 := by
  rw [exp_coeff J b (Nat.zero_le J)]
  simp

/-- Differentiating a jet costs at most the order of the derivative. -/
theorem order_derivative (J k : ℕ) (f : K[X]) (h : X ^ J ∣ f) :
    X ^ J ∣ X ^ k * derivative^[k] f := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [scaled_derivative, X_pow_dvd_iff.mp h n hn, mul_zero]

theorem exp_derivative [CharZero K] (J k : ℕ) (b : K) :
    X ^ J ∣ X ^ k * (derivative^[k] (expJet J b) - C (b^k) * expJet J b) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_X_pow_mul']
  split_ifs with hk
  · rw [coeff_sub, coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul,
      coeff_C_mul, exp_coeff J b hn.le, exp_coeff J b (by omega), sub_eq_zero]
    have he : ((n-k).factorial : K) * (n.descFactorial k : K) = (n.factorial : K) := by
      exact_mod_cast Nat.factorial_mul_descFactorial hk
    have hn1 : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hk1 : ((n-k).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-k)
    rw [← mul_div_assoc, ← mul_div_assoc, ← pow_add, Nat.add_sub_of_le hk,
      div_eq_div_iff hn1 hk1, ← he]
    ring
  · rfl

/-- The polynomial matrix before substituting the inverse frequency. -/
def table (block : Fin d → K) (p : Fin d → K[X]) :
    Matrix (Fin d) (Fin d) K[X][X] :=
  jets block (fun i b s => C (jet i b s)) (fun j s => derivative^[s] (p j)) d

def entry (a b : K) (f : K[X]) (i : ℕ) : K[X] :=
  ∑ s ∈ range (i+1), C ((i.choose s : K) * b^(i-s) * a^s) * derivative^[s] f

theorem table_eval (block : Fin d → K) (p : Fin d → K[X])
    (i j : Fin d) (a : K) :
    (table block p i j).eval (C a) = entry a (block j) (p j) i.val := by
  simp only [table, jets, Matrix.of_apply, eval_finsetSum, eval_mul,
    eval_pow, eval_X, eval_C, jet_formula]
  rw [Fin.sum_univ_eq_sum_range (fun s => (C a)^s *
    (derivative^[s] (p j) * C ((i.val.choose s : K) * block j^(i.val-s))))]
  unfold entry
  rw [← sum_subset (range_mono i.isLt)
    (f := fun s => (C a)^s *
      (derivative^[s] (p j) * C ((i.val.choose s : K) * block j^(i.val-s))))
    (by
      intro s _ hn
      have hi : i.val < s := by simp at hn; omega
      simp [Nat.choose_eq_zero_of_lt hi])]
  apply sum_congr rfl
  intro s _
  simp only [map_mul, map_pow]
  ring

theorem entry_order (a b : K) (f : K[X]) (i h : ℕ) (hv : X ^ h ∣ f) :
    X ^ h ∣ X ^ i * entry a b f i := by
  unfold entry
  rw [Finset.mul_sum]
  apply dvd_sum
  intro s hs
  have le : s ≤ i := Nat.le_of_lt_succ (mem_range.mp hs)
  have ht := dvd_mul_of_dvd_right (order_derivative h s f hv)
    (C ((i.choose s : K) * b^(i-s) * a^s) * X^(i-s))
  rw [← Nat.sub_add_cancel le, pow_add]
  simp only [Nat.sub_add_cancel le]
  convert ht using 1
  ring

theorem entry_difference [CharZero K] (a b : K) (ha : a ≠ 0) (f : K[X]) (i J : ℕ) :
    X ^ J ∣ X ^ i * (C (a^i) * derivative^[i] (expJet J (b/a) * f)
      - expJet J (b/a) * entry a b f i) := by
  rw [iterate_derivative_mul, entry, Finset.mul_sum, Finset.mul_sum, ← sum_sub_distrib,
    Finset.mul_sum]
  apply dvd_sum
  intro s hs
  have le : s ≤ i := Nat.le_of_lt_succ (mem_range.mp hs)
  have eq : C ((i.choose s : K) * b^(i-s) * a^s) =
      (i.choose s : K[X]) * C (a^i) * C ((b/a)^(i-s)) := by
    rw [← map_natCast (C : K →+* K[X]), ← map_mul, ← map_mul]
    congr 1
    rw [div_pow, ← Nat.sub_add_cancel le, pow_add]
    simp only [Nat.sub_add_cancel le]
    field_simp
  rw [nsmul_eq_mul, eq]
  have hd := dvd_mul_of_dvd_left (exp_derivative J (i-s) (b/a))
    ((i.choose s : K[X]) * C (a^i) * X^s * derivative^[s] f)
  have poweq : (X : K[X])^i = X^(i-s)*X^s := by rw [← pow_add, Nat.sub_add_cancel le]
  rw [poweq]
  convert hd using 1
  ring

/-- Vanishing of the initial jet is enough. The differentiated relations
use the same polynomial column multipliers at every order. -/
theorem differentiated_relation [CharZero K] (block : Fin d → K)
    (p : Fin d → K[X]) (c : Fin d → K) (J : ℕ) (a : K) (ha : a ≠ 0)
    (hz : X ^ J ∣ ∑ j, C (c j) * (expJet J (block j / a) * p j)) (i : Fin d) :
    X ^ J ∣ X ^ i.val * ∑ j, (C (c j) * expJet J (block j / a)) *
      (table block p i j).eval (C a) := by
  have hb := dvd_mul_of_dvd_right (order_derivative J i.val _ hz) (C (a^i.val))
  simp only [iterate_derivative_sum, iterate_derivative_C_mul] at hb
  refine (dvd_sub_right hb).mp ?_
  rw [mul_left_comm, ← mul_sub, Finset.mul_sum, ← sum_sub_distrib, Finset.mul_sum]
  apply dvd_sum
  intro j _
  rw [table_eval]
  have hd := dvd_mul_of_dvd_right (entry_difference a (block j) ha (p j) i.val J) (C (c j))
  convert hd using 1
  ring

/-- The Wronskian estimate for echelon bases of truncated polynomials.
The nodes are the modulation blocks, h the orders of their basis elements
and o their consecutive within-block numbers. The test at an inverse
frequency a is a single vanishing jet, before differentiation. -/
theorem frequency_bound [CharZero K] [DecidableEq K] {block : Fin d → K}
    {o h : Fin d → ℕ} (ho : Enumeration block o) (hh : Separated block h)
    (p : Fin d → K[X]) (van : ∀ j, X ^ h j ∣ p j)
    (start : ∀ j, (p j).coeff (h j) ≠ 0)
    (J D : ℕ) (hJ : D + (∑ i : Fin d, i.val) ≤ J)
    (S : Finset K) (nonzero : ∀ a ∈ S, a ≠ 0)
    (rel : ∀ a ∈ S, ∃ c : Fin d → K, ∃ k : Fin d, c k ≠ 0 ∧ h k < D ∧
      X ^ J ∣ ∑ j, C (c j) * (expJet J (block j / a) * p j)) :
    S.card + (∑ i, o i) ≤ ∑ i : Fin d, i.val := by
  obtain ⟨v,hv,hn⟩ := initial_det ho hh p van start
  let u := fun (i : Fin d) (b : K) s => C (jet i b s)
  let f := fun j s => derivative^[s] (p j)
  have hlead : ((interpolation block o u).det * (derivatives block o f).det).coeff v ≠ 0 := by
    change ((C.mapMatrix (interpolation block o jet)).det *
      (derivatives block o f).det).coeff v ≠ 0
    rw [← RingHom.map_det, coeff_C_mul]
    exact mul_ne_zero (interpolation_det ho) hn
  refine LocatorJetRank.block_budget ho u f h Fin.val J D v hv hJ ?_ hlead S nonzero ?_ ?_
  · intro i b s hs
    simp only [u, jet_zero i b s hs, map_zero]
  · intro a _ i j
    rw [Fintype.card_fin]
    change X ^ h j ∣ X ^ i.val * (table block p i j).eval (C a)
    rw [table_eval]
    exact entry_order a (block j) (p j) i.val (h j) (van j)
  · intro a ha
    obtain ⟨c,k,hck,hkD,hz⟩ := rel a ha
    refine ⟨fun j => C (c j) * expJet J (block j / a), k, ?_, hkD, ?_⟩
    · rw [coeff_C_mul, exp_constant, mul_one]
      exact hck
    · rw [Fintype.card_fin]
      exact differentiated_relation block p c J a (nonzero a ha) hz

#print axioms frequency_bound
#print axioms differentiated_relation
#print axioms exp_derivative
#print axioms entry_order
#print axioms entry_difference
end ProximityGap.LocatorJetExponential
