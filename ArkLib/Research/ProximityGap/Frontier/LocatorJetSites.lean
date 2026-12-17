/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetExponential
import Mathlib.Data.Nat.Choose.Sum

/-! # A bound on distinct sites in truncated exponential relations

The Wronskian estimate uses reciprocal frequencies. A translation and
a unit in each block cover every original site, including zero. No
determinant hypothesis is required.
-/
set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetSites
open Finset Polynomial LocatorJetBlocks LocatorJetExponential

variable {K : Type*} [Field K] [CharZero K] {d : ℕ}

/-- Exponential addition up to the specified jet order. -/
theorem exp_add (a b : K) (J : ℕ) :
    X^J ∣ expJet J a * expJet J b - expJet J (a+b) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub, sub_eq_zero, coeff_mul, exp_coeff J _ hn.le,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (expJet J a).coeff i * (expJet J b).coeff j), add_pow,
    div_eq_mul_inv, Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [exp_coeff J a (hle.trans hn.le), exp_coeff J b ((Nat.sub_le _ _).trans hn.le)]
  have hn0 : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hj0 : (j.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnj : ((n-j).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  have he : (n.choose j : K) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
  rw [← div_eq_mul_inv, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hj0 hnj) hn0, ← he]
  ring

omit [CharZero K] in
/-- Multiplication by a jet with constant coefficient one preserves
the first nonzero coefficient. -/
theorem preserve_start (a : K) (J h : ℕ) (f : K[X]) (hv : X ^ h ∣ f) :
    (expJet J a * f).coeff h = f.coeff h := by
  obtain ⟨g, rfl⟩ := hv
  rw [mul_left_comm, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [exp_constant]

/-- Count the distinct original sites admitting a dependence to order J
among the exponential shifts of the given block bases. Each dependence
must use some basis element whose starting order is below D. -/
theorem site_bound [DecidableEq K] {block : Fin d → K} {o h : Fin d → ℕ}
    (ho : Enumeration block o) (hh : Separated block h) (p : Fin d → K[X])
    (van : ∀ j, X ^ h j ∣ p j) (start : ∀ j, (p j).coeff (h j) ≠ 0)
    (J D : ℕ) (hJ : D + (∑ i : Fin d, i.val) ≤ J) (S : Finset K)
    (rel : ∀ a ∈ S, ∃ c : Fin d → K, ∃ k : Fin d, c k ≠ 0 ∧ h k < D ∧
      X ^ J ∣ ∑ j, C (c j) * (expJet J (block j * a) * p j)) :
    S.card + (∑ i, o i) ≤ ∑ i : Fin d, i.val := by
  classical
  let : Infinite K := Infinite.of_injective (fun i : ℕ => (i : K)) Nat.cast_injective
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset S
  let trans := fun a : K => (a-x)⁻¹
  have hinj : Function.Injective trans := by
    intro a b hab
    have hs : a - x = b - x := inv_injective hab
    exact sub_left_injective hs
  let q := fun j => expJet J (block j * x) * p j
  have hq : ∀ j, X ^ h j ∣ q j := fun j => dvd_mul_of_dvd_right (van j) _
  have hq0 : ∀ j, (q j).coeff (h j) ≠ 0 := by
    intro j
    rw [show q j = _ from rfl, preserve_start _ _ _ _ (van j)]
    exact start j
  rw [← card_image_of_injective S hinj]
  refine frequency_bound ho hh q hq hq0 J D hJ _ ?_ ?_
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact inv_ne_zero (sub_ne_zero.mpr (by intro he; exact hx (he ▸ ha)))
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨c,k,ck,hk,hrel⟩ := rel a ha
    refine ⟨c,k,ck,hk,(dvd_sub_left hrel).mp ?_⟩
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro i _
    have he := exp_add (block i * (a-x)) (block i*x) J
    rw [← mul_add, sub_add_cancel] at he
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    dsimp only [q, trans]
    rw [div_inv_eq_mul, ← mul_assoc, ← sub_mul]
    exact dvd_mul_of_dvd_left he _

#print axioms exp_add
#print axioms site_bound

end ProximityGap.LocatorJetSites
