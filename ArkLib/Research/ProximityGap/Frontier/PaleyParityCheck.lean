/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._R19HasseAudit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic character of a single parity check

Sum the product of the characters of all coordinates over a prescribed-sum
hyperplane. Pairing two further coordinates costs exactly one field cardinality
and a sign. This evaluates the distinct-site term at the interpolation threshold.
-/

namespace ProximityGap.PaleyParityCheck

open Finset ArkLib.ProximityGap.Frontier.R19HasseAudit

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The final coordinate of the word is determined by the sum check. -/
noncomputable def checkSum (n : ℕ) (t : F) : ℤ :=
  ∑ x : Fin n → F, (∏ i, quadraticChar F (x i)) * quadraticChar F (t - ∑ i, x i)

private theorem step (n : ℕ) (t : F) :
    checkSum (n + 1) t = ∑ a : F, quadraticChar F a * checkSum n (t - a) := by
  unfold checkSum
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => F)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, sub_add_eq_sub_sub, mul_assoc]

private theorem pair (ho : ringChar F ≠ 2) (t : F) :
    ∑ a : F, quadraticChar F a * quadraticChar F (t - a) =
      quadraticChar F (-1) * ((if t = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have hh : (∑ a : F, quadraticChar F ((a - 0) * (a - t))) =
      (if t = 0 then (Fintype.card F : ℤ) else 0) - 1 := by
    by_cases h : t = 0
    · subst t
      have hs (a : F) : quadraticChar F (a * a) =
          1 - (if a = 0 then 1 else 0 : ℤ) := by
        by_cases ha : a = 0
        · simp [ha]
        rw [ite_eq_right ha, sub_zero, ← sq, quadraticChar_sq_one' ha]
      simp only [sub_zero, hs]
      simp [sum_sub_distrib]
    · rw [ite_eq_right h, zero_sub]
      exact sum_quadraticChar_quadratic ho (Ne.symm h)
  rw [← hh, mul_sum]
  exact sum_congr rfl fun a _ => by
    rw [← map_mul, ← map_mul, show a * (t - a) = -1 * ((a - 0) * (a - t)) by ring]

/-- Both parity classes of the number of free coordinates. -/
theorem evaluate (ho : ringChar F ≠ 2) (r : ℕ) (t : F) :
    checkSum (2 * r) t = ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ r *
      quadraticChar F t ∧
    checkSum (2 * r + 1) t = ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ r *
      quadraticChar F (-1) * ((if t = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
  have ev (k : ℕ) (u : F) :
      (∀ v : F, checkSum (2 * k) v = ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ k *
        quadraticChar F v) →
      checkSum (2 * k + 1) u = ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ k *
        quadraticChar F (-1) * ((if u = 0 then (Fintype.card F : ℤ) else 0) - 1) := by
    intro hv
    rw [step, mul_assoc, ← pair ho, mul_sum]
    exact sum_congr rfl fun a _ => by rw [hv]; ring
  induction r generalizing t with
  | zero =>
    have hz (u : F) : checkSum (2 * 0) u =
        ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ 0 * quadraticChar F u := by
      simp [checkSum]
    exact ⟨hz t, ev 0 t hz⟩
  | succ r ih =>
    have he (u : F) : checkSum (2 * (r + 1)) u =
        ((Fintype.card F : ℤ) * quadraticChar F (-1)) ^ (r + 1) * quadraticChar F u := by
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega, step]
      simp_rw [fun v => (ih v).2, sub_eq_zero, mul_sub, mul_ite, mul_zero, mul_one,
        sum_sub_distrib, ← sum_mul, quadraticChar_sum_zero ho]
      simp only [sum_ite_eq, mem_univ, ite_true, zero_mul, sub_zero, pow_succ]
      ring
    exact ⟨he t, ev (r + 1) t he⟩

/-- Product of the differences from all other sites, the interpolation denominator. -/
def denom (s : Finset F) (x : F) : F := ∏ y ∈ s.erase x, (x - y)

theorem sign (s : Finset F) :
    ∏ x ∈ s, quadraticChar F (denom s x) = quadraticChar F (-1) ^ s.card.choose 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have he (x : F) (hx : x ∈ s) : denom (insert a s) x = (x - a) * denom s x := by
      have hn : a ≠ x := fun h => ha (h ▸ hx)
      unfold denom
      rw [erase_insert_of_ne hn, prod_insert (fun h => ha (mem_of_mem_erase h))]
    have hd : denom (insert a s) a = ∏ x ∈ s, (a - x) := by
      rw [denom, erase_insert ha]
    have hu : ∏ x ∈ s, quadraticChar F (denom (insert a s) x) =
        ∏ x ∈ s, quadraticChar F (x - a) * quadraticChar F (denom s x) := by
      exact prod_congr rfl fun x hx => by rw [he x hx, map_mul]
    rw [prod_insert ha, hu, prod_mul_distrib, ih, hd, map_prod, ← mul_assoc, ← prod_mul_distrib,
      card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    congr 1
    rw [← prod_const]
    refine prod_congr rfl fun x hx => ?_
    have hn : a - x ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hx))
    rw [← map_mul, show (a - x) * (x - a) = -1 * (a - x) ^ 2 by ring, map_mul,
      quadraticChar_sq_one' hn, mul_one]

/-- On a set of distinct sites the interpolation denominators remove the sign
in the character sum at zero. The last coordinate is the negative sum of the others. -/
theorem distinct (ho : ringChar F ≠ 2) (r : ℕ) (a : Fin (2 * r + 1) → F)
    (ha : Function.Injective a) (z : F) (hz : z ∉ univ.image a) :
    let s := insert z (univ.image a)
    (∑ u : Fin (2 * r + 1) → F, (∏ i, quadraticChar F (denom s (a i) * u i)) *
        quadraticChar F (denom s z * (0 - ∑ i, u i))) =
      (Fintype.card F : ℤ) ^ r * (Fintype.card F - 1 : ℤ) := by
  intro s
  have hs : s.card = 2 * r + 2 := by
    rw [show s = insert z (univ.image a) from rfl, card_insert_of_notMem hz,
      card_image_of_injective _ ha, card_univ, Fintype.card_fin]
  have hx : (2 * r + 2).choose 2 = (r + 1) * (2 * r + 1) := by
    rw [Nat.choose_two_right, show 2 * r + 2 - 1 = 2 * r + 1 by omega,
      show 2 * r + 2 = 2 * (r + 1) by ring, mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hχ : quadraticChar F (-1) ^ 2 = 1 := by
    rw [← map_pow, quadraticChar_sq_one' (neg_ne_zero.mpr one_ne_zero)]
  have hh := sign s
  rw [hs, hx, mul_comm (r + 1), pow_mul, pow_succ _ (2 * r), pow_mul,
    hχ, one_pow, one_mul] at hh
  have hw : (∏ i, quadraticChar F (denom s (a i))) * quadraticChar F (denom s z) =
      quadraticChar F (-1) ^ (r + 1) := by
    rw [← hh, mul_comm]
    conv_rhs => rw [show s = insert z (univ.image a) from rfl, prod_insert hz, prod_image ha.injOn]
  calc
    _ = quadraticChar F (-1) ^ (r + 1) * checkSum (2 * r + 1) (0 : F) := by
      rw [← hw, checkSum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [map_mul, prod_mul_distrib]
      ring
    _ = _ := by
      rw [(evaluate ho r 0).2, ite_eq_left rfl, mul_pow]
      have h1 : (quadraticChar F (-1) ^ (r + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hχ, one_pow]
      rw [pow_succ] at h1 ⊢
      linear_combination (Fintype.card F : ℤ) ^ r * (Fintype.card F - 1 : ℤ) * h1

#print axioms distinct
#print axioms evaluate

end ProximityGap.PaleyParityCheck
