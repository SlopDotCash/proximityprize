/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators

/-! # Simultaneous coincidences under a multiplicative fibre shift

Subtracting two translated words eliminates the received word. Every
simultaneous coincidence then gives a distinct root of a polynomial
of degree below the message dimension.
-/

set_option autoImplicit false
namespace ProximityGap.WeightedFibreJohnson
open Finset Polynomial

variable {K Y M : Type*} [Field K]

/-- Subtract a polynomial and divide by the indicated power at each site. -/
def translated (U : K → K) (F : K[X]) (D : Y × M ↪ K) (r : ℕ) (y : Y) (x : M) : K :=
  (U (D (y, x)) - F.eval (D (y, x))) / D (y, x) ^ r

/-- A common coincidence forces the difference to scale by the prescribed power. -/
theorem translated_shift_root (U : K → K) (F G : K[X]) (D : Y × M ↪ K)
    (r : ℕ) (σ : Equiv.Perm M) {τ : K}
    (shift : ∀ y x, D (y, σ x) = τ * D (y, x)) (nz : ∀ i, D i ≠ 0)
    (y : Y) (x : M)
    (hf : translated U F D r y x = translated U F D r y (σ x))
    (hg : translated U G D r y x = translated U G D r y (σ x)) :
    IsRoot ((F - G).comp (C τ * X) - C (τ ^ r) * (F - G)) (D (y, x)) := by
  have h := congrArg₂ (fun a b : K => a - b) hg hf
  simp only [translated, ← sub_div, sub_sub_sub_cancel_left, ← eval_sub] at h
  have he := (div_eq_div_iff (pow_ne_zero r (nz (y, x)))
    (pow_ne_zero r (nz (y, σ x)))).mp h
  rw [shift y x, mul_pow, ← mul_assoc, mul_comm _ (τ ^ r)] at he
  rw [IsRoot, eval_sub, sub_eq_zero, eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C]
  exact (mul_right_cancel₀ (pow_ne_zero r (nz (y, x))) he).symm

variable [Fintype Y] [Fintype M] [DecidableEq K]

/-- Number of sites where both translated words are unchanged by the shift. -/
def simultaneous (U : K → K) (F G : K[X]) (D : Y × M ↪ K) (r : ℕ)
    (σ : Equiv.Perm M) : ℕ :=
  ∑ y, (univ.filter fun x =>
    translated U F D r y x = translated U F D r y (σ x) ∧
    translated U G D r y x = translated U G D r y (σ x)).card

/-- Unless the polynomial difference scales identically, simultaneous
coincidences across all fibres number strictly fewer than k. -/
theorem simultaneous_lt (U : K → K) (F G : K[X]) (D : Y × M ↪ K)
    (r : ℕ) (σ : Equiv.Perm M) {τ : K} {k : ℕ}
    (shift : ∀ y x, D (y, σ x) = τ * D (y, x)) (nz : ∀ i, D i ≠ 0)
    (hF : F.natDegree < k) (hG : G.natDegree < k)
    (hne : (F - G).comp (C τ * X) ≠ C (τ ^ r) * (F - G)) :
    simultaneous U F G D r σ < k := by
  let P := (F - G).comp (C τ * X) - C (τ ^ r) * (F - G)
  have hp : P ≠ 0 := sub_ne_zero.mpr hne
  have hd : (F - G).natDegree < k := (natDegree_sub_le ..).trans_lt (max_lt hF hG)
  have degree_lt : P.natDegree < k := by
    refine (natDegree_sub_le ..).trans_lt (max_lt ?_ ((natDegree_C_mul_le ..).trans_lt hd))
    refine natDegree_comp_le.trans_lt ?_
    have hlin : (C τ * X).natDegree ≤ 1 := (natDegree_C_mul_le ..).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ hlin).trans_lt (by simpa using hd)
  let S := univ.filter fun i : Y × M =>
    translated U F D r i.1 i.2 = translated U F D r i.1 (σ i.2) ∧
    translated U G D r i.1 i.2 = translated U G D r i.1 (σ i.2)
  have hs : simultaneous U F G D r σ = (S.map D).card := by
    simp only [simultaneous, card_map, S, Finset.card_filter, Fintype.sum_prod_type]
  rw [hs]
  refine lt_of_le_of_lt (card_le_degree_of_subset_roots (p := P) ?_) degree_lt
  intro z hz
  obtain ⟨⟨y, x⟩, hi, rfl⟩ := mem_map.mp hz
  obtain ⟨hf, hg⟩ := (mem_filter.mp hi).2
  exact (mem_roots hp).mpr (translated_shift_root U F G D r σ shift nz y x hf hg)

#print axioms simultaneous_lt
end ProximityGap.WeightedFibreJohnson
