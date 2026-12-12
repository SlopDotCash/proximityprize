/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaForcedVandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Degree cost of separating a supported list by products

At one label over budget, safety makes an entire row pair coincide at
each outside point, even after forming arbitrary products of compatible
deformations. A nonsingular matrix of these products must have enough
column degree to pay for the outside locator.
-/
set_option autoImplicit false
open Polynomial Finset Code
open scoped NNReal ENNReal

namespace ProximityGap.McaForcedVandermonde

variable {F I J M : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [LinearOrder J] [Fintype J] [AddCommGroup M] [Module F M]

/-- Each permutation of a polynomial determinant pays for each column once. -/
theorem column_bound (A : Matrix J J F[X]) (d : J → ℕ)
    (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (sum_le_sum fun j _ => hd _ j)

open Classical in
/-- A matrix whose rows respect the forced ties cannot separate all the
labels under safety unless its column degree budget covers the complement. -/
theorem determinant_budget (D : I ↪ F) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (hq : Nat.card F < 2^256) (hJ : Fintype.card J = Nat.card F / 2^128 + 1)
    (hd : ∀ u i, (f i u).natDegree ≤ k)
    (ha : ∀ u i, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤
        Nat.card F / 2^128)
    (A : Matrix J J F[X]) (d : J → ℕ) (hdeg : ∀ i j, (A i j).natDegree ≤ d j)
    (he : ∀ z : F, ∀ i i' : J, (∀ u, (f i u).eval z = (f i' u).eval z) →
      ∀ j, (A i j).eval z = (A i' j).eval z) (hne : A.det ≠ 0) :
    Fintype.card F - Fintype.card I ≤ ∑ j, d j := by
  classical
  let E := (univ : Finset F) \ univ.map D
  have hE : E.card = Fintype.card F - Fintype.card I := by
    simp [E, card_sdiff_of_subset (subset_univ _)]
  have hc : (univ : Finset J).card = Nat.card F / 2^128 + 1 := card_univ.trans hJ
  by_contra! h
  apply hne
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := (Subtype.val : E → F)) Subtype.val_injective
  · intro z
    have hout : ∀ x, D x ≠ z.val :=
      fun x hx => (mem_sdiff.mp z.property).2 (mem_map.mpr ⟨x, mem_univ _, hx⟩)
    obtain ⟨e, he', ht⟩ := forced_pair D univ f y δ hk
      (show Nat.card F / 2^128 < (univ : Finset J).card by omega)
      (edge_room _ _ hq hc) (fun u i _ => hd u i) (fun u i _ => ha u i) hsafe z.val hout
    change (Polynomial.evalRingHom z.val) A.det = 0
    rw [RingHom.map_det]
    apply Matrix.det_zero_of_row_eq (mem_filter.mp he').2.ne
    funext j
    exact he z.val _ _ ht j
  · simpa only [Fintype.card_coe, hE] using (column_bound A d hdeg).trans_lt h

open Classical in
/-- Arbitrary monomial columns, with repetitions and the empty product
allowed. A column may use different deformation parameters from every other. -/
theorem product_budget {T : Type} (D : I ↪ F) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (hq : Nat.card F < 2^256) (hJ : Fintype.card J = Nat.card F / 2^128 + 1)
    (hd : ∀ u i, (f i u).natDegree ≤ k)
    (ha : ∀ u i, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤
        Nat.card F / 2^128)
    (S : J → Finset T) (u : J → T → M)
    (hne : (Matrix.of fun i j => ∏ t ∈ S j, f i (u j t)).det ≠ 0) :
    Fintype.card F - Fintype.card I ≤ (∑ j, (S j).card) * k := by
  classical
  rw [sum_mul]
  refine determinant_budget D f y δ hk hq hJ hd ha hsafe
    (Matrix.of fun i j => ∏ t ∈ S j, f i (u j t)) (fun j => (S j).card * k) ?_ ?_ hne
  · intro i j
    rw [Matrix.of_apply]
    refine (natDegree_prod_le _ _).trans ?_
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := S j) fun t _ => hd (u j t) i)
  · intro z i i' ht j
    simp only [Matrix.of_apply, eval_prod]
    exact prod_congr rfl fun t _ => ht (u j t)

#print axioms column_bound
#print axioms determinant_budget
#print axioms product_budget

end ProximityGap.McaForcedVandermonde
