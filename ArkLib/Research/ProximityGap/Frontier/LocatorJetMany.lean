/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetInitial
import ArkLib.Research.ProximityGap.Frontier.LocatorJetRank
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ordinary Wronskians at several expansion points

Count the sites at which independent polynomial columns lose rank after
truncation. The witnesses are changes of basis at individual sites.
The polynomials have distinct starting orders after one common basis
change, while each local change can put different columns in the kernel.
-/
set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetMany
open Finset Polynomial Matrix LocatorJetBlocks LocatorJetInitial LocatorJetRank

variable {K : Type*} [Field K] {d : ℕ}

def wr (p : Fin d → K[X]) : Matrix (Fin d) (Fin d) K[X] :=
  Matrix.of fun i j => derivative^[i.val] (p j)

/-- The one-block case of the initial determinant identity. -/
theorem wr_ne_zero [CharZero K] (p : Fin d → K[X]) (h : Fin d → ℕ)
    (inj : Function.Injective h) (van : ∀ j, X ^ h j ∣ p j)
    (start : ∀ j, (p j).coeff (h j) ≠ 0) : (wr p).det ≠ 0 := by
  let block := fun _ : Fin d => ()
  have ho : Enumeration block Fin.val := by
    constructor
    · exact fun _ _ _ eq => Fin.ext eq
    · intro i
      have hf : (univ.filter fun j : Fin d => block j = block i ∧ j.val < i.val) = Iio i := by
        ext j
        simp [block]
      rw [before, hf, Fin.card_Iio]
  have hh : Separated block h := fun _ _ _ eq => inj eq
  obtain ⟨v,_,hv⟩ := initial_det ho hh p van start
  have he : derivatives block Fin.val (fun j s => derivative^[s] (p j)) = wr p := by
    ext i j : 1
    simp [derivatives, block, wr]
  rw [he] at hv
  intro hz
  exact hv (by rw [hz, coeff_zero])

theorem wr_degree (p : Fin d → K[X]) (D : ℕ) (cap : ∀ i, (p i).natDegree ≤ D) :
    (wr p).det.natDegree ≤ d * D := by
  have h : ∀ i j, (wr p i j).natDegree ≤ D :=
    fun i j => (natDegree_iterate_derivative (p j) i.val).trans
      ((Nat.sub_le _ _).trans (cap j))
  simpa using row_bound (wr p) (fun _ => D) h

/-- A witness that at least m independent combinations vanish to order J
at x. Matrix columns give the linear combinations. -/
def Drops (p : Fin d → K[X]) (J m : ℕ) (x : K) : Prop :=
  ∃ (A : Matrix (Fin d) (Fin d) K) (S : Finset (Fin d)), A.det ≠ 0 ∧ m ≤ S.card ∧
    ∀ j ∈ S, (X - C x) ^ J ∣ ∑ k, C (A k j) * p k

theorem factored_columns (M : Matrix (Fin d) (Fin d) K[X]) (g : K[X])
    (h : Fin d → ℕ) (hv : ∀ i j, g ^ h j ∣ M i j) :
    g ^ (∑ j, h j) ∣ M.det := by
  choose f hf using hv
  let A := Matrix.of f
  have eq : M = Matrix.of fun i j => g ^ h j * A i j := by
    ext i j : 1
    exact hf i j
  rw [eq, det_mul_row, prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

/-- Every derivative loses at most its order. -/
theorem drop_order {p : Fin d → K[X]} {J m : ℕ} {x : K} (bad : Drops p J m x) :
    (X - C x) ^ (m * J - ∑ i : Fin d, i.val) ∣ (wr p).det := by
  obtain ⟨A,S,ha,hs,hv⟩ := bad
  let g : K[X] := X - C x
  let B := wr p * C.mapMatrix A
  let M := Matrix.of fun (i j : Fin d) => g ^ i.val * B i j
  let a := fun j => if j ∈ S then J else 0
  have hcol : ∀ i j, g ^ a j ∣ M i j := by
    intro i j
    by_cases hj : j ∈ S
    · have he : B i j = derivative^[i.val] (∑ k, C (A k j) * p k) := by
        rw [iterate_derivative_sum]
        simp only [B, Matrix.mul_apply, wr, of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          iterate_derivative_C_mul]
        apply sum_congr rfl
        intro k _
        exact mul_comm _ _
      change g ^ a j ∣ g ^ i.val * B i j
      rw [he, show a j = J from ite_eq_left hj]
      apply (pow_dvd_pow g (show J ≤ i.val + (J - i.val) by omega)).trans
      rw [pow_add]
      exact mul_dvd_mul_left _ (pow_sub_dvd_iterate_derivative_of_pow_dvd i.val (hv j hj))
    · simp [a, hj]
  have hm := factored_columns M g a hcol
  have hsum : ∑ j, a j = S.card * J := by simp [a, sum_ite_mem]
  change g ^ (∑ j, a j) ∣ (Matrix.of fun (i j : Fin d) => g ^ i.val * B i j).det at hm
  rw [hsum, det_mul_column, prod_pow_eq_pow_sum] at hm
  have hm' : g ^ (m * J) ∣ g ^ (∑ i : Fin d, i.val) * B.det :=
    (pow_dvd_pow _ (Nat.mul_le_mul_right J hs)).trans hm
  have hb : g ^ (m * J - ∑ i : Fin d, i.val) ∣ B.det := by
    by_cases hd : (∑ i : Fin d, i.val) ≤ m * J
    · have nz : g ^ (∑ i : Fin d, i.val) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero x)
      apply (mul_dvd_mul_iff_left nz).mp
      rw [← pow_add, Nat.add_sub_of_le hd]
      exact hm'
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hd)]
  unfold B at hb
  rw [det_mul, ← RingHom.map_det] at hb
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd_mul_right.mp hb

/-- Bound the population of exceptional expansion points by the degree
of one ordinary Wronskian, with the full multiplicity at each point. -/
theorem bad_points [CharZero K] (p : Fin d → K[X]) (h : Fin d → ℕ)
    (inj : Function.Injective h) (van : ∀ j, X ^ h j ∣ p j)
    (start : ∀ j, (p j).coeff (h j) ≠ 0)
    (D J m : ℕ) (cap : ∀ i, (p i).natDegree ≤ D)
    (S : Finset K) (bad : ∀ x ∈ S, Drops p J m x) :
    S.card * (m * J - ∑ i : Fin d, i.val) ≤ d * D := by
  classical
  let f := (wr p).det
  have hn : f ≠ 0 := wr_ne_zero p h inj van start
  calc
    _ = ∑ _x ∈ S, (m * J - ∑ i : Fin d, i.val) := by simp
    _ ≤ ∑ x ∈ S, f.roots.count x := by
      apply sum_le_sum
      intro x hx
      rw [count_roots, le_rootMultiplicity_iff hn]
      exact drop_order (bad x hx)
    _ ≤ ∑ x ∈ S ∪ f.roots.toFinset, f.roots.count x :=
      sum_le_sum_of_subset (subset_union_left)
    _ = f.roots.card := Multiset.sum_count_eq_card
      (fun _ hmem => mem_union_right _ (Multiset.mem_toFinset.mpr hmem))
    _ ≤ d * D := (card_roots' _).trans (wr_degree p D cap)

#print axioms wr_ne_zero
#print axioms drop_order
#print axioms bad_points
end ProximityGap.LocatorJetMany
