/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetBlocks
import ArkLib.Research.ProximityGap.Frontier.LocatorJetOrder

/-!
# Counting exceptional inverse frequencies

For a nonzero frequency a, scale derivative row i by a^(-i). The matrix
is polynomial in the inverse frequency, and the first allowed coefficient
factors into an interpolation determinant and a block derivative determinant.
This file joins that identity to the determinant-order obstruction. It
takes the row degree cutoffs, a nonzero coefficient in the product of
the two determinants, and the specialized jet relations as inputs.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetRank

open Finset Polynomial Matrix LocatorJetBlocks LocatorJetOrder
variable {ι β K : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β] [Field K]

/-- Extract the coefficient of the inner variable, keeping the outer one. -/
def slice (p : K[X][X]) (v : ℕ) : K[X] :=
  p.sum fun i f => monomial i (f.coeff v)

theorem slice_coeff (p : K[X][X]) (v i : ℕ) :
    (slice p v).coeff i = (p.coeff i).coeff v := by
  classical
  rw [slice, coeff_sum]
  simp only [Polynomial.sum, coeff_monomial]
  rw [sum_eq_single i]
  · simp
  · intro b _ hbi
    simp [hbi]
  · intro hi
    simp [notMem_support_iff.mp hi]

theorem slice_eval (p : K[X][X]) (v : ℕ) (a : K) :
    (slice p v).eval a = (p.eval (C a)).coeff v := by
  rw [slice, eval_eq_sum (p := p), Polynomial.sum, Polynomial.sum, eval_finsetSum, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  simp [eval_monomial, ← map_pow, coeff_mul_C]

/-- Bound the degree by adding row caps, even when the terms of highest
degree cancel in the determinant expansion. -/
theorem row_bound {R : Type*} [CommRing R] (M : Matrix ι ι R[X]) (r : ι → ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ r i) : M.det.natDegree ≤ ∑ i, r i := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hb : (∏ i, M (σ i) i).natDegree ≤ ∑ i, r i := by
    apply (natDegree_prod_le _ _).trans
    exact (sum_le_sum fun i _ => h (σ i) i).trans_eq (Equiv.sum_comp σ r)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [hs, one_smul] using hb
  · rw [hs, Units.neg_smul, one_smul, natDegree_neg]
    exact hb

/-- A common factor at zero cannot use any nonzero parameter in the
root count. -/
theorem nonzero_root_bound (p : K[X]) (S : Finset K) {q : ℕ}
    (hq : X ^ q ∣ p) (hne : p ≠ 0) (hn : ∀ a ∈ S, a ≠ 0)
    (he : ∀ a ∈ S, p.eval a = 0) :
    S.card + q ≤ p.natDegree := by
  obtain ⟨g, rfl⟩ := hq
  have hg : g ≠ 0 := right_ne_zero_of_mul hne
  have hcard : S.card ≤ g.natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    change a ∈ S at ha
    rw [mem_roots hg, IsRoot.def]
    have h := he a ha
    rw [eval_mul, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (hn a ha))
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg, natDegree_X_pow, add_comm]
  omega

/-- If W is the determinant in the inverse frequency and the starting
coefficient of W has a nonzero inner coefficient at v, there are at
most total derivative order minus within-block order exceptional values. -/
theorem rank_budget (M : Matrix ι ι K[X][X]) (h r : ι → ℕ)
    (J D v q : ℕ) (hv : v ≤ ∑ j, h j) (hJ : D + (∑ i, r i) ≤ J)
    (degree : ∀ i j, (M i j).natDegree ≤ r i)
    (order : X ^ q ∣ M.det) (lead : (M.det.coeff q).coeff v ≠ 0)
    (S : Finset K) (nonzero : ∀ a ∈ S, a ≠ 0)
    (hc : ∀ a ∈ S, ∀ i j, X ^ h j ∣ X ^ r i * (M i j).eval (C a))
    (rel : ∀ a ∈ S, ∃ c : ι → K[X], ∃ k : ι, (c k).coeff 0 ≠ 0 ∧ h k < D ∧
      ∀ i, X ^ J ∣ X ^ r i * ∑ j, c j * (M i j).eval (C a)) :
    S.card + q ≤ ∑ i, r i := by
  let p := slice M.det v
  have hp : p ≠ 0 := by
    intro he
    apply lead
    rw [← slice_coeff]
    change p.coeff q = 0
    rw [he, coeff_zero]
  have ho : X ^ q ∣ p := by
    rw [X_pow_dvd_iff]
    intro a ha
    rw [show p = _ from rfl, slice_coeff, X_pow_dvd_iff.mp order a ha, coeff_zero]
  have hd : p.natDegree ≤ M.det.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro a ha
    exact (slice_coeff _ _ _).trans (by rw [coeff_eq_zero_of_natDegree_lt ha, coeff_zero])
  refine (nonzero_root_bound p S ho hp nonzero ?_).trans
    (hd.trans (row_bound M r degree))
  intro a ha
  obtain ⟨c,k,hk,hkD,hkill⟩ := rel a ha
  have hsum := add_sum_erase univ h (mem_univ k)
  have gap : v + (∑ i, r i) < J + ∑ j ∈ univ.erase k, h j := by omega
  change (slice M.det v).eval a = 0
  rw [slice_eval]
  change ((evalRingHom (C a)) (M.det)).coeff v = 0
  rw [RingHom.map_det]
  exact coefficient_zero _ h r (hc a ha) c k hk J v hkill gap

/-- The frequency loss bound applied directly to the block matrix.
No bound on individual coefficient heights is used here. -/
theorem block_budget {block : ι → β} {o : ι → ℕ} (ho : Enumeration block o)
    (u : ι → β → ℕ → K[X]) (f : ι → ℕ → K[X]) (h r : ι → ℕ)
    (J D v : ℕ) (hv : v ≤ ∑ j, h j) (hJ : D + (∑ i, r i) ≤ J)
    (cutoff : ∀ i b s, r i < s → u i b s = 0)
    (lead : ((interpolation block o u).det * (derivatives block o f).det).coeff v ≠ 0)
    (S : Finset K) (nonzero : ∀ a ∈ S, a ≠ 0)
    (hc : ∀ a ∈ S, ∀ i j, X ^ h j ∣ X ^ r i *
      (jets block u f (Fintype.card ι) i j).eval (C a))
    (rel : ∀ a ∈ S, ∃ c : ι → K[X], ∃ k : ι, (c k).coeff 0 ≠ 0 ∧ h k < D ∧
      ∀ i, X ^ J ∣ X ^ r i * ∑ j, c j *
        (jets block u f (Fintype.card ι) i j).eval (C a)) :
    S.card + (∑ i, o i) ≤ ∑ i, r i := by
  refine rank_budget _ h r J D v _ hv hJ ?_ (jets_order ho u f (Fintype.card ι))
    (by rw [first_coefficient ho]; exact lead) S nonzero hc rel
  intro i j
  simp only [jets, Matrix.of_apply]
  apply natDegree_sum_le_of_forall_le
  intro s _
  by_cases he : s.val ≤ r i
  · exact (natDegree_mul_le).trans (by rw [natDegree_X_pow, natDegree_C, add_zero]; exact he)
  · simp [cutoff i _ _ (lt_of_not_ge he)]

#print axioms nonzero_root_bound
#print axioms rank_budget
#print axioms block_budget

end ProximityGap.LocatorJetRank
