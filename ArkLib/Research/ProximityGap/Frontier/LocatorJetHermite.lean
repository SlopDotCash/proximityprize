/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.LocatorJetBlocks
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The interpolation factor in the locator determinant

Each repeated node is assigned consecutive Taylor coefficients, starting at
zero. The corresponding square matrix is nonsingular over every field.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.LocatorJetHermite
open Finset Matrix Polynomial LocatorJetBlocks
variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

omit [DecidableEq K] in
/-- A vanishing initial segment of the Taylor coefficients detects a root
of the corresponding multiplicity. -/
theorem mult_of_taylor {p : K[X]} (hp : p ≠ 0) (b : K) (n : ℕ)
    (hz : ∀ i < n, (taylor b p).coeff i = 0) : n ≤ rootMultiplicity b p := by
  rw [le_rootMultiplicity_iff hp]
  obtain ⟨g,hg⟩ := X_pow_dvd_iff.mpr hz
  refine ⟨taylor (-b) g, ?_⟩
  have he := congrArg (taylor (-b)) hg
  rw [taylor_taylor, neg_add_cancel, taylor_zero, taylor_mul, taylor_X_pow, map_neg] at he
  simpa [sub_eq_add_neg] using he

theorem all_orders {block : Fin d → K} {o : Fin d → ℕ} (ho : Enumeration block o)
    {p : K[X]} (hz : ∀ i, (taylor (block i) p).coeff (o i) = 0)
    (x : K) (s : ℕ) (hs : s < #{i | block i = x}) : (taylor x p).coeff s = 0 := by
  let S := univ.filter fun i => block i = x
  have hinj : Set.InjOn o S := by
    intro a ha b hb h
    exact ho.sep a b ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  have cover : S.image o = range S.card := by
    apply eq_of_subset_of_card_le
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have he := (mem_filter.mp hi).2
      have h := before_lt_size block o i
      rw [← ho.full i] at h
      exact mem_range.mpr (by simpa only [S, size, he] using h)
    · rw [card_image_of_injOn hinj, card_range]
  have hm : s ∈ S.image o := cover.symm ▸ mem_range.mpr hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
  rw [← (mem_filter.mp hi).2]
  exact hz i

/-- Uniqueness in the confluent interpolation problem. -/
theorem hermite_zero {block : Fin d → K} {o : Fin d → ℕ} (ho : Enumeration block o)
    {p : K[X]} (hd : p.natDegree < d)
    (hz : ∀ i, (taylor (block i) p).coeff (o i) = 0) : p = 0 := by
  by_contra hn
  have hsub : (univ : Finset (Fin d)).val.map block ≤ p.roots := by
    apply Multiset.le_iff_count.mpr
    intro b
    rw [Multiset.count_map, count_roots]
    change #{i | b = block i} ≤ rootMultiplicity b p
    have he : univ.filter (fun i => b = block i) = univ.filter (fun i => block i = b) := by
      ext i
      simp [eq_comm]
    rw [he]
    exact mult_of_taylor hn b _ (all_orders ho hz b)
  have hle := (Multiset.card_le_card hsub).trans (card_roots' p)
  simp only [Multiset.card_map, Finset.card_val, card_univ, Fintype.card_fin] at hle
  omega

/-- Entry of the transposed confluent Vandermonde matrix. -/
def jet (i : Fin d) (b : K) (s : ℕ) : K :=
  (taylor b (X ^ i.val)).coeff s

omit [DecidableEq K] in
theorem jet_formula (i : Fin d) (b : K) (s : ℕ) :
    jet i b s = i.val.choose s * b ^ (i.val - s) := by
  have eq : (X : K[X]) ^ i.val = monomial i.val 1 := by
    rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  rw [jet, taylor_coeff, eq, hasseDeriv_monomial, eval_monomial]
  simp

omit [DecidableEq K] in
theorem jet_zero (i : Fin d) (b : K) (s : ℕ) (hle : i.val < s) : jet i b s = 0 := by
  rw [jet_formula, Nat.choose_eq_zero_of_lt hle, Nat.cast_zero, zero_mul]

/-- No nontrivial relation among the monomial rows can vanish at all
the listed derivatives. -/
theorem interpolation_det {block : Fin d → K} {o : Fin d → ℕ} (ho : Enumeration block o) :
    (interpolation block o jet).det ≠ 0 := by
  let M := interpolation block o jet
  have li : LinearIndependent K M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    let p := ∑ j : Fin d, monomial j.val (a j)
    have hp : p.natDegree < d := by
      have h : p.natDegree ≤ d-1 := by
        apply natDegree_sum_le_of_forall_le
        intro j _
        exact (natDegree_monomial_le (a j)).trans (by have := j.isLt; omega)
      have := i.isLt
      omega
    have hz : ∀ j, (taylor (block j) p).coeff (o j) = 0 := by
      intro j
      have hv := congrFun ha j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Matrix.row, M, interpolation, Matrix.of_apply, jet, taylor_X_pow] at hv
      simpa only [p, map_sum, finsetSum_coeff, taylor_monomial, coeff_C_mul] using hv
    have zero := congrArg (fun f : K[X] => f.coeff i.val) (hermite_zero ho hp hz)
    simpa [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using zero
  have hu := Matrix.linearIndependent_row_iff_isUnit.mp li
  exact ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero

#print axioms hermite_zero
#print axioms interpolation_det

end ProximityGap.LocatorJetHermite
