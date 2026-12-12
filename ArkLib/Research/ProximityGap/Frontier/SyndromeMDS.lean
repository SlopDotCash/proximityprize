/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ReedSolomon
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Reed–Solomon syndromes on prescribed supports

Use the quotient by the code as the syndrome space. A word supported on
a fixed set is determined by its syndrome up to the redundancy threshold.
Above that threshold interpolation on the complement gives a lift.
-/

namespace ProximityGap.SyndromeDepth

open Module ReedSolomon

variable {K I : Type} [Field K] [Fintype I] {k : ℕ} (α : I ↪ K)

/-- The syndrome space has dimension equal to the redundancy. -/
theorem syndrome_finrank (hk : k ≤ Fintype.card I) :
    finrank K ((I → K) ⧸ code α k) = Fintype.card I - k := by
  have hd : finrank K (code α k) = k := dim_eq_deg_of_le hk
  have hr := (code α k).finrank_quotient_add_finrank
  rw [hd, finrank_fintype_fun_eq_card] at hr
  omega

variable {S : Finset I}

/-- Two lifts on the same support of size at most the redundancy coincide. -/
theorem syndrome_injective (hk : k ≤ Fintype.card I) (hs : S.card ≤ Fintype.card I - k)
    {x y : I → K} (hx : ∀ i ∉ S, x i = 0) (hy : ∀ i ∉ S, y i = 0)
    (heq : (code α k).mkQ x = (code α k).mkQ y) : x = y := by
  classical
  have hc : x - y ∈ code α k := (Submodule.Quotient.eq (code α k)).mp heq
  obtain ⟨p, hp, he⟩ := mem_code_iff_eval.mp hc
  have hsize : k ≤ Sᶜ.card := by rw [Finset.card_compl]; omega
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Sᶜ α.injective.injOn
      (hp.trans_le (WithBot.coe_le_coe.mpr hsize))
    intro i hi
    have hn := Finset.mem_compl.mp hi
    rw [he, Pi.sub_apply, hx i hn, hy i hn, sub_zero]
  funext i
  exact sub_eq_zero.mp (by simpa [hz] using (he i).symm)

/-- Every syndrome has a lift on any support of size at least the redundancy. -/
theorem syndrome_surjective (hs : Fintype.card I - k ≤ S.card)
    (z : (I → K) ⧸ code α k) :
    ∃ x : I → K, (∀ i ∉ S, x i = 0) ∧ (code α k).mkQ x = z := by
  classical
  obtain ⟨y, rfl⟩ := (code α k).mkQ_surjective z
  let p := Lagrange.interpolate Sᶜ α y
  have hsize : Sᶜ.card ≤ k := by rw [Finset.card_compl]; omega
  have hp : p.degree < k :=
    (Lagrange.degree_interpolate_lt y (s := Sᶜ) α.injective.injOn).trans_le
      (WithBot.coe_le_coe.mpr hsize)
  refine ⟨y - evalOnPoints α p, ?_, ?_⟩
  · intro i hi
    exact sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node y α.injective.injOn
      (Finset.mem_compl.mpr hi)).symm
  · refine (Submodule.Quotient.eq (code α k) (x := y - evalOnPoints α p) (y := y)).mpr ?_
    rw [sub_right_comm, sub_self, zero_sub]
    exact (code α k).neg_mem (evalOnPoints_mem_code_of_degree_lt hp)

#print axioms syndrome_finrank
#print axioms syndrome_injective
#print axioms syndrome_surjective

end ProximityGap.SyndromeDepth
