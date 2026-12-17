/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Derivation.Basic

/-! # Finite closure of derivative rows

Rows on a differential chart evolve by a connection, not a linear map over
the function field. The scalar Leibniz term is essential. For any family of
starting rows in a space of dimension `d`, derivatives of orders below `d`
already span every derivative row. No independence assumption is needed.
-/
set_option autoImplicit false
namespace ProximityGap.DifferentialRowSpan
noncomputable section
open Module
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An additive row operator with the scalar Leibniz rule. -/
structure Connection (δ : K → K) where
  toAddMonoidHom : V →+ V
  leibniz : ∀ (a : K) (v : V), toAddMonoidHom (a • v) =
    a • toAddMonoidHom v + δ a • v

instance {δ : K → K} : CoeFun (Connection (V := V) δ) (fun _ => V → V) :=
  ⟨fun c => c.toAddMonoidHom⟩

namespace Connection

variable {δ : K → K} (c : Connection (V := V) δ) (v : ι → V)

/-- The first `n` derivative levels of all starting rows. -/
def rows (n : ℕ) : Submodule K V :=
  Submodule.span K {w | ∃ i, ∃ q < n, w = c^[q] (v i)}

theorem rows_mono : Monotone (c.rows v) := by
  intro a b h
  apply Submodule.span_mono
  rintro _ ⟨i,q,hq,rfl⟩
  exact ⟨i,q,hq.trans_le h,rfl⟩

theorem rows_zero : c.rows v 0 = ⊥ := by
  simp [rows]

theorem iterate_mem (i : ι) {q n : ℕ} (hq : q < n) : c^[q] (v i) ∈ c.rows v n :=
  Submodule.subset_span ⟨i,q,hq,rfl⟩

/-- Differentiating a span uses both the derivative row and its original row. -/
theorem derivative_mem {n : ℕ} {w : V} (hw : w ∈ c.rows v n) :
    c w ∈ c.rows v (n + 1) := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨i,q,hq,rfl⟩ := h
    simpa only [Function.iterate_succ_apply'] using
      c.iterate_mem v i (q := q + 1) (n := n + 1) (by omega)
  | zero =>
    change c.toAddMonoidHom 0 ∈ _
    rw [map_zero]
    exact (c.rows v (n + 1)).zero_mem
  | add a b ha hb ia ib =>
    rw [c.toAddMonoidHom.map_add]
    exact (c.rows v (n + 1)).add_mem ia ib
  | smul a w hw ih =>
    rw [c.leibniz]
    exact (c.rows v (n + 1)).add_mem ((c.rows v (n + 1)).smul_mem a ih)
      ((c.rows v (n + 1)).smul_mem _ (c.rows_mono v (by omega) hw))

/-- A single equality in the increasing chain forces differential invariance. -/
theorem closed_of_eq {n : ℕ} (h : c.rows v n = c.rows v (n + 1))
    {w : V} (hw : w ∈ c.rows v n) : c w ∈ c.rows v n := by
  rw [h]
  exact c.derivative_mem v hw

/-- Once the span stops growing it contains every later derivative row. -/
theorem all_mem_of_eq {n : ℕ} (h : c.rows v n = c.rows v (n + 1))
    (i : ι) (q : ℕ) : c^[q] (v i) ∈ c.rows v n := by
  induction q with
  | zero =>
    rw [h]
    exact c.iterate_mem v i (by omega)
  | succ q ih =>
    rw [Function.iterate_succ_apply']
    exact c.closed_of_eq v h ih

/-- Every later span equals a stabilized span. This includes a zero initial span. -/
theorem stable {n : ℕ} (h : c.rows v n = c.rows v (n + 1)) {m : ℕ} (hm : n ≤ m) :
    c.rows v m = c.rows v n := by
  apply le_antisymm _ (c.rows_mono v hm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,q,_,rfl⟩
  exact c.all_mem_of_eq v h i q

variable [FiniteDimensional K V]

/-- In dimension `d`, the levels `0,...,d-1` already span all derivative rows. -/
theorem dimension_stable :
    c.rows v (finrank K V) = c.rows v (finrank K V + 1) := by
  by_contra h
  have strict (n : ℕ) (hn : n ≤ finrank K V) : c.rows v n < c.rows v (n + 1) := by
    apply lt_of_le_of_ne (c.rows_mono v (by omega))
    intro he
    have a := c.stable v he hn
    have b := c.stable v he (by omega : n ≤ finrank K V + 1)
    exact h (a.trans b.symm)
  have growth (n : ℕ) (hn : n ≤ finrank K V + 1) : n ≤ finrank K (c.rows v n) := by
    induction n with
    | zero => omega
    | succ n ih =>
      have hh := Submodule.finrank_lt_finrank_of_lt (strict n (by omega))
      have := ih (by omega)
      omega
  have bound := Submodule.finrank_le (c.rows v (finrank K V + 1))
  have := growth (finrank K V + 1) le_rfl
  omega

/-- A finite row annihilator annihilates every derivative, at arbitrary order. -/
theorem annihilates_all {W : Type*} [AddCommGroup W] [Module K W]
    (L : V →ₗ[K] W) (h : ∀ i q, q < finrank K V → L (c^[q] (v i)) = 0)
    (i : ι) (q : ℕ) : L (c^[q] (v i)) = 0 := by
  have hp : c.rows v (finrank K V) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,t,ht,rfl⟩
    exact h j t ht
  exact hp (c.all_mem_of_eq v (c.dimension_stable v) i q)

/-- The finite system and the infinite system have exactly the same annihilators. -/
theorem annihilator_iff {W : Type*} [AddCommGroup W] [Module K W] (L : V →ₗ[K] W) :
    (∀ i q, q < finrank K V → L (c^[q] (v i)) = 0) ↔
      ∀ i q, L (c^[q] (v i)) = 0 :=
  ⟨fun h => c.annihilates_all v L h, fun h i q _ => h i q⟩

#print axioms derivative_mem
#print axioms stable
#print axioms dimension_stable
#print axioms annihilates_all
#print axioms annihilator_iff
end Connection
end
end ProximityGap.DifferentialRowSpan
