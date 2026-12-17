/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionJets
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finsupp.Order

/-! # Formal branches and separators from a distinct value coordinate -/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open Finset Module MvPowerSeries

variable {K A T : Type*} [Field K] [CommRing A] [Algebra K A]

private def idx (i j k : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k

/-- Formal pullback provides the triangular coefficient maps without
requiring a global parametrization. -/
def localOfSeries (x y z : A) (p : A →ₐ[K] MvPowerSeries (Fin 3) K)
    (hx : p x = X 0) (hy : p y = X 1) (hz : p z = X 2) : LocalChart K x y z where
  read i j k := (coeff (idx i j k)).comp p.toLinearMap
  first i j k F := by
    have he : idx i j k - Finsupp.single 0 1 = idx (i-1) j k := by
      ext l
      fin_cases l <;> simp [idx]
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,hx,
      X_def,coeff_monomial_mul,Finsupp.single_le_iff,he,one_mul]
    cases i <;> simp [idx]
  second i j k F := by
    have he : idx i j k - Finsupp.single 1 1 = idx i (j-1) k := by
      ext l
      fin_cases l <;> simp [idx]
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,hy,
      X_def,coeff_monomial_mul,Finsupp.single_le_iff,he,one_mul]
    cases j <;> simp [idx]
  third i j k F := by
    have he : idx i j k - Finsupp.single 2 1 = idx i j (k-1) := by
      ext l
      fin_cases l <;> simp [idx]
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,hz,
      X_def,coeff_monomial_mul,Finsupp.single_le_iff,he,one_mul]
    cases k <;> simp [idx]

variable [Fintype T] [DecidableEq T]

private theorem separators (V : ℕ → Submodule K A) (hm : Monotone V)
    (one : (1:A) ∈ V 0) (u : A)
    (inc : ∀ n a, a ∈ V n → u*a ∈ V (n+1))
    (ev : T → A →ₐ[K] K) (inj : Function.Injective (fun i => ev i u)) :
    ∃ sep : T → A, (∀ i, sep i ∈ V (Fintype.card T)) ∧
      ∀ i j, ev i (sep j) = if i = j then 1 else 0 := by
  let term (j i : T) : A := (ev j u - ev i u)⁻¹ • (u-algebraMap K A (ev i u))
  refine ⟨fun j => ∏ i ∈ univ.erase j, term j i, ?_, ?_⟩
  · intro j
    have h (s : Finset T) : ∏ i ∈ s, term j i ∈ V s.card := by
      induction s using Finset.induction_on with
      | empty => simpa using one
      | @insert i s hi ih =>
        rw [prod_insert hi,card_insert_of_notMem hi]
        unfold term
        rw [smul_mul_assoc,sub_mul,← Algebra.smul_def]
        exact (V _).smul_mem _ ((V _).sub_mem (inc _ _ ih)
          ((V _).smul_mem _ (hm (Nat.le_succ _) ih)))
    exact hm (card_le_univ _) (h _)
  · intro i j
    rw [map_prod]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply prod_eq_one
      intro k hk
      have hne : ev i u - ev k u ≠ 0 :=
        sub_ne_zero.mpr (fun h => (mem_erase.mp hk).1 (inj h.symm))
      simp [term,hne,smul_eq_mul]
    · rw [ite_eq_right he]
      exact prod_eq_zero (mem_erase.mpr ⟨he,mem_univ _⟩) (by simp [term])

/-- The value coordinate separates distinct trajectories over the
function field. The fixed shift in the level is the list size. -/
theorem branchLower (V : ℕ → Submodule K A)
    (finite : ∀ i, FiniteDimensional K (V i)) (hm : Monotone V)
    (one : (1:A) ∈ V 0) (u : A) (inc : ∀ n a, a ∈ V n → u*a ∈ V (n+1))
    (x y z : A) (d : ℕ)
    (hx : ∀ r F, F ∈ V r → x*F ∈ V (d+r))
    (hy : ∀ r F, F ∈ V r → y*F ∈ V (d+r))
    (hz : ∀ r F, F ∈ V r → z*F ∈ V (d+r))
    (p : T → A →ₐ[K] MvPowerSeries (Fin 3) K)
    (px : ∀ i, p i x = X 0) (py : ∀ i, p i y = X 1) (pz : ∀ i, p i z = X 2)
    (ev : T → A →ₐ[K] K) (evp : ∀ i a, constantCoeff (p i a) = ev i a)
    (inj : Function.Injective (fun i => ev i u)) (r : ℕ) :
    Fintype.card T * r^3 ≤ 6 * finrank K (V (d*r+Fintype.card T)) := by
  obtain ⟨sep,hs,delta⟩ := separators V hm one u inc ev inj
  refine jetLower V finite hm x y z d _ hx hy hz
    (fun i => localOfSeries x y z (p i) (px i) (py i) (pz i)) sep hs ?_ r
  intro i j
  change coeff (idx 0 0 0) (p i (sep j)) = _
  rw [show idx 0 0 0 = 0 by simp [idx],coeff_zero_eq_constantCoeff_apply,evp,delta]

#print axioms branchLower
end ProximityGap.SectionHilbert
