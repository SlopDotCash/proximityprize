/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonBudget
import Mathlib.Data.Finset.Lattice.Fold

/-! # Extracting the degree budget of a factored bivariate polynomial

A largest ordinate exponent on the highest face witnesses a product
coefficient attaining the sum of the heights. The first result allows
both weights to vary, including zero. The second converts the coefficient
cap to the content, linear and nonlinear budgets in the quadratic proof.
-/

set_option autoImplicit false
open Polynomial Finset
namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K]

/-- The support formula for bivariate natWeightedDegree. -/
noncomputable def height (F : K[X][X]) (u v : ℕ) : ℕ :=
  F.support.sup fun j => u*(F.coeff j).natDegree+v*j

private theorem highest {F : K[X][X]} (hf : F ≠ 0) (u v : ℕ) :
    ∃ j, F.coeff j ≠ 0 ∧ u*(F.coeff j).natDegree+v*j = height F u v ∧
      ∀ k, F.coeff k ≠ 0 → j < k → u*(F.coeff k).natDegree+v*k < height F u v := by
  let a := fun i => u*(F.coeff i).natDegree+v*i
  obtain ⟨b,hb,hmax⟩ := F.support.exists_max_image a (support_nonempty.mpr hf)
  have htop : a b = height F u v := le_antisymm
    (Finset.le_sup (f := a) hb) (Finset.sup_le hmax)
  let S := F.support.filter fun i => a i = height F u v
  have hn : S.Nonempty := ⟨b,mem_filter.mpr ⟨hb,htop⟩⟩
  let j := S.max' hn
  obtain ⟨hj,he⟩ := mem_filter.mp (S.max'_mem hn)
  refine ⟨j,mem_support_iff.mp hj,he,?_⟩
  intro k hk hlt
  have hmem := mem_support_iff.mpr hk
  refine lt_of_le_of_ne (Finset.le_sup (f := a) hmem) ?_
  intro heq
  exact (not_le.mpr hlt) (le_max' S k (mem_filter.mpr ⟨hmem,heq⟩))

theorem height_lower {F G : K[X][X]} (hf : F ≠ 0) (hg : G ≠ 0) (u v : ℕ) :
    height F u v + height G u v ≤ height (F*G) u v := by
  obtain ⟨j,hj,hj',hjmax⟩ := highest hf u v
  obtain ⟨k,hk,hk',hkmax⟩ := highest hg u v
  let n := (F.coeff j).natDegree + (G.coeff k).natDegree
  have hne : ((F*G).coeff (j+k)).coeff n ≠ 0 := by
    rw [coeff_mul,finsetSum_coeff,sum_eq_single_of_mem (j,k) (mem_antidiagonal.mpr rfl)]
    · have hn : n = (F.coeff j * G.coeff k).natDegree := (natDegree_mul hj hk).symm
      rw [hn,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (mul_ne_zero hj hk)
    · rintro ⟨i,l⟩ hi hne
      have hil : i+l = j+k := mem_antidiagonal.mp hi
      change (F.coeff i * G.coeff l).coeff n = 0
      by_contra hn
      have hpair : F.coeff i * G.coeff l ≠ 0 := by intro hz; simp [hz] at hn
      have hf' := left_ne_zero_of_mul hpair
      have hg' := right_ne_zero_of_mul hpair
      have h₁ := hjmax i hf'
      have h₂ := hkmax l hg'
      have hi' : u*(F.coeff i).natDegree+v*i ≤ height F u v :=
        Finset.le_sup (f := fun r => u*(F.coeff r).natDegree+v*r) (mem_support_iff.mpr hf')
      have hl' : u*(G.coeff l).natDegree+v*l ≤ height G u v :=
        Finset.le_sup (f := fun r => u*(G.coeff r).natDegree+v*r) (mem_support_iff.mpr hg')
      have hv := congrArg (v*·) hil
      have hu := Nat.mul_le_mul_left u ((le_natDegree_of_ne_zero hn).trans natDegree_mul_le)
      dsimp only [n] at hu
      simp only [mul_add] at hu hv
      have he : i=j := by omega
      have he' : l=k := by omega
      exact hne (Prod.ext he he')
  have hc : (F*G).coeff (j+k) ≠ 0 := by intro hz; simp [hz] at hne
  have hu := Nat.mul_le_mul_left u (le_natDegree_of_ne_zero hne)
  dsimp only [n] at hu
  rw [mul_add] at hu
  apply le_trans _ (Finset.le_sup (f := fun r => u*((F*G).coeff r).natDegree+v*r)
    (mem_support_iff.mpr hc))
  rw [mul_add v]
  omega

theorem height_prod {ι : Type*} (S : Finset ι) (F : ι → K[X][X]) (u v : ℕ)
    (h : ∀ i ∈ S, F i ≠ 0) :
    ∑ i ∈ S, height (F i) u v ≤ height (∏ i ∈ S, F i) u v := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Nat.zero_le _
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hS : ∀ j ∈ S, F j ≠ 0 := fun j hj => h j (mem_insert_of_mem hj)
    exact (Nat.add_le_add le_rfl (ih hS)).trans
      (height_lower (h i (mem_insert_self _ _)) (prod_ne_zero_iff.mpr hS) u v)

variable {F : K[X][X]} {D : ℕ}

theorem height_coeff (hf : F ≠ 0) (D j : ℕ) (hj : j ≤ F.natDegree) :
    (F.coeff j).natDegree + j*D ≤ height F 1 D := by
  by_cases h : F.coeff j = 0
  · have hm : F.coeff F.natDegree ≠ 0 := by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hf
    apply le_trans _ (Finset.le_sup (f := fun i => 1*(F.coeff i).natDegree+D*i)
      (mem_support_iff.mpr hm))
    rw [h,natDegree_zero,zero_add,Nat.mul_comm j]
    exact (Nat.mul_le_mul_left D hj).trans (Nat.le_add_left _ _)
  · simpa only [height, one_mul, Nat.mul_comm D j] using
      (Finset.le_sup (f := fun i => 1*(F.coeff i).natDegree+D*i) (mem_support_iff.mpr h) :
        1*(F.coeff j).natDegree+D*j ≤ height F 1 D)

noncomputable def excess (F : K[X][X]) (D : ℕ) : ℕ := height F 1 D - F.natDegree*D

theorem height_split (hf : F ≠ 0) (D : ℕ) :
    height F 1 D = F.natDegree*D + excess F D := by
  have h := height_coeff hf D F.natDegree le_rfl
  unfold excess
  omega

theorem height_degree_bound (hf : F ≠ 0) (D : ℕ) :
    DegreeBound F F.natDegree D (excess F D) 0 := by
  intro j hj
  simpa only [ite_self,add_zero,← height_split hf D] using height_coeff hf D j hj

/-- A budget on the original coefficient, with no factor budgets assumed. -/
theorem factor_budget {ι : Type*} (S : Finset ι) (G : ι → K[X][X])
    {L : K[X][X]} {P : K[X]} {H : ℕ}
    (hf : F ≠ 0) (he : F = C P * L * ∏ i ∈ S, G i)
    (hb : ∀ j ≤ F.natDegree, (F.coeff j).natDegree+j*D ≤ H) :
    P.natDegree + height L 1 D + D*(∑ i ∈ S, (G i).natDegree) +
      (∑ i ∈ S, excess (G i) D) ≤ H := by
  have hu : height F 1 D ≤ H := by
    apply Finset.sup_le
    intro j hj
    simpa only [one_mul,Nat.mul_comm D j] using hb j (le_natDegree_of_ne_zero (mem_support_iff.mp hj))
  rw [he] at hf hu
  have hcl := left_ne_zero_of_mul hf
  have hp := left_ne_zero_of_mul hcl
  have hl := right_ne_zero_of_mul hcl
  have hprod := right_ne_zero_of_mul hf
  have hg : ∀ i ∈ S, G i ≠ 0 := prod_ne_zero_iff.mp hprod
  have hP : P.natDegree ≤ height (C P) 1 D := by
    simpa using height_coeff hp D 0 (Nat.zero_le _)
  have hm := height_prod S G 1 D hg
  have hsum : ∑ i ∈ S, height (G i) 1 D =
      D*(∑ i ∈ S, (G i).natDegree) + ∑ i ∈ S, excess (G i) D := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [height_split (hg i hi),Nat.mul_comm (G i).natDegree]
  rw [hsum] at hm
  have h₁ := height_lower hp hl 1 D
  have h₂ := height_lower hcl hprod 1 D
  omega

#print axioms height_lower
#print axioms factor_budget
end ProximityGap.NewtonSylvester
