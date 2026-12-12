/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.NewtonBudget
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! # Bivariate factorization with repetitions and primitive fibres

Factor in the original bivariate polynomial ring. Each positive
ordinate irreducible specializes to a nonzero polynomial on every
fibre. The last derivative does not vanish when its leading degree
survives in the field.
-/
set_option autoImplicit false
open Finset Polynomial
namespace ProximityGap.NewtonSylvester

variable {K : Type*} [Field K]

private theorem decompose (B : K[X][X]) :
    ∃ (P : K[X]) (m : ℕ) (F : ℕ → K[X][X]),
      B = C P * ∏ i ∈ range m, F i ∧
      ∀ i ∈ range m, Irreducible (F i) ∧ 0 < (F i).natDegree := by
  classical
  induction B using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨0,0,fun _ => 0,by simp⟩
  | unit f hf =>
    refine ⟨f.coeff 0,0,fun _ => 0,?_,by simp⟩
    simpa using eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hf)
  | mul B f _ hf ih =>
    obtain ⟨P,m,F,he,hi⟩ := ih
    by_cases hd : f.natDegree = 0
    · refine ⟨f.coeff 0 * P,m,F,?_,hi⟩
      rw [he,map_mul,← eq_C_of_natDegree_eq_zero hd,mul_assoc]
    let G := Function.update F m f
    have hg (i : ℕ) (hi : i ∈ range m) : G i = F i :=
      Function.update_of_ne (mem_range.mp hi).ne _ _
    refine ⟨P,m+1,G,?_,?_⟩
    · rw [he,prod_range_succ,prod_congr rfl hg,show G m = f by simp [G]]
      ring
    · intro i hi'
      rw [range_add_one,mem_insert] at hi'
      rcases hi' with rfl | hi'
      · simpa [G] using And.intro hf (Nat.pos_of_ne_zero hd)
      · rw [hg i hi']
        exact hi i hi'

theorem primitive_site {F : K[X][X]} (hi : Irreducible F) (hd : 0 < F.natDegree) (a : K) :
    F.map (evalRingHom a) ≠ 0 := by
  intro hz
  have hdvd : C (X-C a) ∣ F := by
    rw [C_dvd_iff_dvd_coeff]
    intro j
    have he := congrArg (fun f : K[X] => f.coeff j) hz
    simp only [coeff_map,coe_evalRingHom,coeff_zero] at he
    exact dvd_iff_isRoot.mpr he
  have hh := isPrimitive_iff_isUnit_of_C_dvd.mp (hi.isPrimitive hd.ne') _ hdvd
  have := natDegree_eq_zero_of_isUnit hh
  simp at this

theorem derivative_ok {F : K[X][X]} (hi : Irreducible F) (hd : 0 < F.natDegree)
    (hchar : (F.natDegree : K) ≠ 0) :
    F.derivative.natDegree = F.natDegree-1 ∧ resultant F F.derivative ≠ 0 := by
  have hn : F.derivative.coeff (F.natDegree-1) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel hd, ← Nat.cast_add_one, Nat.sub_add_cancel hd,
      coeff_natDegree]
    apply mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
    simpa only [map_natCast] using C_ne_zero.mpr hchar
  have hg : F.derivative ≠ 0 := by intro he; simp [he] at hn
  refine ⟨le_antisymm (natDegree_derivative_le F) (le_natDegree_of_ne_zero hn),?_⟩
  let L := FractionRing K[X]
  let φ := algebraMap K[X] L
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hp := hi.isPrimitive hd.ne'
  have hirr := (hp.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hi
  have hnd : ¬ F.map φ ∣ F.derivative.map φ := by
    intro h
    have hdiv := (hp.dvd_iff_fraction_map_dvd_fraction_map L).mpr h
    exact (not_le.mpr (natDegree_derivative_lt hd.ne')) (natDegree_le_of_dvd hdiv hg)
  have hc := (hirr.isCoprime_or_dvd _).resolve_right hnd
  have hr := Polynomial.resultant_ne_zero _ _ hc
  rw [natDegree_map_eq_of_injective hinj,natDegree_map_eq_of_injective hinj,
    resultant_map_map] at hr
  exact fun h => hr (by rw [h,map_zero])

theorem factor_groups {B : K[X][X]} (hb : B ≠ 0) :
    ∃ (P : K[X]) (R S : Finset ℕ) (F : ℕ → K[X][X]),
      B = C P * (∏ i ∈ R, F i) * ∏ i ∈ S, F i ∧
      (∀ i ∈ R, Irreducible (F i) ∧ (F i).natDegree = 1) ∧
      (∀ i ∈ S, Irreducible (F i) ∧ 2 ≤ (F i).natDegree) ∧
      (∑ i ∈ S, (F i).natDegree) + R.card = B.natDegree := by
  classical
  obtain ⟨P,m,F,he,hi⟩ := decompose B
  let R := (range m).filter fun i => (F i).natDegree = 1
  let S := (range m).filter fun i => ¬ (F i).natDegree = 1
  have hr (i : ℕ) (h : i ∈ R) : Irreducible (F i) ∧ (F i).natDegree = 1 :=
    ⟨(hi i (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have hs (i : ℕ) (h : i ∈ S) : Irreducible (F i) ∧ 2 ≤ (F i).natDegree := by
    obtain ⟨hm,hn⟩ := mem_filter.mp h
    obtain ⟨hf,hd⟩ := hi i hm
    exact ⟨hf,by omega⟩
  refine ⟨P,R,S,F,?_,hr,hs,?_⟩
  · rw [he,mul_assoc,prod_filter_mul_prod_filter_not]
  · rw [he] at hb ⊢
    rw [natDegree_mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb),natDegree_C,
      zero_add,natDegree_prod _ _ (fun i h => (hi i h).1.ne_zero),
      ← sum_filter_add_sum_filter_not (range m) (fun i => (F i).natDegree = 1)]
    have hu : ∑ i ∈ R, (F i).natDegree = R.card := by
      calc
        _ = ∑ _i ∈ R, 1 := sum_congr rfl (fun i h => (hr i h).2)
        _ = _ := by simp
    rw [hu,add_comm]

#print axioms factor_groups
#print axioms primitive_site
#print axioms derivative_ok
end ProximityGap.NewtonSylvester
