/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TraceContact

/-! # The trace test directly from the specialized ordinate multiplicity

The missing sites are selected internally from the primitive coefficient.
The input contact inequality is the third local length inequality with
the actual root multiplicity instead of its upper bound by degree.
-/

set_option autoImplicit false

open Polynomial Finset

namespace ProximityGap.TraceCentre

variable {K : Type*} [Field K]

/-- A degree-at-most-nine specialization having a root of order nine is
a scalar multiple of that ninth power. -/
theorem multiplicity_dichotomy {R : K[X]} {y : K}
    (hne : R ≠ 0) (hd : R.natDegree ≤ 9) :
    R.rootMultiplicity y ≤ 8 ∨
      (R.rootMultiplicity y = 9 ∧ ∃ c : K, R = C c * (X - C y)^9) := by
  have h := pow_rootMultiplicity_dvd R y
  have hu := natDegree_le_of_dvd h hne
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hu
  by_cases hm : R.rootMultiplicity y ≤ 8
  · exact Or.inl hm
  have ht : R.rootMultiplicity y = 9 := by omega
  refine Or.inr ⟨ht, ?_⟩
  rw [ht] at h
  obtain ⟨Q, he⟩ := h
  rw [he] at hne hd
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
    natDegree_pow, natDegree_X_sub_C, mul_one] at hd
  have hQ := eq_C_of_natDegree_eq_zero (show Q.natDegree = 0 by omega)
  exact ⟨Q.coeff 0, by rw [he, ← hQ, mul_comm]⟩

/-- No independent classification of exceptional sites is required.
The local input uses the ordinate multiplicity of the specialized primitive
polynomial and the offset from the length-six contact inequality. -/
theorem second_moment_of_multiplicity {S I : Finset K}
    {P : K[X][X]} {f : K[X]} {y : K → K}
    {p : K → ℝ} {g h : K → ℕ} {F : ℕ} {E U : ℝ}
    (hn : S.card = 1073741824)
    (hsched : (I.card = 723236450 ∧ U = 4200000) ∨
      (I.card = 723235525 ∧ U = 5000000))
    (hI : I ⊆ S) (hf : f.natDegree ≤ 536870911)
    (h9 : (P.coeff 9).natDegree ≤ F) (h8 : (P.coeff 8).natDegree ≤ 536870911 + F)
    (hne : discrepancy P f ≠ 0) (hhit : ∀ a ∈ I, f.eval a = y a)
    (hP : P.natDegree ≤ 9) (hprim : ∀ a ∈ S, P.map (evalRingHom a) ≠ 0)
    (hp : ∀ a ∈ S, 0 ≤ p a ∧ p a ≤ 1)
    (hg : ∀ a ∈ S, g a + 9 ≤ ceiling (h a) +
      (P.map (evalRingHom a)).rootMultiplicity (y a))
    (hm : ∑ a ∈ S, p a = (I.card : ℝ))
    (hheight : (∑ a ∈ S, (h a : ℝ)) + F ≤ E) (hE : E ≤ 536870911 + 536000000)
    (htight : 14 * 536870911 + (I.card : ℝ) - 4 - U + E ≤ ∑ a ∈ S, p a * g a) :
    453960 / 1000000 * (S.card : ℝ) < ∑ a ∈ S, (p a)^2 := by
  classical
  let B := S.filter fun a => (P.map (evalRingHom a)).rootMultiplicity (y a) ≤ 8
  have sub : B ⊆ S := filter_subset _ _
  refine second_moment hn hsched sub hI hf h9 h8 hne hhit ?_ hp ?_ hm hheight hE htight
  · intro a ha hb
    rcases multiplicity_dichotomy (y := y a) (hprim a ha) (natDegree_map_le.trans hP)
      with hlow | hhigh
    · exact (hb (mem_filter.mpr ⟨ha, hlow⟩)).elim
    · exact hhigh.2
  · intro a ha
    have hlocal := hg a ha
    rcases multiplicity_dichotomy (y := y a) (hprim a ha) (natDegree_map_le.trans hP)
      with hlow | hhigh
    · split <;> omega
    · have htop := hhigh.1
      have hb : a ∉ B := fun hx => by
        have := (mem_filter.mp hx).2
        omega
      rw [ite_eq_right hb]
      omega

#print axioms multiplicity_dichotomy
#print axioms second_moment_of_multiplicity

end ProximityGap.TraceCentre
