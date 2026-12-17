/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Ideal.Maps

/-!
# Annihilators from a tail recurrence

The scalar ring can be a ring of commuting differential operators, with the
coefficients of the jet polynomial in its module. A recurrence in rows above
a cutoff forces every maximal minor of those rows to annihilate the entire
span of the coefficients. This argument needs no division or rank assumption.
-/

namespace ProximityGap.JetAnnihilator

variable {S L ι : Type*} [CommRing S] [AddCommMonoid L] [Module S L]
  [Fintype ι] [DecidableEq ι]

/-- Applying the adjugate to a system of module-valued row relations. -/
theorem det_smul_eq_zero (A : Matrix ι ι S) (Q : ι → L)
    (hA : ∀ i, ∑ j, A i j • Q j = 0) (a : ι) :
    A.det • Q a = 0 := by
  calc
    A.det • Q a = ∑ j, (A.adjugate * A) a j • Q j := by
      rw [Matrix.adjugate_mul]
      simp [Matrix.one_apply, Matrix.smul_apply, ite_smul]
    _ = ∑ i, A.adjugate a i • (∑ j, A i j • Q j) := by
      simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hA]

/-- The selected rows may be in any order, and even repeat. -/
def rowMatrix (h : ℕ → ι → S) (b : ι → ℕ) : Matrix ι ι S :=
  Matrix.of fun i j => h (b i) j

/-- Ideal of all square row minors using rows strictly above the cutoff. -/
def minorIdeal (h : ℕ → ι → S) (l : ℕ) : Ideal S :=
  Ideal.span {x | ∃ b : ι → ℕ, (∀ i, l < b i) ∧ (rowMatrix h b).det = x}

variable {h : ℕ → ι → S} {l : ℕ} {Q : ι → L}

/-- Every tail minor annihilates each coefficient of the recurrence. -/
theorem minor_smul_eq_zero (hrec : ∀ n, l < n → ∑ j, h n j • Q j = 0)
    (b : ι → ℕ) (hb : ∀ i, l < b i) (a : ι) :
    (rowMatrix h b).det • Q a = 0 :=
  det_smul_eq_zero _ Q (fun i => hrec (b i) (hb i)) a

/-- The entire ideal annihilates every linear combination of the coefficients. -/
theorem minorIdeal_le_annihilator (hrec : ∀ n, l < n → ∑ j, h n j • Q j = 0) :
    minorIdeal h l ≤ (Submodule.span S (Set.range Q)).annihilator := by
  apply Ideal.span_le.mpr
  rintro _ ⟨b, hb, rfl⟩
  apply (Submodule.mem_annihilator_span _ _).mpr
  rintro ⟨_, a, rfl⟩
  exact minor_smul_eq_zero hrec b hb a

/-- In particular any polynomial in the minor ideal kills the chosen coefficient. -/
theorem smul_eq_zero_of_mem (hrec : ∀ n, l < n → ∑ j, h n j • Q j = 0)
    {x : S} (hx : x ∈ minorIdeal h l) (a : ι) : x • Q a = 0 :=
  Submodule.mem_annihilator.mp (minorIdeal_le_annihilator hrec hx) _
    (Submodule.subset_span (Set.mem_range_self a))

#print axioms det_smul_eq_zero
#print axioms minor_smul_eq_zero
#print axioms minorIdeal_le_annihilator
#print axioms smul_eq_zero_of_mem

end ProximityGap.JetAnnihilator
