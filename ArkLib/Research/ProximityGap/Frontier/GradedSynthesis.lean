/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.QuotientRank
import ArkLib.Research.ProximityGap.Frontier.GradedWidths

/-! # From strict monomial columns to an escaped differential equation

The coefficient map into the polynomial ring is injective for any
distinct exponent labels. Its composite with local coordinates agrees
with the corresponding rows of the stacked matrix. This constructs
the simultaneous contact subspace and all division maps internally.
-/
set_option autoImplicit false
open Finset Module MvPolynomial PolynomialDifferential ReedSolomon ReedSolomon.HiddenDerivative
noncomputable section
namespace ProximityGap.GradedQuotient
open GradedCurvature

variable {K J ι : Type*} [Field K] [Fintype J]
    (m : ι → ℕ) (x y : ι → K) (es : J → JetVariable 4 →₀ ℕ)

def synthesize : (J → K) →ₗ[K] DifferentialPolynomial K 4 where
  toFun u := ∑ j, u j • monomial (es j) (1:K)
  map_add' u v := by simp only [Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' a u := by simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_smul,smul_eq_mul]

theorem read_synthesize (hi : Function.Injective es) (u : J → K) (j : J) :
    (synthesize es u).coeff (es j) = u j := by
  classical
  change (∑ k, u k • monomial (es k) (1:K)).coeff (es j) = _
  simp [MvPolynomial.coeff_monomial,hi.eq_iff]

theorem synthesize_injective (hi : Function.Injective es) :
    Function.Injective (synthesize (K := K) es) := by
  intro u v h
  funext j
  rw [← read_synthesize es hi u j,← read_synthesize es hi v j,h]

theorem coordinates_synthesize (u : J → K) (a : ι) (k : LowContactIndex 4 (m a)) :
    localConstraintCoordinatesAt (m a) (x a) (y a) (synthesize es u) k =
      (stack m x y es).mulVec u ⟨a,k⟩ := by
  change localConstraintCoordinatesAt (m a) (x a) (y a)
    (∑ j, u j • monomial (es j) (1:K)) k = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, stack,
    Matrix.mulVec, dotProduct, Matrix.of_apply]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

def allContacts : Submodule K (DifferentialPolynomial K 4) :=
  ⨅ a, LinearMap.ker (localConstraintCoordinatesAt (d := 4) (m a) (x a) (y a))

theorem allContacts_iff (Q : DifferentialPolynomial K 4) :
    Q ∈ allContacts m x y ↔ ∀ a, SatisfiesLocalConstraints (m a) (x a) (y a) Q := by
  simp only [allContacts, Submodule.mem_iInf, LinearMap.mem_ker,
    satisfiesLocalConstraints_iff_coordinates_eq_zero]

theorem synthesize_contacts (u : J → K) :
    synthesize es u ∈ allContacts m x y ↔ (stack m x y es).mulVec u = 0 := by
  rw [allContacts_iff]
  simp only [satisfiesLocalConstraints_iff_coordinates_eq_zero]
  constructor
  · intro h
    funext p
    rcases p with ⟨a,k⟩
    rw [← coordinates_synthesize m x y es u a k,h a]
    rfl
  · intro h a
    funext k
    rw [coordinates_synthesize m x y es u a k,h]
    rfl

variable (r : Window) (G : DifferentialPolynomial K 4)

theorem synthesize_mem (he : ∀ j, es j ∈ exponents r G 0 0) (u : J → K) :
    synthesize es u ∈ windowSpace r G 0 0 := by
  change ∑ j, u j • monomial (es j) (1:K) ∈ windowSpace r G 0 0
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ ((monomial_mem_restrictSupport K).mpr (Or.inl (he j)))

variable [Fintype ι]

theorem escape_of_matrix (hi : Function.Injective es) (he : ∀ j, es j ∈ exponents r G 0 0)
    (hD : 4 < r.D) (hg : G ≠ 0) (hl : 0 < weightedTotalDegree lastWt G)
    {R : ℝ} (h : (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (y i)
      (monomial (es j) (1:K)) k).rank : ℝ)) ≤ R)
    (hs : R + ((∑ i ∈ range (r.c+1), ((exponents r G (i+1) r.γ).ncard -
      (exponents r G (i+1) 0).ncard)) : ℕ) < (Fintype.card J : ℝ)) :
    ∃ i < r.c+1, ∃ Q ∈ windowSpace r G i 0,
      (∀ a, SatisfiesLocalConstraints (m a) (x a) (y a) (G^i*Q)) ∧ ¬ G ∣ Q := by
  let C := allContacts m x y
  have hf := window_finite r G hD 0 0
  have hf' : FiniteDimensional K (windowSpace r G 0 0 ⊓ C : Submodule K _) :=
    Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨i,hi',Q,hQ,hc,hnd⟩ := quotient_of_rank m x y es h G C
    (fun j => windowSpace r G j 0) (fun j => windowSpace r G (j+1) r.γ) (r.c+1)
    (fun _ _ => window_finite r G hD _ _) (fun _ _ => enlarge_window r G _)
    (fun j _ => divide_window r G hg j) (terminal_window r G hl)
    (synthesize es) (synthesize_injective es hi)
    (fun u hu => ⟨synthesize_mem es r G he u,(synthesize_contacts m x y es u).mpr hu⟩)
    (by simpa only [window_rank] using hs)
  exact ⟨i,hi',Q,hQ,(allContacts_iff m x y _).mp hc,hnd⟩

#print axioms escape_of_matrix
end ProximityGap.GradedQuotient
