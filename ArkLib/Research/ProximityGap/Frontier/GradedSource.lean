/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedLoss

/-! # Signed lower bound for the original graded source

The true count uses truncated widths. Summing the signed values instead
gives the three-moment lower bound used in the production comparison.
-/
set_option autoImplicit false
open Finset Module MvPolynomial PolynomialDifferential
noncomputable section
namespace ProximityGap.GradedQuotient
open TriangularContact

variable (r : Window) {K : Type*} [Field K] (G : DifferentialPolynomial K 4)

def sourceJets : Finset Jet :=
  jets (GradedCurvature.caps r.W r.v r.c r.C)

private def encode (p : Σ _ : Jet, ℕ) : JetVariable 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
  | none => p.2
  | some i => ![p.1.b,p.1.i,p.1.j,p.1.a,p.1.r] i

private theorem encode_extract (p : Σ _ : Jet, ℕ) : extract (encode p) = p.1 := by
  simp [extract,encode]

private theorem encode_param (p : Σ _ : Jet, ℕ) : encode p none = p.2 := by
  simp [encode]

private theorem encode_inj : Function.Injective encode := by
  rintro ⟨j,a⟩ ⟨j',a'⟩ h
  have h₁ := congrArg extract h
  have h₂ := congrArg (fun e : JetVariable 4 →₀ ℕ => e none) h
  simp only [encode_extract] at h₁
  simp only [encode_param] at h₂
  subst j'
  subst a'
  rfl

private def columns : Finset (Σ _ : Jet, ℕ) :=
  (sourceJets r).sigma fun j => range (r.L + j.wt - r.D*j.total)

private theorem column_mem (hD : 4 < r.D) (hC : 3*r.v ≤ r.C) (hα : r.α = 3) (hβ : r.β = 2)
    (p : Σ _ : Jet, ℕ) (hp : p ∈ columns r) : encode p ∈ exponents r G 0 0 := by
  obtain ⟨hj,ht⟩ := mem_sigma.mp hp
  have hfit : Fits (GradedCurvature.caps r.W r.v r.c r.C) p.1 := mem_jets.mp hj
  have hgrade := GradedCurvature.fits_grade hC hfit
  have hw := width_eq r hD (encode p)
  rw [encode_extract,encode_param] at hw
  have hι := mem_range.mp ht
  simp only [exponents, Set.mem_ofPred_eq,total_eq,order_eq,last_eq,grade_eq,zero_mul,
    add_zero,encode_extract,hα,hβ]
  refine ⟨hfit.1,hfit.2.1,hfit.2.2.1,?_,?_⟩
  · unfold Jet.total
    omega
  · omega

theorem positive_widths (hD : 4 < r.D) (hC : 3*r.v ≤ r.C)
    (hα : r.α = 3) (hβ : r.β = 2) :
    ∑ j ∈ sourceJets r, (r.L + j.wt - r.D*j.total) ≤ (exponents r G 0 0).ncard := by
  have h := Set.ncard_le_ncard_of_injOn (s := (↑(columns r) : Set _)) encode
    (column_mem r G hD hC hα hβ) encode_inj.injOn (exponents_finite r G hD 0 0)
  simpa only [Set.ncard_coe_finset, columns, card_sigma, card_range] using h

theorem signed_source (hD : 4 < r.D) (hC : 3*r.v ≤ r.C)
    (hα : r.α = 3) (hβ : r.β = 2) :
    r.L * (sourceJets r).card + (∑ j ∈ sourceJets r, j.wt) ≤
      finrank K (windowSpace r G 0 0) + r.D * (∑ j ∈ sourceJets r, j.total) := by
  have h := sum_le_sum (s := sourceJets r) fun j _ =>
    show r.L+j.wt ≤ (r.L+j.wt-r.D*j.total)+r.D*j.total by omega
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ r.L,← mul_sum] at h
  rw [window_rank]
  exact h.trans (Nat.add_le_add_right (positive_widths r G hD hC hα hβ) _)

#print axioms positive_widths
#print axioms signed_source
end ProximityGap.GradedQuotient
