/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedQuotient
import ArkLib.Research.ProximityGap.Frontier.FocusedEscape
import ArkLib.Research.ProximityGap.Frontier.FocusedHeight
import ArkLib.Research.ProximityGap.Frontier.GradedLoss

/-! # From regular solutions to the five rational support cuts -/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient TriangularContact

variable {F K : Type*} [Field F] [Field K]

def rationalLayer (r : Window) (z : Cell) (a b l : ℕ) : Finset Jet :=
  (TriangularContact.jets ⟨r.v,r.W,r.c,fun _ => r.v⟩).filter fun j =>
    j.total+l*z.d ≤ r.v ∧ j.wt+l*z.w ≤ r.W ∧ j.r+l*z.q ≤ r.c ∧
    r.α*j.total+r.β*j.pos+l*z.μ ≤ r.C ∧
    b*j.total+(b*z.d+a)*l ≤ b*(r.L+r.W+r.γ)/r.D

def generators (r : Window) (m u : ℕ) (sites : Finset F) (word : F → F) :
    Set (DifferentialPolynomial F 4) :=
  {P | weightedTotalDegree jetDegreeWeight P ≤ r.v ∧
       weightedTotalDegree orderWt P ≤ r.W ∧
       weightedTotalDegree lastWt P ≤ r.c ∧
       weightedTotalDegree (gradeWt r) P ≤ r.C ∧
       differentialWeightedDegree r.D P + u ≤ r.L ∧
       ∀ x ∈ sites, SatisfiesLocalConstraints m x (word x) P}

private def jetIndex (j : Jet) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![j.b,j.i,j.j,j.a,j.r]

private theorem jetIndex_extract (e : JetVariable 4 →₀ ℕ) :
    jetIndex (extract e) = e.some := by
  ext i
  fin_cases i <;> simp [jetIndex, extract]

/-- Each deficit rank is controlled by the number of jets in its shifted
box, using a potentially different escaping trajectory for each cofactor. -/
theorem layerRank (φ : Polynomial F →+* K)
    {r : Window} {z : Cell} {H : DifferentialPolynomial F 4}
    {family : Finset (Polynomial F)} {word : F → F} {sites : Finset F}
    {m A a b u l : ℕ}
    (hH : H ≠ 0) (hz : z.Valid r H) (hD : 4 < r.D)
    (hL : r.L = m * A) (hg : 0 < r.γ) (hs : a * r.D ≤ b * r.γ)
    (spacing : A ≤ r.D - 4 + r.γ)
    (reg : ∀ f ∈ family, Marked H word sites r.D A f)
    (escape : ∀ B : DifferentialPolynomial F 4, ¬ H ∣ B →
      weightedTotalDegree jetDegreeWeight B ≤ r.v → weightedTotalDegree orderWt B ≤ r.W →
      ∃ f ∈ family, differentialSpecialization B f ≠ 0)
    (hu : 0 < u) (hl : l = (u + r.γ - 1) / r.γ) :
    Module.finrank K (deficitSpace φ (generators r m u sites word)) ≤
      (rationalLayer r z a b l).card := by
  classical
  refine Nat.le_trans (quotientRank φ hH (l := l)
    (box := (rationalLayer r z a b l).image jetIndex) ?_ ?_) Finset.card_image_le
  · intro P hP
    obtain ⟨hv, hw, _, _, hd, hc⟩ := hP
    rw [hL] at hd
    exact deficitDivides hH spacing (shift hu hg hl).2.2 reg escape hv hw hd hc
  · intro P hP e cuts
    obtain ⟨hv, hw, hq, hc, hd, _⟩ := hP
    have drop (w : JetVariable 4 → ℕ) {k c : ℕ}
        (hk : k ≤ weightedTotalDegree w H) (hcap : weightedTotalDegree w P ≤ c) :
        e.weight w + l*k ≤ c := by
      rw [Nat.add_comm]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left l hk) _).trans ((cuts w).trans hcap)
    have ht := drop jetDegreeWeight hz.1 hv
    have ho := drop orderWt hz.2.1 hw
    have hj := drop lastWt hz.2.2.1 hq
    have hgrade := drop (gradeWt r) hz.2.2.2 hc
    rw [total_eq] at ht
    rw [order_eq] at ho
    rw [last_eq] at hj
    rw [grade_eq] at hgrade
    apply mem_image.mpr
    refine ⟨extract e, mem_filter.mpr ⟨mem_jets.mpr
      ⟨(Nat.le_add_right _ _).trans ht, (Nat.le_add_right _ _).trans ho,
        (Nat.le_add_right _ _).trans hj, ?_⟩, ht, ho, hj, hgrade, ?_⟩, jetIndex_extract e⟩
    · exact (Nat.le_add_left _ (extract e).b).trans ((Nat.le_add_right _ _).trans ht)
    · have hlow : z.d * r.D ≤ weightedTotalDegree (differentialWeight r.D) H +
          weightedTotalDegree orderWt H := by
        rw [Nat.mul_comm]
        exact (Nat.mul_le_mul_left r.D hz.1).trans (delta_lower r H hD hH)
      refine (height (B := r.L+r.W) (t := (extract e).total)
        (by omega) hu hg hl hs hlow ?_).2
      have horder := (cuts orderWt).trans hw
      rw [order_eq] at horder
      have hdisc := cuts (differentialWeight r.D)
      have hwidth := width_eq r hD e
      unfold differentialWeightedDegree at hd
      rw [Nat.mul_add]
      omega

#print axioms layerRank
end ProximityGap.FocusedGradeBudget
