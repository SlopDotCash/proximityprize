/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedReduction

/-! # The focused budget for an actual fourth-order factor

Use the maximum total jet degree among all terms of highest derivative
weight. This bounds every retained degree obtained by discarding part
of the ordinate degree of any highest-weight coefficient.
-/
set_option autoImplicit false
open Finset PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient TriangularContact ListTransferBudget

variable {F : Type} [Field F]

def topTerms (H : DifferentialPolynomial F 4) : Finset (JetVariable 4 →₀ ℕ) :=
  H.support.filter fun e => e.weight orderWt = weightedTotalDegree orderWt H

def topDegree (H : DifferentialPolynomial F 4) : ℕ :=
  (topTerms H).sup (Finsupp.weight jetDegreeWeight)

theorem degree_le_top {H : DifferentialPolynomial F 4} {e : JetVariable 4 →₀ ℕ}
    (he : e ∈ H.support) (hw : e.weight orderWt = weightedTotalDegree orderWt H) :
    (extract e).total ≤ topDegree H := by
  rw [← total_eq]
  exact Finset.le_sup (f := Finsupp.weight jetDegreeWeight) (mem_filter.mpr ⟨he,hw⟩ :
    e ∈ topTerms H)

theorem topWitness {H : DifferentialPolynomial F 4} (hH : H ≠ 0) :
    ∃ i j a b : ℕ, weightedTotalDegree orderWt H = i + 2*j + 3*a + 4*b ∧
      b ≤ weightedTotalDegree lastWt H ∧
      3 * topDegree H + 2 * (i+j+a+b) ≤ weightedTotalDegree (gradeWt t0.win) H := by
  obtain ⟨d,hd,hmax⟩ := Finset.exists_mem_eq_sup H.support
    (MvPolynomial.support_nonempty.mpr hH) (Finsupp.weight orderWt)
  have htop : (topTerms H).Nonempty := ⟨d, mem_filter.mpr ⟨hd,hmax.symm⟩⟩
  obtain ⟨e,he,hdegree⟩ := Finset.exists_mem_eq_sup (topTerms H) htop
    (Finsupp.weight jetDegreeWeight)
  change topDegree H = e.weight jetDegreeWeight at hdegree
  obtain ⟨hmem,hw⟩ := mem_filter.mp he
  have hb := le_weightedTotalDegree lastWt hmem
  have hg := le_weightedTotalDegree (gradeWt t0.win) hmem
  rw [grade_eq] at hg
  rw [last_eq] at hb
  rw [order_eq] at hw
  rw [hdegree,total_eq]
  exact ⟨(extract e).i,(extract e).j,(extract e).a,(extract e).r,hw.symm,hb,hg⟩

set_option maxRecDepth 10000 in
private theorem lastPositive :
    (LadderCeiling.cases.all fun c => decide (1 ≤ c.1)) = true := by decide +kernel

/-- The remaining inputs are the residual population split and triple,
the regular marked family, the two integer counts, proper section bounds
and the terminal estimates. All degree data are computed from H. -/
theorem factorBudget {p total : ℕ} {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hp : bls ≤ p) (paidBound : total ≤ paid + family.card)
    (hc : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
      weightedTotalDegree jetDegreeWeight H) ∈ LadderCeiling.cases)
    (hn : sites.card = 2^30)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722394512 f)
    (counts : ∀ t ∈ tests, Counts t)
    (proper : ∀ t ∈ tests, appliesTo t (weightedTotalDegree orderWt H)
        (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H) →
      SectionBound H family t)
    (terminal : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
        weightedTotalDegree jetDegreeWeight H) ∈ live →
      Grades (weightedTotalDegree orderWt H) (weightedTotalDegree jetDegreeWeight H)
        (weightedTotalDegree (gradeWt t0.win) H) (topDegree H) →
      family.card ≤ charge (weightedTotalDegree lastWt H) (weightedTotalDegree orderWt H)
        (weightedTotalDegree jetDegreeWeight H)) :
    total ≤ p / 2^128 := by
  have hq : 1 ≤ weightedTotalDegree lastWt H :=
    of_decide_eq_true (List.all_eq_true.mp lastPositive _ hc)
  have hH : H ≠ 0 := by
    intro he
    rw [he] at hq
    simp [weightedTotalDegree] at hq
  obtain ⟨i,j,a,b,hw,hb,hg⟩ := topWitness hH
  exact budget hp paidBound hc (directCofactors hH hq hn reg counts proper)
    hw hb hg terminal

#print axioms degree_le_top
#print axioms topWitness
#print axioms factorBudget
end ProximityGap.FocusedGradeBudget
