/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.ExtendedReduction
import ArkLib.Research.ProximityGap.Frontier.FocusedFactorBudget

/-! # Extended budget from one regular factor

The grade bounds hold for every retained subdegree of every term of
full derivative weight. The terminal argument may choose the shortest
positive part and delete singleton ordinate factors afterwards.
-/
set_option autoImplicit false
open PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.ExtendedGradeBudget
open GradedQuotient TriangularContact ListTransferBudget
open FocusedGradeBudget (Marked topTerms t0)
open private lastPositive from ArkLib.Research.ProximityGap.Frontier.FocusedFactorBudget

variable {F : Type} [Field F]

def TermGrades (H : DifferentialPolynomial F 4) : Prop :=
  ∀ e ∈ topTerms H, ∀ retained ≤ (extract e).total,
    Grades (weightedTotalDegree lastWt H) (weightedTotalDegree orderWt H)
      (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H)
      retained (extract e).pos

private theorem rowInfo {q w d : ℕ} (hl : (q,w,d) ∈ live) :
    charge q w d ≤ FocusedGradeBudget.largest ∧ q ≤ 2 ∧ (w = 12 → d = 22) :=
  of_decide_eq_true (List.all_eq_true.mp census.2 (q,w,d) hl)

theorem termGrades {H : DifferentialPolynomial F 4}
    (hl : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
      weightedTotalDegree jetDegreeWeight H) ∈ live)
    (hf : ∀ c ∈ tests, ¬ Applies H c) : TermGrades H := by
  have hv := rowInfo hl
  intro e he retained hr
  obtain ⟨hmem, hw⟩ := Finset.mem_filter.mp he
  have hb := le_weightedTotalDegree lastWt hmem
  have hg := le_weightedTotalDegree (gradeWt t0.win) hmem
  rw [grade_eq] at hg
  rw [last_eq] at hb
  rw [order_eq] at hw
  refine grades (q := weightedTotalDegree lastWt H) (w := weightedTotalDegree orderWt H)
    (d := weightedTotalDegree jetDegreeWeight H) (mu := weightedTotalDegree (gradeWt t0.win) H)
    hf hv.2.1 hv.2.2 ?_ ?_
  · rw [← hw]
    unfold Jet.wt Jet.pos
    omega
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hr) _).trans hg

/-- No cumulative rank or cofactor witness hypothesis is required. -/
theorem factorBudget {p total : ℕ} {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hp : bls ≤ p) (paidBound : total ≤ paid + family.card)
    (hc : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
      weightedTotalDegree jetDegreeWeight H) ∈ LadderCeiling.cases)
    (hn : sites.card = 2^30)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722382500 f)
    (counts : ∀ c ∈ tests, Counts c)
    (proper : ∀ c ∈ tests, Applies H c → SectionBound H family c)
    (terminal : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
        weightedTotalDegree jetDegreeWeight H) ∈ live →
      TermGrades H → family.card ≤ charge (weightedTotalDegree lastWt H)
        (weightedTotalDegree orderWt H) (weightedTotalDegree jetDegreeWeight H)) :
    total ≤ p / 2^128 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2^128)).mpr
  rw [Nat.mul_comm]
  apply Nat.le_of_not_lt
  intro bad
  have big := survivors hp bad paidBound
  have hq : 1 ≤ weightedTotalDegree lastWt H :=
    of_decide_eq_true (List.all_eq_true.mp lastPositive _ hc)
  have hH : H ≠ 0 := by
    intro he
    rw [he] at hq
    simp [weightedTotalDegree] at hq
  have hf : ∀ c ∈ tests, ¬ Applies H c := by
    intro c ht ha
    have good : c.test.sectionCap < target ∧ gamma*c.test.mass < c.test.surplus :=
      of_decide_eq_true (List.all_eq_true.mp comparisons.1 c ht)
    exact Nat.not_le_of_lt good.1 (big.trans (directCap hH hq hn reg counts proper c ht ha))
  have hl := reduce (mu := weightedTotalDegree (gradeWt t0.win) H) hc hf
  have hv := rowInfo hl
  exact Nat.not_le_of_lt FocusedGradeBudget.census.2.2
    (big.trans ((terminal hl (termGrades hl hf)).trans hv.1))

#print axioms termGrades
#print axioms factorBudget
end ProximityGap.ExtendedGradeBudget
