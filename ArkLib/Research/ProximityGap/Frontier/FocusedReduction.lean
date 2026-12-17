/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.FocusedDirect

/-! # Focused tests reduced to proper sections and numerical counts -/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

open private slopes validCell from ArkLib.Research.ProximityGap.Frontier.FocusedCofactors

variable {F : Type} [Field F]

private theorem regularVanish {H B : DifferentialPolynomial F 4}
    {r : Window} {m i A : ℕ} {sites : Finset F} {word : F → F}
    (hL : r.L = m*A) (spacing : A ≤ r.D-4+r.γ)
    (hB : B ∈ windowSpace r H i 0)
    (hc : ∀ x ∈ sites, SatisfiesLocalConstraints m x (word x) (H^i*B))
    {f : Polynomial F} (hf : Marked H word sites r.D A f) :
    differentialSpecialization B f = 0 := by
  classical
  obtain ⟨hd, hn, I, hsub, hI, hit⟩ := hf
  have ex : ∀ a, ∃ j, a ∈ I →
      SatisfiesLocalConstraints j a (word a) H ∧ ¬ SatisfiesLocalConstraints (j+1) a (word a) H := by
    intro a
    by_cases ha : a ∈ I
    · obtain ⟨j, hj⟩ := exactContact hd (hit a ha) hn
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => (ha h').elim⟩
  choose j hj using ex
  have pay := regular_payment H f I id word j Function.injective_id hd hit
    (fun a ha => (hj a ha).1) hn
  rw [hI] at pay
  exact trajectory hB f I id word (fun _ => m) j Function.injective_id hd hit
    (fun a ha => (hj a ha).1) (fun a ha => (hj a ha).2)
    (fun a ha => hc a (hsub ha))
    (by rw [sum_const, hI, smul_eq_mul, hL, Nat.mul_comm A m]) (by omega)

private theorem capChecks : (tests.all fun t =>
    decide (3*t.spec.v ≤ t.spec.C)) = true := by decide +kernel

/-- The two remaining numerical hypotheses are inequalities over finite
sets containing only integer indices, independent of the field and grid. -/
def Counts (t : Test) : Prop :=
  sourceSurplus t.win t.spec.m (2^30) t.surplus ∧
  accum (layerCount t) (t.spec.c+1) ≤ t.mass

theorem directCap {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hH : H ≠ 0) (hq : 1 ≤ weightedTotalDegree lastWt H)
    (hn : sites.card = 2^30)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722394512 f)
    (counts : ∀ t ∈ tests, Counts t)
    (proper : ∀ t ∈ tests, appliesTo t (weightedTotalDegree orderWt H)
        (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H) →
      SectionBound H family t) :
    ∀ t ∈ tests, appliesTo t (weightedTotalDegree orderWt H)
      (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H) →
      family.card ≤ t.sectionCap := by
  intro t ht ha
  have hs : t.spec.a * 536870911 ≤ t.spec.b * gamma :=
    of_decide_eq_true (List.all_eq_true.mp slopes t ht)
  have hC : 3*t.spec.v ≤ t.spec.C :=
    of_decide_eq_true (List.all_eq_true.mp capChecks t ht)
  have hgood : t.sectionCap < ListTransferBudget.target ∧ gamma*t.mass < t.surplus :=
    of_decide_eq_true (List.all_eq_true.mp comparisons.1 t ht)
  obtain ⟨source, mass⟩ := counts t ht
  rw [← hn] at source
  have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left gamma mass) hgood.2
  obtain ⟨i,_,B,hB,hc,hnd⟩ := escapeOfCounts (r := t.win) (z := t.cell)
    (a := t.spec.a) (b := t.spec.b) sites word
    (by change 4 < 536870911; decide) hC rfl rfl hH (validCell hH hq t ha)
    (by change 0 < 1; decide) hs source small
  have hv : weightedTotalDegree jetDegreeWeight B ≤ t.spec.v := by
    apply Finset.sup_le_iff.mpr
    intro e he
    have h : e ∈ exponents t.win H i 0 := hB he
    exact (Nat.le_add_right _ _).trans h.1
  have hw : weightedTotalDegree orderWt B ≤ t.spec.W := by
    apply Finset.sup_le_iff.mpr
    intro e he
    have h : e ∈ exponents t.win H i 0 := hB he
    exact (Nat.le_add_right _ _).trans h.2.1
  have all : ∀ f ∈ family, differentialSpecialization B f = 0 := by
    intro f hf
    exact regularVanish (m := t.spec.m) (A := 722394512) rfl
      (by change 722394512 ≤ 536870911-4+gamma; decide) hB hc (reg f hf)
  exact proper t ht ha B hnd hv hw all

theorem directCofactors {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hH : H ≠ 0) (hq : 1 ≤ weightedTotalDegree lastWt H)
    (hn : sites.card = 2^30)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722394512 f)
    (counts : ∀ t ∈ tests, Counts t)
    (proper : ∀ t ∈ tests, appliesTo t (weightedTotalDegree orderWt H)
        (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H) →
      SectionBound H family t) :
    Cofactors (weightedTotalDegree orderWt H) (weightedTotalDegree jetDegreeWeight H)
      (weightedTotalDegree (gradeWt t0.win) H) family.card := by
  intro t ht ha
  have paid := directCap hH hq hn reg counts proper t ht ha
  exact ⟨family.card, t.mass, paid, le_rfl, fun h => (Nat.lt_irrefl _ h).elim⟩

#print axioms directCap
#print axioms directCofactors
end ProximityGap.FocusedGradeBudget
