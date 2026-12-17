/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Batteries.Tactic.OpenPrivate
import ArkLib.Research.ProximityGap.Frontier.ExtendedGradeBudget
import ArkLib.Research.ProximityGap.Frontier.FocusedReduction

/-! # Proper sections for the eleven extended tests at 722,382,500 hits

The two weight-eleven tests at degree 27 use the same source. The
quadratic one shifts the last exponent by two units per division.
-/
set_option autoImplicit false
open Finset PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.ExtendedGradeBudget
open GradedQuotient
open FocusedGradeBudget (Support Marked rationalLayer sourceSurplus escapeOfCounts t0)
open private validCell from ArkLib.Research.ProximityGap.Frontier.FocusedCofactors
open private regularVanish from ArkLib.Research.ProximityGap.Frontier.FocusedReduction

def Cut.spec (c : Cut) : Support :=
  if c.test.e = 19 then ⟨20000000,14816000,26910000,2776000,93812000,1,3⟩
  else if c.test.e = 15 then ⟨20000000,14798000,26910000,2772000,94032000,1,3⟩
  else if c.test.e = 14 then ⟨20000000,14744000,26910000,2760000,94160000,1,3⟩
  else if c.test.w ≤ 9 then ⟨20000000,14860000,26910000,2760000,94120000,1,3⟩
  else if c.test.w = 10 then ⟨20000000,14818000,26910000,2760000,94160000,1,3⟩
  else if c.test.w = 11 then ⟨26000000,19214000,34983000,3595800,122605600,1,3⟩
  else ⟨20000000,14734000,26910000,2760000,94278000,1,3⟩

def Cut.win (c : Cut) : Window :=
  ⟨536870911,c.spec.v,c.spec.W,c.spec.c,3,2,c.spec.C,c.spec.m*722382500,gamma⟩

def Cut.cell (c : Cut) : Cell := { c.test.cell with q := max 1 c.minimumLast }

theorem supportChecks : (tests.all fun c =>
    decide (3*c.spec.v ≤ c.spec.C ∧ c.spec.a = 1 ∧ c.spec.b = 3)) = true ∧
    cut8.cell.q = 1 ∧ cut10.cell.q = 2 := by decide +kernel

/-- The remaining source and shifted monomial inequalities for each cut. -/
def Counts (c : Cut) : Prop :=
  sourceSurplus c.win c.spec.m (2^30) c.test.surplus ∧
  (∑ i ∈ range (c.spec.c+1),
    (rationalLayer c.win c.cell c.spec.a c.spec.b (i+1)).card) ≤ c.test.mass

variable {F : Type} [Field F]

def SectionBound (H : DifferentialPolynomial F 4) (family : Finset (Polynomial F))
    (c : Cut) : Prop :=
  ∀ B : DifferentialPolynomial F 4, ¬ H ∣ B →
    weightedTotalDegree jetDegreeWeight B ≤ c.spec.v →
    weightedTotalDegree orderWt B ≤ c.spec.W →
    (∀ f ∈ family, differentialSpecialization B f = 0) → family.card ≤ c.test.sectionCap

def Applies (H : DifferentialPolynomial F 4) (c : Cut) : Prop :=
  relevant c (weightedTotalDegree lastWt H) (weightedTotalDegree orderWt H)
    (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H)

theorem directCap {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hH : H ≠ 0) (hq : 1 ≤ weightedTotalDegree lastWt H)
    (hn : sites.card = 2^30)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722382500 f)
    (counts : ∀ c ∈ tests, Counts c)
    (proper : ∀ c ∈ tests, Applies H c → SectionBound H family c) :
    ∀ c ∈ tests, Applies H c → family.card ≤ c.test.sectionCap := by
  intro c ht ha
  have base := validCell hH hq c.test ha.2
  have hz : c.cell.Valid c.win H :=
    ⟨base.1, base.2.1, max_le hq ha.1, base.2.2.2⟩
  have hc : 3*c.spec.v ≤ c.spec.C ∧ c.spec.a = 1 ∧ c.spec.b = 3 :=
    of_decide_eq_true (List.all_eq_true.mp supportChecks.1 c ht)
  have hs : c.spec.a * 536870911 ≤ c.spec.b * gamma := by
    rw [hc.2.1, hc.2.2, one_mul]
    exact comparisons.2.1
  have good : c.test.sectionCap < ListTransferBudget.target ∧ gamma*c.test.mass < c.test.surplus :=
    of_decide_eq_true (List.all_eq_true.mp comparisons.1 c ht)
  obtain ⟨source, mass⟩ := counts c ht
  rw [← hn] at source
  have small := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left gamma mass) good.2
  obtain ⟨i,_,B,hB,hcontact,hnd⟩ := escapeOfCounts (r := c.win) (z := c.cell)
    (a := c.spec.a) (b := c.spec.b) sites word
    (by change 4 < 536870911; decide) hc.1 rfl rfl hH hz
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 c.minimumLast)) hs source small
  apply proper c ht ha B hnd
  · apply Finset.sup_le_iff.mpr
    intro e he
    have h : e ∈ exponents c.win H i 0 := hB he
    exact (Nat.le_add_right _ _).trans h.1
  · apply Finset.sup_le_iff.mpr
    intro e he
    have h : e ∈ exponents c.win H i 0 := hB he
    exact (Nat.le_add_right _ _).trans h.2.1
  · intro f hf
    exact regularVanish (r := c.win) (m := c.spec.m) (A := 722382500) rfl
      (by change 722382500 ≤ 536870911-4+gamma; decide) hB hcontact (reg f hf)

#print axioms supportChecks
#print axioms directCap
end ProximityGap.ExtendedGradeBudget
