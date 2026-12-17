/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedLayer
import ArkLib.Research.ProximityGap.Frontier.FocusedGradeBudget
import ArkLib.Research.ProximityGap.Frontier.FocusedMass

/-! # Recovering the cofactor input of the focused grade budget

For each of the ten rows, the remaining hypotheses are the source
filtration lower bound, an explicit lattice count and a bound on proper
sections. No divisibility, shifted dimension or criticality hypothesis
is used. The population is unchanged between rows.
-/
set_option autoImplicit false
open Finset PolynomialDifferential MvPolynomial
noncomputable section
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

structure Support where
  m : ℕ
  W : ℕ
  v : ℕ
  c : ℕ
  C : ℕ
  a : ℕ
  b : ℕ

def Test.spec (t : Test) : Support :=
  if t.e = 22 then ⟨20000000,14822000,26910000,2778000,93720000,1,3⟩
  else if t.e = 18 then ⟨20000000,14816000,26910000,2776000,93812000,1,3⟩
  else if t.e = 12 then ⟨65000000,48092883,87461251,9004080,305604761,19,55⟩
  else if t.e = 8 then ⟨65000000,47901945,87461257,8973978,306226395,19,55⟩
  else ⟨480000,353662,645846,66060,2264404,1,3⟩

def Test.win (t : Test) : Window :=
  ⟨536870911,t.spec.v,t.spec.W,t.spec.c,3,2,t.spec.C,t.spec.m*722394512,gamma⟩

def Test.cell (t : Test) : Cell := ⟨t.d,t.w,1,3*t.d+t.e⟩

def layerCount (t : Test) (l : ℕ) : ℕ :=
  (rationalLayer t.win t.cell t.spec.a t.spec.b l).card

def accum (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, f (i+1)

private theorem accum_pos (f : ℕ → ℕ) {n : ℕ} (h : 0 < n) :
    accum f n = accum f (n-1) + f n := by
  cases n with
  | zero => omega
  | succ n => simp [accum, sum_range_succ]

variable {F K : Type*} [Field F] [Field K]

def sourceRank (φ : Polynomial F →+* K) (sites : Finset F) (word : F → F)
    (t : Test) (u : ℕ) : ℕ :=
  Module.finrank K (deficitSpace φ (generators t.win t.spec.m u sites word))

private theorem slopes : (tests.all fun t =>
    decide (t.spec.a * 536870911 ≤ t.spec.b * gamma)) = true := by decide +kernel

private theorem validCell {H : DifferentialPolynomial F 4} (hH : H ≠ 0)
    (hq : 1 ≤ weightedTotalDegree lastWt H) (t : Test)
    (ha : appliesTo t (weightedTotalDegree orderWt H)
      (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H)) :
    t.cell.Valid t.win H := by
  have hgrade : 3 * weightedTotalDegree jetDegreeWeight H ≤
      weightedTotalDegree (gradeWt t0.win) H := by
    obtain ⟨e, he, hmax⟩ := Finset.exists_mem_eq_sup H.support
      (MvPolynomial.support_nonempty.mpr hH) (Finsupp.weight jetDegreeWeight)
    change weightedTotalDegree jetDegreeWeight H = e.weight jetDegreeWeight at hmax
    apply le_trans _ (le_weightedTotalDegree (gradeWt t0.win) he)
    rw [hmax, total_eq, grade_eq]
    exact Nat.le_add_right _ _
  change t.d ≤ weightedTotalDegree jetDegreeWeight H ∧ t.w ≤ weightedTotalDegree orderWt H ∧
    1 ≤ weightedTotalDegree lastWt H ∧ 3*t.d+t.e ≤ weightedTotalDegree (gradeWt t0.win) H
  unfold appliesTo at ha
  omega

/-- This geometric input bounds a family contained in any one proper
cofactor section. It suffices even if different levels use different sections. -/
def SectionBound (H : DifferentialPolynomial F 4) (family : Finset (Polynomial F))
    (t : Test) : Prop :=
  ∀ B : DifferentialPolynomial F 4, ¬ H ∣ B →
    weightedTotalDegree jetDegreeWeight B ≤ t.spec.v →
    weightedTotalDegree orderWt B ≤ t.spec.W →
    (∀ f ∈ family, differentialSpecialization B f = 0) → family.card ≤ t.sectionCap

theorem cofactorsOfSections (φ : Polynomial F →+* K) {sites : Finset F} {word : F → F}
    {family : Finset (Polynomial F)} {H : DifferentialPolynomial F 4}
    (hH : H ≠ 0) (hq : 1 ≤ weightedTotalDegree lastWt H)
    (reg : ∀ f ∈ family, Marked H word sites 536870911 722394512 f)
    (inputs : ∀ t ∈ tests, appliesTo t (weightedTotalDegree orderWt H)
        (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree (gradeWt t0.win) H) →
      SectionBound H family t ∧ ∃ blocks : ℕ,
        t.surplus ≤ accum (sourceRank φ sites word t) (blocks * gamma) ∧
        accum (layerCount t) blocks ≤ t.mass) :
    Cofactors (weightedTotalDegree orderWt H) (weightedTotalDegree jetDegreeWeight H)
      (weightedTotalDegree (gradeWt t0.win) H) family.card := by
  intro t ht ha
  obtain ⟨bound, blocks, hv, hm⟩ := inputs t ht ha
  refine ⟨t.sectionCap, t.mass, le_rfl, le_rfl, ?_⟩
  intro big
  have escape : ∀ B : DifferentialPolynomial F 4, ¬ H ∣ B →
      weightedTotalDegree jetDegreeWeight B ≤ t.spec.v →
      weightedTotalDegree orderWt B ≤ t.spec.W →
      ∃ f ∈ family, differentialSpecialization B f ≠ 0 := by
    intro B hB h₁ h₂
    by_contra h
    refine Nat.not_le_of_lt big (bound B hB h₁ h₂ ?_)
    intro f hf
    exact Classical.byContradiction fun hne => h ⟨f, hf, hne⟩
  have hg : 0 < gamma := by decide
  have hs : t.spec.a * 536870911 ≤ t.spec.b * gamma :=
    of_decide_eq_true (List.all_eq_true.mp slopes t ht)
  refine massBound (V := accum (sourceRank φ sites word t)) (M := accum (layerCount t))
    hg (by simp [accum]) hv hm ?_
  intro u l hu _ hl
  have hp := (shift hu hg hl).1
  have hpoint : sourceRank φ sites word t u ≤ layerCount t l :=
    layerRank φ (r := t.win) (z := t.cell) (a := t.spec.a) (b := t.spec.b)
      (m := t.spec.m) (A := 722394512) (u := u) (l := l) hH
      (validCell hH hq t ha) (by change 4 < 536870911; decide) rfl hg hs
      (by change 722394512 ≤ 536870911 - 4 + gamma; decide) reg escape hu hl
  rw [accum_pos _ hu, accum_pos _ hp]
  omega

#print axioms cofactorsOfSections
end ProximityGap.FocusedGradeBudget
