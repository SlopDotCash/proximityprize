/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedSeparant
import ArkLib.Data.MvPolynomial.WeightedDegree.Products

/-! # Divisibility of each deficit generator from a proper section bound

It suffices to bound each proper cofactor section separately. A failure
of divisibility produces one cofactor containing the entire population.
The argument requires no comparison of different exceptional sets.
-/

set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

variable {F : Type*} [Field F]

private theorem lastContact (C : ℕ → Prop) (h : C 0) {n : ℕ} (hn : ¬ C n) :
    ∃ g, C g ∧ ¬ C (g+1) := by
  induction n with
  | zero => exact (hn h).elim
  | succ n ih =>
    by_cases hc : C n
    · exact ⟨n, hc, hn⟩
    · exact ih hc

/-- A regular specialization bounds the free contact at each individual hit. -/
theorem exactContact {H : DifferentialPolynomial F 4} {f : Polynomial F}
    {a z : F} {D : ℕ} (hd : f.natDegree ≤ D) (hit : f.eval a = z)
    (reg : differentialSpecialization (separant H 4) f ≠ 0) :
    ∃ g, SatisfiesLocalConstraints g a z H ∧ ¬ SatisfiesLocalConstraints (g+1) a z H := by
  classical
  let n := differentialWeightedDegree D H + 2
  refine lastContact (fun i => SatisfiesLocalConstraints i a z H) (n := n) ?_ ?_
  · rw [contact_iff, pow_zero]
    exact one_dvd _
  · intro hc
    have hp := regular_payment H f {a} id (fun _ => z) (fun _ => n) Function.injective_id hd
      (by simpa using hit) (by simpa using hc) reg
    simp only [sum_singleton, card_singleton, n] at hp
    omega

/-- Bound on the entire regular population, with hit sets chosen individually. -/
def Marked (H : DifferentialPolynomial F 4) (word : F → F) (sites : Finset F) (D A : ℕ)
    (f : Polynomial F) : Prop :=
  f.natDegree ≤ D ∧ differentialSpecialization (separant H 4) f ≠ 0 ∧
    ∃ I : Finset F, I ⊆ sites ∧ I.card = A ∧ ∀ a ∈ I, f.eval a = word a

/-- Exact order of a failed power, including the possibility of order zero. -/
private theorem peel {R : Type*} [CommMonoid R] {H P : R} {l : ℕ} (h : ¬ H^l ∣ P) :
    ∃ i < l, ∃ B, P = H^i * B ∧ ¬ H ∣ B := by
  induction l with
  | zero => exact (h (by simp)).elim
  | succ n ih =>
    by_cases hprev : H^n ∣ P
    · obtain ⟨B, rfl⟩ := hprev
      refine ⟨n, Nat.lt_succ_self n, B, rfl, ?_⟩
      rintro ⟨Q, rfl⟩
      exact h ⟨Q, by rw [pow_succ, mul_assoc]⟩
    · obtain ⟨i, hi, B, hB⟩ := ih hprev
      exact ⟨i, by omega, B, hB⟩

/-- If there are more trajectories than a proper section allows, all
source generators have the required power. The section estimate only
needs cofactors within the source degree and derivative weight caps. -/
theorem deficitDivides {H P : DifferentialPolynomial F 4}
    {D A m g u l v W : ℕ} {word : F → F} {sites : Finset F} {family : Finset (Polynomial F)}
    (hH : H ≠ 0) (spacing : A ≤ D - 4 + g)
    (hl : l * g < u + g)
    (reg : ∀ f ∈ family, Marked H word sites D A f)
    (escape : ∀ B : DifferentialPolynomial F 4, ¬ H ∣ B →
      weightedTotalDegree jetDegreeWeight B ≤ v → weightedTotalDegree orderWt B ≤ W →
      ∃ f ∈ family, differentialSpecialization B f ≠ 0)
    (hv : weightedTotalDegree jetDegreeWeight P ≤ v)
    (hw : weightedTotalDegree orderWt P ≤ W)
    (width : differentialWeightedDegree D P + u ≤ m * A)
    (hc : ∀ a ∈ sites,
      SatisfiesLocalConstraints m a (word a) P) :
    H ^ l ∣ P := by
  classical
  by_contra h
  have hp : P ≠ 0 := by
    intro he
    exact h (by rw [he]; exact dvd_zero _)
  obtain ⟨i, hi, B, rfl, hB⟩ := peel h
  have hne : B ≠ 0 := by
    intro he
    exact hB (by rw [he]; exact dvd_zero _)
  have hdiv : B ∣ H ^ i * B := dvd_mul_left _ _
  obtain ⟨f, hf, hfB⟩ := escape B hB
    ((weightedTotalDegree_le_of_dvd _ hdiv hp).trans hv)
    ((weightedTotalDegree_le_of_dvd _ hdiv hp).trans hw)
  obtain ⟨hd, hn, I, hsub, hI, hit⟩ := reg f hf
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
  have hb : ∑ a ∈ I, j a ≤ differentialWeightedDegree D H + g := by omega
  have hpay := Nat.mul_le_mul_left i hb
  rw [Nat.mul_add] at hpay
  have hshift := Nat.mul_le_mul_right g (show i+1 ≤ l from hi)
  rw [Nat.succ_mul] at hshift
  have hpow : differentialWeightedDegree D (H ^ i) = i * differentialWeightedDegree D H := by
    simpa [differentialWeightedDegree] using
      weightedTotalDegree_prod (differentialWeight D) (Finset.range i) (fun _ => H) (fun _ _ => hH)
  have hprod : differentialWeightedDegree D (H ^ i * B) =
      i * differentialWeightedDegree D H + differentialWeightedDegree D B := by
    rw [← hpow]
    exact weightedTotalDegree_mul _ _ _ (pow_ne_zero i hH) hne
  rw [hprod] at width
  apply hfB
  apply zero_on_word (G := H) (i := i) f I word (fun _ => m) j hit
    (fun a ha => (hj a ha).1) (fun a ha => (hj a ha).2)
    (fun a ha => hc a (hsub ha))
  intro _
  rw [sum_const, hI, smul_eq_mul, Nat.mul_comm A m]
  have hdB := natDegree_differentialSpecialization_le B f hd
  omega

#print axioms exactContact
#print axioms deficitDivides
end ProximityGap.FocusedGradeBudget
