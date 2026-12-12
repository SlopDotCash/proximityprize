/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single-set test for mixed cubic sums

For a cyclically invariant kernel vanishing on repeated labels, a bound on
every induced sum controls the mixed sum on two possibly overlapping sets.
The factor five comes from cubic interpolation inside the unit cube.
-/
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset
variable {I : Type*} (S : Finset I) (K : I → I → I → ℝ)

/-- Three row weights on the same set of labels. -/
def tr (a b c : I → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, K i j k * (a i * b j * c k)

/-- The diagonal cubic. Binary vectors test arbitrary induced sets. -/
def diag (a : I → ℝ) : ℝ := tr S K a a a

private theorem step [DecidableEq I]
    (hz : ∀ i j k, i=j ∨ j=k ∨ i=k → K i j k = 0)
    (x : I) (a : I → ℝ) :
    diag S K a = (1-a x)*diag S K (Function.update a x 0) +
      a x*diag S K (Function.update a x 1) := by
  unfold diag tr
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases h : i=j ∨ j=k ∨ i=k
  · simp [hz _ _ _ h]
  push Not at h
  obtain ⟨hij,hjk,hik⟩ := h
  by_cases hi : i=x
  · subst x
    simp only [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne hik.symm]
    ring
  by_cases hj : j=x
  · subst x
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hjk.symm]
    ring
  by_cases hk : k=x
  · subst x
    simp only [Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk]
    ring
  simp only [Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne hk]
  ring

/-- Rounding incurs no loss because each coordinate occurs at most once. -/
theorem cube (hz : ∀ i j k, i=j ∨ j=k ∨ i=k → K i j k = 0) (M : ℝ)
    (hm : ∀ a : I → ℝ, (∀ i ∈ S, a i = 0 ∨ a i = 1) → |diag S K a| ≤ M)
    (a : I → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) : |diag S K a| ≤ M := by
  classical
  suffices h : ∀ D ⊆ S, ∀ b : I → ℝ, (∀ i ∈ S, 0 ≤ b i ∧ b i ≤ 1) →
      (∀ i ∈ S, i ∉ D → b i = 0 ∨ b i = 1) → |diag S K b| ≤ M from
    h S Subset.rfl a ha (fun _ hi hn => False.elim (hn hi))
  intro D
  induction D using Finset.induction_on with
  | empty => exact fun _ b _ hb => hm b fun i hi => hb i hi (notMem_empty _)
  | @insert x D _ ih =>
    intro hD b hb hout
    have h := hb x (hD (mem_insert_self _ _))
    have aux (t : ℝ) (ht : t = 0 ∨ t = 1) : |diag S K (Function.update b x t)| ≤ M := by
      refine ih ((subset_insert _ _).trans hD) _ ?_ ?_
      · intro i hi
        by_cases e : i = x
        · subst i; rcases ht with rfl | rfl <;> simp
        · simpa only [Function.update_of_ne e] using hb i hi
      · intro i hi hn
        by_cases e : i = x
        · simpa [e] using ht
        · rw [Function.update_of_ne e]
          exact hout i hi (by simp [e,hn])
    rw [step S K hz x b]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2), abs_of_nonneg h.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left (aux 0 (Or.inl rfl)) (sub_nonneg.mpr h.2))
      (mul_le_mul_of_nonneg_left (aux 1 (Or.inr rfl)) h.1)).trans_eq (by ring)

private theorem rotate (hc : ∀ i j k, K i j k = K j k i) (a b c : I → ℝ) :
    tr S K a b c = tr S K b c a := by
  unfold tr
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [hc i j k]
  ring

private def mix (a b : I → ℝ) (i : I) : ℝ := (a i + 3*b i)/4

private theorem extract (hc : ∀ i j k, K i j k = K j k i) (a b : I → ℝ) :
    9*tr S K a b b = 24*diag S K (mix a b) - 8*diag S K (mix b a) -
      10*diag S K b + 3*diag S K a := by
  have e : 3 * (tr S K a b b + tr S K b b a + tr S K b a b) =
      24*diag S K (mix a b) - 8*diag S K (mix b a) -
        10*diag S K b + 3*diag S K a := by
    unfold diag tr
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold mix
    ring
  rw [← e, ← rotate S K hc b b a, ← rotate S K hc a b b]
  ring

/-- A factor of five suffices, with no disjointness hypothesis. -/
theorem single_set (hz : ∀ i j k, i=j ∨ j=k ∨ i=k → K i j k = 0)
    (hc : ∀ i j k, K i j k = K j k i) (M : ℝ)
    (hm : ∀ a : I → ℝ, (∀ i ∈ S, a i = 0 ∨ a i = 1) → |diag S K a| ≤ M)
    (a b : I → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1)
    (hb : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ 1) : |tr S K a b b| ≤ 5*M := by
  have H := cube S K hz M hm
  have h₁ := abs_le.mp (H a ha)
  have h₂ := abs_le.mp (H b hb)
  have h₃ := abs_le.mp (H (mix a b) (by
    intro i hi; unfold mix; constructor <;> linarith [ha i hi, hb i hi]))
  have h₄ := abs_le.mp (H (mix b a) (by
    intro i hi; unfold mix; constructor <;> linarith [ha i hi, hb i hi]))
  have e := extract S K hc a b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms single_set

end ProximityGap.PaleyInducedCubic
