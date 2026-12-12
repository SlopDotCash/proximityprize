/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTransverseLine
import Mathlib.Tactic.LinearCombination

/-! # Replacing bad challenges at a single evaluation point

Several affine message families can use the same new observation.
The replacement can avoid every old challenge at the same time.
We also give a deterministic averaging criterion for the cost of lost
observations. The construction of the families from a higher gap is external.
-/

set_option autoImplicit false
namespace ProximityGap.McaCompensation
open Finset Polynomial Code
open scoped NNReal ENNReal

variable {F I H : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A received pair avoiding a finite set of challenges and all pair collisions. -/
theorem chooseValues (W : Finset H) (L : Finset F) (P Q : H → F)
    (inj : Set.InjOn (fun i => (P i, Q i)) (W : Set H))
    (room : W.card + W.card * L.card + W.card * W.card < Fintype.card F) :
    ∃ a b : F, ∃ t : H → F, Set.InjOn t (W : Set H) ∧
      ∀ i ∈ W, t i ∉ L ∧ a + t i * b = P i + t i * Q i ∧ b ≠ Q i := by
  classical
  have hq : (W.image Q).card < (univ : Finset F).card := by
    rw [card_univ]
    exact lt_of_le_of_lt card_image_le (by omega)
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hq
  have neq (i : H) (hi : i ∈ W) : b ≠ Q i := by
    intro h
    exact hb (h.symm ▸ mem_image_of_mem Q hi)
  let intercept (i : H) (z : F) := P i + z * (Q i - b)
  let old := (W ×ˢ L).image (fun v => intercept v.1 v.2)
  let cross := (W ×ˢ W).image (fun v =>
    intercept v.1 ((P v.2 - P v.1) / (Q v.1 - Q v.2)))
  have hk : (old ∪ cross).card < (univ : Finset F).card := by
    have h₁ : old.card ≤ W.card * L.card :=
      card_image_le.trans (le_of_eq (card_product _ _))
    have h₂ : cross.card ≤ W.card * W.card :=
      card_image_le.trans (le_of_eq (card_product _ _))
    have h₃ := card_union_le old cross
    rw [card_univ]
    omega
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card hk
  let t (i : H) := (P i - a) / (b - Q i)
  have fit (i : H) (hi : i ∈ W) : a + t i * b = P i + t i * Q i := by
    have ht : t i * (b - Q i) = P i - a :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (neq i hi))
    linear_combination ht
  have iden (i : H) (hi : i ∈ W) : intercept i (t i) = a := by
    unfold intercept
    linear_combination -(fit i hi)
  refine ⟨a, b, t, ?_, fun i hi => ⟨?_, fit i hi, neq i hi⟩⟩
  · intro i hi j hj eq
    have fi := fit i hi
    have fj := fit j hj
    rw [← eq] at fj
    by_cases same : Q i = Q j
    · apply inj hi hj
      apply Prod.ext _ same
      rw [← same] at fj
      exact add_right_cancel (fi.symm.trans fj)
    · have ratio : (P j - P i) / (Q i - Q j) = t i := by
        apply (div_eq_iff (sub_ne_zero.mpr same)).2
        linear_combination fi - fj
      apply False.elim
      apply ha
      apply mem_union_right
      exact mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩,
        (congrArg (intercept i) ratio).trans (iden i hi)⟩
  · intro oldMem
    apply ha
    apply mem_union_left
    exact mem_image.mpr ⟨(i, t i), mem_product.mpr ⟨hi, oldMem⟩, iden i hi⟩

variable [Fintype I] [Nonempty I] [DecidableEq I]

/-- The old witnesses survive any replacement, and each new family only
needs a specified set of joint sites away from the replacement site. -/
theorem compensate (D : I ↪ F) (k : ℕ) (δ : ℝ≥0) (u v : I → F)
    (W : Finset H) (L : Finset F) (P Q : H → F[X]) (S : H → Finset I) (x : I)
    (hP : ∀ i ∈ W, (P i).natDegree < k) (hQ : ∀ i ∈ W, (Q i).natDegree < k)
    (outside : ∀ i ∈ W, x ∉ S i)
    (hk : ∀ i ∈ W, k ≤ (S i).card)
    (hs : ∀ i ∈ W, (1 - δ) * Fintype.card I ≤ (((S i).card + 1 : ℕ) : ℝ≥0))
    (hu : ∀ i ∈ W, ∀ j ∈ S i, u j = (P i).eval (D j))
    (hv : ∀ i ∈ W, ∀ j ∈ S i, v j = (Q i).eval (D j))
    (inj : Set.InjOn (fun i => ((P i).eval (D x), (Q i).eval (D x))) (W : Set H))
    (room : W.card + W.card * L.card + W.card * W.card < Fintype.card F)
    (keep : ∀ a b : F, ∀ t ∈ L, mcaEvent (F := F)
      (ReedSolomon.code D k : Set (I → F)) δ
      (Function.update u x a) (Function.update v x b) t) :
    ((L.card + W.card : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      epsMCA (F := F) (ReedSolomon.code D k : Set (I → F)) δ := by
  classical
  obtain ⟨a, b, t, tinj, hit⟩ := chooseValues W L
    (fun i => (P i).eval (D x)) (fun i => (Q i).eval (D x)) inj room
  have dis : Disjoint L (W.image t) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    exact (hit i hi).1 hz
  have hc : (L ∪ W.image t).card = L.card + W.card := by
    rw [card_union_of_disjoint dis, card_image_of_injOn tinj]
  rw [← hc]
  apply MCAWitnessSpread.epsMCA_ge_card_div_of_mcaEvent_set
    (ReedSolomon.code D k : Set (I → F)) δ ![Function.update u x a,
      Function.update v x b] (L ∪ W.image t)
  intro z hz
  rcases mem_union.mp hz with hz | hz
  · exact keep a b z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
  apply McaTransverseLine.event D (P i) (Q i) (Function.update u x a)
    (Function.update v x b) δ (hP i hi) (hQ i hi) (S i) (hk i hi) (hs i hi)
    _ _ x (outside i hi) (t i)
  · simpa using (hit i hi).2.1
  · simpa using (hit i hi).2.2
  · intro j hj
    have h : j ≠ x := fun eq => outside i hi (eq ▸ hj)
    simpa [Function.update_of_ne h] using hu i hi j hj
  · intro j hj
    have h : j ≠ x := fun eq => outside i hi (eq ▸ hj)
    simpa [Function.update_of_ne h] using hv i hi j hj

/-- In a finite population a strict average below the next integer
gives a sample losing no more than the number of new challenges. -/
theorem average {Ω : Type} (R : Finset Ω)
    (bad loss failed : Ω → ℕ) {d : ℕ}
    (bound : (∑ x ∈ R, bad x) + (∑ x ∈ R, loss x) +
      (∑ x ∈ R, failed x) < R.card * (d + 1)) :
    ∃ x ∈ R, bad x + loss x + failed x ≤ d := by
  by_contra! notGood
  have h : ∀ x ∈ R, d + 1 ≤ bad x + loss x + failed x := by
    intro x hx
    have t := notGood x hx
    omega
  have t := sum_le_sum h
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib] at t
  exact (not_le.mpr bound) t

/-- Two possible ways to use the same sample. Cost and mass use
a common positive scale. The first option preserves the observation.
The second changes it and pays for unusable new challenges. -/
theorem alternatives {d C mass a b e l f : ℕ}
    (small : a + e + l * C < mass)
    (large : b + e + (l + f) * (C + 1) < mass * (C + 1)) :
    a + e + l * d < mass ∨ b + e + (l + f) * d < mass * d := by
  by_cases h : d ≤ C
  · left
    have := Nat.mul_le_mul_left l h
    omega
  · right
    have lt : l + f < mass := by
      by_contra! bad
      have := Nat.mul_le_mul_right (C + 1) bad
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show C + 1 ≤ d by omega)
    rw [hk, mul_add, mul_add mass]
    have := Nat.mul_le_mul_right k lt.le
    omega

/-- The same field can accommodate the old labels and one new label
per old label. -/
theorem blsRoom {w l : ℕ}
    (hw : w ≤ 154095187621958656428822154526901524486)
    (hl : l ≤ 154095187621958656428822154526901524486) :
    w + w * l + w * w <
      52435875175126190479447740508185965837690552500527637822603658699938581184513 := by
  have a := Nat.mul_le_mul hw hl
  have b := Nat.mul_le_mul hw hw
  omega

#print axioms average
#print axioms alternatives
#print axioms blsRoom

#print axioms chooseValues
#print axioms compensate

end ProximityGap.McaCompensation
