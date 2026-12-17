/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.ProximityGap.InterleavingStabilityMCA
import ArkLib.Research.ProximityGap.Frontier.CommonProductWitness
import ArkLib.Research.ProximityGap.Frontier.SmoothListPackingRadius

/-! # From a list budget at dimension plus one to an MCA budget

The cost is the number of occupied products of the coordinates of
a circuit. On a smooth coset it is at most the block length.
-/

set_option autoImplicit false

namespace ProximityGap.ProductCircuitTransfer

open Code Finset ListInterpolationBoundary
open scoped NNReal ENNReal

variable {I F : Type} [Fintype I] [Field F] [Fintype F] [DecidableEq F] [DecidableEq I]
variable [Nonempty I] {k m B : ℕ}

/-- A budget at any positive interleaving width bounds the scalar list. -/
theorem scalar (D : I ↪ F) (hm : 0 < m) (δ : ℝ)
    (h : Lambda (words D k m) δ ≤ (B : ℕ∞)) :
    Lambda (ReedSolomon.code D k : Set (I → F)) δ ≤ (B : ℕ∞) :=
  le_trans (Lambda_le_of_injective_comp (C := (ReedSolomon.code D k : Set (I → F)))
    (D := words D k m) (e := fun (x : F) (_ : Fin m) => x)
    (fun _ _ he => congrFun he ⟨0, hm⟩) (fun _ hw _ => hw) δ) h

/-- Occupied products only. This also works on punctured subgroups. -/
theorem product_count (D : I ↪ F) (hne : ∀ i, D i ≠ 0)
    (hk : 0 < k) (hm : 0 < m)
    (h : Lambda (words D k m)
      (((Fintype.card I - (k + 1) : ℕ) : ℝ) / Fintype.card I) ≤ (B : ℕ∞)) :
    (Fintype.card I).choose (k+1) ≤
      ((univ.powersetCard (k+1)).image fun S : Finset I => ∏ i ∈ S, D i).card * B := by
  classical
  let P := (univ : Finset I).powersetCard (k + 1)
  let f : Finset I → F := fun S => ∏ i ∈ S, D i
  have hsize (y : F) : (P.filter fun S => f S = y).card ≤ B := by
    have low := CommonProductWitness.list_lower D hne (P.filter fun S => f S = y) hk
      (fun _ hS => (mem_powersetCard.mp (mem_filter.mp hS).1).2)
      (fun _ hS _ hT => (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm)
    exact_mod_cast low.trans (scalar D hm _ h)
  calc
    _ = P.card := by simp [P]
    _ = ∑ y ∈ P.image f, (P.filter fun S => f S = y).card :=
      (Finset.card_eq_sum_card_fiberwise (fun S hS => mem_image_of_mem f hS))
    _ ≤ ∑ _y ∈ P.image f, B := sum_le_sum fun y _ => hsize y
    _ = _ := by simp [P, f]

/-- A smooth coset gives a length factor even if its scale is outside the subgroup. -/
theorem smooth_count (D : I ↪ F) [ReedSolomon.Smooth D] (hk : 0 < k) (hm : 0 < m)
    (h : Lambda (words D k m)
      (((Fintype.card I - (k + 1) : ℕ) : ℝ) / Fintype.card I) ≤ (B : ℕ∞)) :
    (Fintype.card I).choose (k+1) ≤ Fintype.card I * B := by
  by_contra! bad
  have low := SmoothDeepMcaThreshold.smooth_list_lower D (a := 0) (L := B) hk (by simpa using bad)
  exact (not_lt_of_ge (scalar D hm _ h)) (by simpa using low)

/-- Charge distinct bad scalars by disjoint sets of detecting circuits. The
list and line widths can be chosen independently. -/
theorem transfer (D : I ↪ F) {p t : ℕ} (hw : 0 < t)
    (hc : (Fintype.card I).choose (k+1) ≤ p * B)
    (v : ℕ) [NeZero v] (δ : ℝ≥0) (ht : k < t)
    (hδ : ∀ S : Finset I, (1-δ) * (Fintype.card I : ℝ≥0) ≤ S.card → t ≤ S.card) :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin v)) δ ≤
      ((p * B / (t-1).choose k : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  rw [epsMCA_interleaved_eq]
  apply epsMCA_le_of_badCount_le
  intro u
  exact (Nat.le_div_iff_mul_le (Nat.choose_pos (show k ≤ t-1 by omega))).mpr
    ((CircuitDensity.mca_count_mul_le D k t δ (u 0) (u 1) hw hδ).trans hc)

/-- Same radius at and beyond the first agreement above dimension. -/
theorem smooth (D : I ↪ F) [ReedSolomon.Smooth D] (hk : 0 < k)
    (hm : 0 < m) (v : ℕ) [NeZero v] (δ : ℝ≥0)
    (hδ : ((Fintype.card I - (k+1) : ℕ) : ℝ) / Fintype.card I ≤ δ)
    (h : Lambda (words D k m) δ ≤ (B : ℕ∞)) :
    epsMCA (F := F) ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin v)) δ ≤
      ((Fintype.card I * B : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hc := smooth_count D hk hm ((Lambda_mono hδ).trans h)
  rw [epsMCA_interleaved_eq]
  apply epsMCA_le_of_badCount_le
  intro u
  exact (CircuitDensity.mca_count_le_choose D k δ (u 0) (u 1)).trans hc

#print axioms product_count
#print axioms smooth_count
#print axioms transfer
#print axioms smooth

end ProximityGap.ProductCircuitTransfer
