/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointGradeCount
import ArkLib.Research.ProximityGap.Frontier.TriangularThree

/-! # Product gains already counted by triangular elimination

The joint cap can improve the source/rank ratio by removing columns. On an
unchanged unrestricted source it gives exactly the old triangular gain.
The statement is uniform in all grades and all product lengths.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointTriangularComparison
open ThirdJointContactGain ThirdTaylorParent ThirdTaylorParentBand
open ThirdJointGradeCount Finset
noncomputable section

/-- Once the joint resource is redundant, all three new constraints are redundant. -/
theorem gain_saturated (s i j b q : ℕ) (h : b+i ≤ 2*q+1) :
    gain s i j b q = min (3*s) (min (3*b) (min (b+i+j) ((6*b+3*i)/4))) := by
  unfold gain
  omega

/-- The largest joint degree allowed by derivative weight is `W/2`. -/
theorem gain_eq_triangular (s i j l W K : ℕ)
    (hw : i+2*j+3*l ≤ W) (hk : W/2 ≤ K) :
    gain s i j (W-(i+2*j+3*l)) (K-(j+l)) =
      min (3*s) (TriangularThree.allowance W i j l) := by
  have h : W-(i+2*j+3*l)+i ≤ 2*(K-(j+l))+1 := by omega
  rw [gain_saturated _ _ _ _ _ h]
  simp only [TriangularThree.allowance]
  congr 3 <;> omega

/-- No product, however long, beats the old unrestricted triangular allowance. -/
theorem every_product_le_triangular {s i j l W K g : ℕ}
    (hw : i+2*j+3*l ≤ W) (h : Attains s i j (W-(i+2*j+3*l)) (K-(j+l)) g) :
    g ≤ min (3*s) (TriangularThree.allowance W i j l) := by
  have hh := optimal h
  simp only [gain, TriangularThree.allowance, Nat.sub_sub] at hh ⊢
  omega

/-- Exact comparison on the actual selected source, not a rectangular enlargement. -/
theorem count_eq_triangular_sum (m t W K : ℕ) (hk : W/2 ≤ K) :
    count m t W K = ∑ e ∈ band t 0 W (W/2),
      (m-e 0-min (3*e 0) (TriangularThree.allowance W (e 1) (e 2) (e 3))) := by
  have hb : band t 0 W K = band t 0 W (W/2) := by
    ext e
    simp only [mem_band]
    omega
  rw [count,hb]
  apply sum_congr rfl
  intro e he
  have hh := (mem_band _ _ _ _ _).mp he
  simp only [deficit,gain_eq_triangular _ _ _ _ _ _ hh.2.2.1 hk]

/-- Every tapered schedule has zero additional saving when its support is unchanged. -/
theorem profile_eq_triangular_sum (m V : ℕ) (W K : ℕ → ℕ)
    (hk : ∀ t ≤ V, W t/2 ≤ K t) :
    profile m V W K = ∑ t ∈ range (V+1), ∑ e ∈ band t 0 (W t) (W t/2),
      (m-e 0-min (3*e 0) (TriangularThree.allowance (W t) (e 1) (e 2) (e 3))) := by
  apply sum_congr rfl
  intro t ht
  exact count_eq_triangular_sum _ _ _ _ (hk t (by simpa using ht))

#print axioms gain_saturated
#print axioms gain_eq_triangular
#print axioms every_product_le_triangular
#print axioms count_eq_triangular_sum
#print axioms profile_eq_triangular_sum
end
end ProximityGap.ThirdJointTriangularComparison
