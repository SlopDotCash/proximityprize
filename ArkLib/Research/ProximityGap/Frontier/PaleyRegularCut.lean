/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Relative control of every subcut of an unweighted rectangle

Select the largest absolute sum divided by the area to the power 1-s.
The selected rectangle beats the original score, and every subrectangle
has an upper power bound and a two-sided centered bound.
-/

noncomputable section
namespace ProximityGap.PaleyRegularCut
open Finset
variable {I J : Type*}

/-- Area of a Cartesian product, in real arithmetic. -/
def area (U : Finset I) (V : Finset J) : ℝ := (U.card : ℝ) * V.card

/-- Sum on a rectangle. -/
def mass (K : I → J → ℝ) (U : Finset I) (V : Finset J) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ V, K i j

private theorem tangent {s A a D : ℝ} (hs : 0 < s) (ht : s < 1)
    (hA : 0 < A) (ha : 0 ≤ a) (hd : 0 ≤ D) :
    A * (D / A ^ (1-s) * a ^ (1-s)) ≤ D * ((1-s)*a + s*A) := by
  have h := Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.mpr ht.le) hs.le ha hA.le (by ring)
  rw [Real.rpow_sub hA, Real.rpow_one, div_div_eq_mul_div]
  calc
    _ = D * (a^(1-s) * A^s) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hd

private theorem balance {A a b c D x y z s : ℝ}
    (hA : 0 < A) (ha : 0 ≤ a) (hs : 0 < s)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : b+c+a=A) (hxyz : y+z+x=D)
    (hx : A * |x| ≤ |D| * ((1-s)*a+s*A))
    (hy : A * |y| ≤ |D| * ((1-s)*b+s*A))
    (hz : A * |z| ≤ |D| * ((1-s)*c+s*A)) :
    |A*x-a*D| ≤ 2*s*A * |D| := by
  have g : A * |y|+A * |z| ≤ |D| * ((1-s)*(A-a)+2*s*A) := by
    refine (add_le_add hy hz).trans_eq ?_
    rw [← mul_add]
    congr 1
    linear_combination (1-s)*hab
  have gx : A * |D-x| ≤ |D| * ((1-s)*(A-a)+2*s*A) := by
    rw [show D-x=y+z by linarith only [hxyz]]
    exact (mul_le_mul_of_nonneg_left (abs_add_le y z) hA.le).trans (by rwa [mul_add])
  have hsa := mul_nonneg (mul_nonneg hs.le ha) (abs_nonneg D)
  have hsub : a ≤ A := by linarith only [hb,hc,hab]
  have hdiff := mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hsub)) (abs_nonneg D)
  have hsp := mul_nonneg (mul_nonneg hs.le hA.le) (abs_nonneg D)
  have hx' := abs_le.mp (show |A*x| ≤ |D| * ((1-s)*a+s*A) by rw [abs_mul, abs_of_pos hA]; exact hx)
  have hg' := abs_le.mp (show |A*(D-x)| ≤ |D| * ((1-s)*(A-a)+2*s*A) by rw [abs_mul, abs_of_pos hA]; exact gx)
  rcases le_total 0 D with hD | hD
  · rw [abs_of_nonneg hD] at hx' hg' hsa hdiff hsp ⊢
    rw [abs_le]
    constructor <;> linarith only [hx'.2,hg'.2,hsa,hdiff,hsp]
  · rw [abs_of_nonpos hD] at hx' hg' hsa hdiff hsp ⊢
    rw [abs_le]
    constructor <;> linarith only [hx'.1,hg'.1,hsa,hdiff,hsp]

private theorem control (K : I → J → ℝ) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (U : Finset I) (V : Finset J) (hA : 0 < area U V)
    (h : ∀ X ⊆ U, ∀ Y ⊆ V, |mass K X Y| ≤
      |mass K U V| / area U V ^ (1-s) * area X Y ^ (1-s))
    (X : Finset I) (hX : X ⊆ U) (Y : Finset J) (hY : Y ⊆ V) :
    |area U V * mass K X Y - area X Y * mass K U V| ≤
      2*s*area U V * |mass K U V| := by
  classical
  have upper (R : Finset I) (hr : R ⊆ U) (C : Finset J) (hc : C ⊆ V) :
      area U V * |mass K R C| ≤ |mass K U V| * ((1-s)*area R C+s*area U V) :=
    (mul_le_mul_of_nonneg_left (h R hr C hc) hA.le).trans
      (tangent hs ht hA (by unfold area; positivity) (abs_nonneg _))
  refine balance hA (by unfold area; positivity) hs ?_ ?_ ?_ ?_ (upper X hX Y hY)
    (upper (U \ X) sdiff_subset V Subset.rfl) (upper X hX (V \ Y) sdiff_subset)
  · unfold area; positivity
  · unfold area; positivity
  · unfold area
    rw [card_sdiff_of_subset hX, card_sdiff_of_subset hY,
      Nat.cast_sub (card_le_card hX), Nat.cast_sub (card_le_card hY)]
    ring
  · unfold mass
    rw [add_assoc, ← sum_add_distrib]
    simp_rw [sum_sdiff hY]
    exact sum_sdiff hX

/-- A rectangle of at least the original penalized bias on which all cuts
obey both a power estimate and a relative error estimate. -/
theorem regular (K : I → J → ℝ) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (A : Finset I) (B : Finset J) (hA : 0 < area A B) (hK : 0 < |mass K A B|) :
    ∃ U ⊆ A, ∃ V ⊆ B, 0 < area U V ∧
      |mass K A B| / area A B ^ (1-s) ≤ |mass K U V| / area U V ^ (1-s) ∧
      ∀ X ⊆ U, ∀ Y ⊆ V,
        |mass K X Y| ≤ |mass K U V| / area U V ^ (1-s) * area X Y ^ (1-s) ∧
        |area U V * mass K X Y - area X Y * mass K U V| ≤
          2*s*area U V * |mass K U V| := by
  classical
  let R := A.powerset ×ˢ B.powerset
  let score (p : Finset I × Finset J) := |mass K p.1 p.2| / area p.1 p.2 ^ (1-s)
  have hR : (A,B) ∈ R := mem_product.mpr ⟨mem_powerset.mpr Subset.rfl,mem_powerset.mpr Subset.rfl⟩
  obtain ⟨⟨U,V⟩,hm,hbest⟩ := R.exists_max_image score ⟨_,hR⟩
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  have hU : U ⊆ A := mem_powerset.mp hu
  have hV : V ⊆ B := mem_powerset.mp hv
  have best (X : Finset I) (Y : Finset J) (h : (X,Y) ∈ R) :
      |mass K X Y| / area X Y ^ (1-s) ≤ |mass K U V| / area U V ^ (1-s) := by
    simpa only [score] using hbest (X,Y) h
  have hp := lt_of_lt_of_le
    (div_pos hK (Real.rpow_pos_of_pos hA (1-s))) (best A B hR)
  have harea : 0 < area U V := by
    by_contra! hn
    have hz := le_antisymm hn (show 0 ≤ area U V by unfold area; positivity)
    simp [hz,Real.zero_rpow (sub_pos.mpr ht).ne'] at hp
  have bound (X : Finset I) (hX : X ⊆ U) (Y : Finset J) (hY : Y ⊆ V) :
      |mass K X Y| ≤ |mass K U V| / area U V ^ (1-s) * area X Y ^ (1-s) := by
    by_cases hw : 0 < area X Y
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hw (1-s))).mp
        (best X Y (mem_product.mpr ⟨mem_powerset.mpr (hX.trans hU),
          mem_powerset.mpr (hY.trans hV)⟩))
    have hz : X = ∅ ∨ Y = ∅ := by
      have he := le_antisymm (not_lt.mp hw) (show 0 ≤ area X Y by unfold area; positivity)
      simpa [area] using he
    rcases hz with rfl | rfl <;> simp [area,mass,Real.zero_rpow (sub_pos.mpr ht).ne']
  exact ⟨U,hU,V,hV,harea,best A B hR,fun X hX Y hY =>
    ⟨bound X hX Y hY, control K s hs ht U V harea bound X hX Y hY⟩⟩

#print axioms regular

end ProximityGap.PaleyRegularCut
