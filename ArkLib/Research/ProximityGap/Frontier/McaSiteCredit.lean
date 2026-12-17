/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaSite
import ArkLib.Research.ProximityGap.Frontier.McaMeanOrder
import ArkLib.Research.ProximityGap.Frontier.SquarefreeCoordinateResultant

/-! # Grid credit from global squarefree polynomials

Both the nested discriminant and the quartic use actual clipped
orders in the same algebraic closure and a single valuation at
each site. The hypotheses only involve the original coefficients
and the numerical budgets. -/

set_option autoImplicit false
namespace ProximityGap.McaSiteCredit
open Finset Polynomial McaSite McaNestedDiscriminants
open McaLayerDiscriminant (Fits)
noncomputable section
variable {F : Type} [Field F] {G : Type*}

/-- A squarefree bivariate in low ordinate degree gives a separable layer. -/
theorem separable (P : F[X][X]) (hs : Squarefree P) (hd : 0 < P.natDegree)
    (hc : ∀ i : ℕ, 0 < i → i ≤ P.natDegree → (i : F) ≠ 0) :
    (P.map (algebraMap F[X] (RatFunc F))).Separable := by
  apply separable_of_discr P hd
  have hr := SquarefreeCoordinateResultant.squarefree_resultant_ne_zero P hs hd hc
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd)] at hr
  exact right_ne_zero_of_mul hr

open Classical in
/-- The clipped pair sum of the actual layer. Only separable layers are
used in the grid theorem. -/
def pairSum (P : F[X][X]) (y z : F) : ℚ :=
  if hs : (P.map (algebraMap F[X] (RatFunc F))).Separable then
    (chart P y z hs).pairs
  else 0

/-- Pair scores on every squarefree layer using just global factor data. -/
theorem nested [Infinite F] (s : Finset G) (m : G → ℕ) {h : ℕ} (sites : Finset F)
    (hm : ∀ a ∈ s, m a ≤ h) (D : ℕ) (f : G → F[X][X]) (W : G → ℕ)
    (hs : ∀ a ∈ s, Squarefree (f a))
    (hc : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsRelPrime (f a) (f b))
    (hw : ∀ a ∈ s, Fits D (W a) (f a))
    (hv : ∀ i ∈ range h, 2 ≤ layerDegree s m (fun a => (f a).natDegree) i)
    (hchar : ∀ n : ℕ, 0 < n → n ≤ ∑ a ∈ s, (f a).natDegree → (n : F) ≠ 0)
    (α : ℕ → ℚ) (center : F → F) (hD : 2 * D ≤ sites.card)
    (hα : ∀ i ∈ range h, 0 ≤ α i)
    (hcal : ∀ i ∈ range h, 2 * α i *
      ((layerDegree s m (fun a => (f a).natDegree) i : ℚ) - 1) ≤ sites.card)
    (j : ℕ) (c : F → ℚ) (δ Q : ℚ)
    (budget : j * (D : ℚ) + (∑ y ∈ sites, c y) +
      (∑ a ∈ s, (m a : ℚ) * W a) + Q ≤ δ) :
    (∑ y ∈ sites, (j * (D : ℚ) + (sites.card : ℚ) * c y +
      ∑ i ∈ range h, credit D (layerDegree s m (fun a => (f a).natDegree) i)
        (α i) (pairSum (∏ a ∈ layer s m i, f a) y (center y)))) ≤
      sites.card * (δ - Q) := by
  refine McaGridDiscriminant.grid_credit (E := Ω F) s m sites hm D f W
    (fun a ha => (hs a ha).ne_zero) hw hv α center
    (fun i y => pairSum (∏ a ∈ layer s m i, f a) y (center y)) hD hα hcal ?_
    j c δ Q budget
  intro i hi y _
  have he := natDegree_prod (layer s m i) f
    (fun a ha => (hs a (mem_filter.mp ha).1).ne_zero)
  have hsep := separable _ (squarefree_layer s m f hc hs i)
    (by rw [he]; exact lt_of_lt_of_le (by decide : 0 < 2) (hv i hi)) (by
      intro n hn hl
      rw [he] at hl
      exact hchar n hn (hl.trans (sum_le_sum_of_subset (filter_subset _ _))))
  exact ⟨chart _ y (center y) hsep, (dite_eq_left hsep).le⟩

theorem score_le (r : WithTop ℚ) : McaSite.score r ≤ 1 := by
  cases r with
  | top => exact le_rfl
  | coe r => exact max_le zero_le_one (min_le_right _ _)

/-- The combined quartic credit for an actual polynomial with no rational
root. Both scores now use the valuation constructed from the site. -/
theorem quartic [Infinite F] {D R : ℕ} (P : F[X][X]) (hp : P.natDegree = 4)
    (hs : Squarefree P) (hw : McaLayerDiscriminant.Fits D (4 * D + R) P)
    (hc : ∀ i : ℕ, 0 < i → i ≤ P.natDegree → (i : F) ≠ 0)
    (hr : ∀ r : RatFunc F, (P.map (algebraMap F[X] (RatFunc F))).eval r ≠ 0)
    (sites : Finset F) (center : F → F) (hD : 2 * D ≤ sites.card) :
    let sep := separable P hs (by omega) hc
    (∑ y ∈ sites, McaQuarticMean.blend D (pairSum P y (center y))
      (McaMeanOrder.score (chart P y (center y) sep))) ≤
        (sites.card : ℚ) * (4 * D + R) := by
  intro sep
  have hf : (4 : F) ≠ 0 := by simpa using hc 4 (by decide) hp.ge
  have hx : C (4 : F) ≠ 0 := C_ne_zero.mpr hf
  have h4 : (4 : RatFunc F) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F[X] (RatFunc F)) (RatFunc.algebraMap_injective F)).mpr hx
  have he : (4 : Ω F) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (coeffMap F (Ω F)) coeffMap_injective).mpr hx
  refine McaMeanOrder.blend_grid hp hw (McaQuarticMean.ne_zero P hp h4 hr) he sites center
    hD (fun y => pairSum P y (center y))
    (fun y => McaMeanOrder.score (chart P y (center y) sep)) ?_
  exact fun y _ => ⟨chart P y (center y) sep, dite_eq_left sep, rfl, fun _ _ => score_le _⟩

#print axioms quartic
#print axioms separable
#print axioms nested

end
end ProximityGap.McaSiteCredit
