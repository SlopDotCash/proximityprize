/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaLayerDiscriminant
import ArkLib.Research.ProximityGap.Frontier.McaPoleOrders

/-! # A grid estimate from the split products of actual layers

The splitting and valuation may depend on the layer and on the
site. The polynomial and its weight budget must be global.
Positive root scores require a valuation bound. A zero score is
allowed even for a root with a pole.
-/

set_option autoImplicit false
namespace ProximityGap.McaGridDiscriminant

open Finset Polynomial McaNestedDiscriminants McaRootPackets
open McaLayerDiscriminant (Fits prod_degree)
open scoped Classical
noncomputable section
variable {F E G : Type*} [Field F] [Field E]

/-- Local algebraic data, without a discriminant inequality. Using a
set of translated roots expresses separability of the split layer. -/
structure Chart (P : F[X][X]) (y z : F) (E : Type*) [Field E] where
  φ : F[X] →+* E
  ν : AddValuation E (WithTop ℚ)
  param : ν (φ (X - C y)) = ((1 : ℚ) : WithTop ℚ)
  units : ∀ q : F[X], q.eval y ≠ 0 → ν (φ q) = 0
  roots : Finset E
  split : P.map φ = C (φ P.leadingCoeff) * ∏ a ∈ roots, (X - C (a + φ (C z)))
  x : E → ℚ
  lower : ∀ a ∈ roots, 0 < x a → (x a : WithTop ℚ) ≤ ν a

variable {P : F[X][X]} {y z : F}

/-- Every mapped nonzero polynomial has finite order. The determinant
identity then gives a nonzero discriminant because the roots are distinct. -/
theorem Chart.nonzero (c : Chart P y z E) (hd : 0 < P.natDegree) : P.discr ≠ 0 := by
  have hc : c.φ P.leadingCoeff ≠ 0 := by
    apply c.ν.ne_top_iff.mp
    rw [order_map _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)) y c.φ c.ν
      c.param c.units, ← WithTop.coe_natCast]
    exact WithTop.coe_ne_top
  have H := split_discr P hd c.φ hc c.roots (fun a => a + c.φ (C z)) c.split
  rw [signedDisc_eq] at H
  intro he
  rw [he, map_zero, mul_zero] at H
  apply (mul_ne_zero (pow_ne_zero _ hc) ?_) H
  refine prod_ne_zero_iff.mpr fun a _ => prod_ne_zero_iff.mpr fun b hb => ?_
  rw [add_sub_add_right_eq_sub]
  exact sub_ne_zero.mpr (mem_erase.mp hb).1.symm

def Chart.pairs (c : Chart P y z E) : ℚ := pairOrder c.roots c.x

theorem Chart.order [Infinite F] (c : Chart P y z E) (hd : 0 < P.natDegree) :
    c.pairs ≤ (P.discr.rootMultiplicity y : ℚ) :=
  McaPoleOrders.root_bound P (c.nonzero hd) hd y z c.φ c.ν c.param c.units
    c.roots id c.x c.lower c.split

/-- Combine local split data with the global degree of the product. -/
theorem layer_sum [Infinite F] (s : Finset G) (f : G → F[X][X]) (D : ℕ) (W : G → ℕ)
    (hf : ∀ a ∈ s, f a ≠ 0) (hw : ∀ a ∈ s, Fits D (W a) (f a))
    (hv : 2 ≤ ∑ a ∈ s, (f a).natDegree) (sites : Finset F) (center : F → F)
    (L : F → ℚ) (charts : ∀ y ∈ sites,
      ∃ c : Chart (∏ a ∈ s, f a) y (center y) E, L y ≤ c.pairs) :
    ∑ y ∈ sites, L y ≤ (((∑ a ∈ s, (f a).natDegree : ℕ) : ℚ) - 1) *
      (2 * (∑ a ∈ s, (W a : ℚ)) - ((∑ a ∈ s, (f a).natDegree : ℕ) : ℚ) * D) := by
  refine le_trans ?_ (prod_degree s f D W hf hw hv)
  have hd : 0 < (∏ a ∈ s, f a).natDegree := by rw [natDegree_prod s f hf]; omega
  calc
    _ ≤ ∑ y ∈ sites, ((∏ a ∈ s, f a).discr.rootMultiplicity y : ℚ) := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨c, hc⟩ := charts y hy
      exact hc.trans (c.order hd)
    _ ≤ _ := by
      exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := (∏ a ∈ s, f a).discr) sites)

/-- The complete nested grid credit. The chart witnesses can be provided
individually, without choices at unused sites or beyond the last layer. -/
theorem grid_credit [Infinite F] (s : Finset G) (m : G → ℕ) {h : ℕ} (sites : Finset F)
    (hm : ∀ a ∈ s, m a ≤ h) (D : ℕ) (f : G → F[X][X]) (W : G → ℕ)
    (hf : ∀ a ∈ s, f a ≠ 0) (hw : ∀ a ∈ s, Fits D (W a) (f a))
    (hv : ∀ i ∈ range h, 2 ≤ layerDegree s m (fun a => (f a).natDegree) i)
    (α : ℕ → ℚ) (center : F → F) (L : ℕ → F → ℚ)
    (hD : 2 * D ≤ sites.card) (hα : ∀ i ∈ range h, 0 ≤ α i)
    (hcal : ∀ i ∈ range h, 2 * α i *
      ((layerDegree s m (fun a => (f a).natDegree) i : ℚ) - 1) ≤ sites.card)
    (charts : ∀ i ∈ range h, ∀ y ∈ sites,
      ∃ c : Chart (∏ a ∈ layer s m i, f a) y (center y) E, L i y ≤ c.pairs)
    (j : ℕ) (c : F → ℚ) (δ Q : ℚ)
    (budget : j * (D : ℚ) + (∑ y ∈ sites, c y) +
      (∑ a ∈ s, (m a : ℚ) * W a) + Q ≤ δ) :
    (∑ y ∈ sites, (j * (D : ℚ) + (sites.card : ℚ) * c y +
      ∑ i ∈ range h, credit D (layerDegree s m (fun a => (f a).natDegree) i)
        (α i) (L i y))) ≤ sites.card * (δ - Q) := by
  refine site_credit s m sites hm D (fun a => (f a).natDegree) (fun a => W a)
    α L (by exact_mod_cast hD) ?_ hα hcal ?_ j c δ Q budget
  · intro a ha
    exact_mod_cast (hw a ha).leading (hf a ha)
  · intro i hi
    exact layer_sum (layer s m i) f D W (fun a ha => hf a (mem_filter.mp ha).1)
      (fun a ha => hw a (mem_filter.mp ha).1) (hv i hi) sites center (L i) (charts i hi)

#print axioms Chart.nonzero
#print axioms Chart.order
#print axioms grid_credit

end
end ProximityGap.McaGridDiscriminant
