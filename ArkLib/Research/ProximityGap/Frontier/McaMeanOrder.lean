/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaGridDiscriminant
import ArkLib.Research.ProximityGap.Frontier.McaQuarticMean

/-! # The local order of the cleared quartic mean

In a split chart a positive order of the centered mean is an integer,
even though the four root orders may be fractional. This gives all
four clipped orders at once. No leading-coefficient unit is assumed.
-/

set_option autoImplicit false
namespace ProximityGap.McaMeanOrder
open Polynomial Finset McaRootPackets McaGridDiscriminant McaQuarticMean

variable {F E : Type*} [Field F] [Field E] {P : F[X][X]} {y z : F}

private theorem integral (c : Chart P y z E) {q : F[X]} (hq : q ≠ 0) :
    c.ν (c.φ q) = ((q.rootMultiplicity y : ℚ) : WithTop ℚ) := by
  rw [order_map _ hq y c.φ c.ν c.param c.units, WithTop.coe_natCast]

/-- Positive orders of fractions of global polynomials are at least one. -/
theorem one_of_positive (c : Chart P y z E) (u : E) (hu : 0 < c.ν u)
    (a b : F[X]) (ha : c.φ a ≠ 0) (h : u * c.φ a = c.φ b) :
    ((1 : ℚ) : WithTop ℚ) ≤ c.ν u := by
  by_cases h0 : u = 0
  · simp [h0]
  have hb : b ≠ 0 := ne_zero_of_map (h ▸ mul_ne_zero h0 ha : c.φ b ≠ 0)
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp (c.ν.ne_top_iff.mpr h0)
  have eq := congrArg c.ν h
  rw [c.ν.map_mul, integral c (ne_zero_of_map ha), integral c hb, ← hv,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at eq
  rw [← hv] at hu ⊢
  have hpos : 0 < v := WithTop.coe_pos.mp hu
  have hlt : a.rootMultiplicity y < b.rootMultiplicity y := by
    exact_mod_cast (show (a.rootMultiplicity y : ℚ) < b.rootMultiplicity y by linarith)
  have hle : (a.rootMultiplicity y : ℚ) + 1 ≤ b.rootMultiplicity y := by exact_mod_cast hlt
  exact WithTop.coe_le_coe.mpr (by linarith)

private theorem leading (c : Chart P y z E) (hp : P.natDegree = 4) :
    c.φ (P.coeff 4) ≠ 0 := by
  apply c.ν.ne_top_iff.mp
  have h : P.coeff 4 ≠ 0 := by
    rw [← hp, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  rw [integral c h]
  exact WithTop.coe_ne_top

private theorem sum_roots (c : Chart P y z E) (hp : P.natDegree = 4) :
    c.φ (P.coeff 3) = c.φ (P.coeff 4) * (-((∑ i ∈ c.roots, i) + 4 * c.φ (C z))) := by
  have hl : P.leadingCoeff = P.coeff 4 := by rw [leadingCoeff, hp]
  have he : c.φ P.leadingCoeff ≠ 0 := hl ▸ leading c hp
  have hcard : c.roots.card = 4 := by
    have h := natDegree_map_of_leadingCoeff_ne_zero c.φ he
    rw [c.split, natDegree_C_mul he, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _),
      hp] at h
    simpa only [natDegree_X_sub_C, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] using h
  have h := prod_X_sub_C_coeff_card_pred c.roots (fun i => i + c.φ (C z))
    (by omega)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at h
  norm_num only at h
  rw [← coeff_map, c.split, coeff_C_mul, hl, h]

/-- Centered mean of four roots of positive order. -/
theorem mean_order (c : Chart P y z E) (hp : P.natDegree = 4)
    (h4 : (4 : E) ≠ 0) (hx : ∀ i ∈ c.roots, 0 < c.x i) :
    ((1 : ℚ) : WithTop ℚ) ≤
      c.ν (-c.φ (P.coeff 3) / (4 * c.φ (P.coeff 4)) - c.φ (C z)) := by
  let u := -c.φ (P.coeff 3) / (4 * c.φ (P.coeff 4)) - c.φ (C z)
  have ha := leading c hp
  have eq : u * 4 = ∑ i ∈ c.roots, i := by
    unfold u
    rw [sum_roots c hp]
    field_simp
    ring
  have hf : (4 : F) ≠ 0 := by
    intro h
    exact h4 (by simpa only [map_ofNat, map_zero] using congrArg (fun b : F => c.φ (C b)) h)
  have hn : c.ν 4 = 0 := by simpa only [map_ofNat] using c.units (C 4) (by simpa using hf)
  have hu : 0 < c.ν (u * 4) := by
    rw [eq]
    exact c.ν.map_lt_sum' (by simp) fun i hi =>
      lt_of_lt_of_le (WithTop.coe_pos.mpr (hx i hi)) (c.lower i hi (hx i hi))
  rw [c.ν.map_mul, hn, add_zero] at hu
  refine one_of_positive c u hu (4 * P.coeff 4)
    (-P.coeff 3 - C z * (4 * P.coeff 4))
    (by simpa only [map_mul, map_ofNat] using mul_ne_zero h4 ha) ?_
  simp only [u, map_sub, map_mul, map_neg, map_ofNat, sub_mul,
    div_mul_cancel₀ _ (mul_ne_zero h4 ha)]

private theorem prod_lower (s : Finset E) (ν : AddValuation E (WithTop ℚ)) (r : E → E)
    (x : E → ℚ) (h : ∀ i ∈ s, (x i : WithTop ℚ) ≤ ν (r i)) :
    ((∑ i ∈ s, x i : ℚ) : WithTop ℚ) ≤ ν (∏ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ν.map_mul, WithTop.coe_add]
    exact add_le_add (h _ (mem_insert_self _ _)) (ih fun j hj => h _ (mem_insert_of_mem hj))

/-- Sum all four clipped orders when the four centered roots have positive order. -/
theorem local_order (c : Chart P y z E) (hp : P.natDegree = 4)
    (h4 : (4 : E) ≠ 0) (hw : W P ≠ 0) (hx : ∀ i ∈ c.roots, 0 < c.x i)
    (hle : ∀ i ∈ c.roots, c.x i ≤ 1) :
    ∑ i ∈ c.roots, c.x i ≤ ((W P).rootMultiplicity y : ℚ) := by
  let a := c.φ (P.coeff 4)
  let m := -c.φ (P.coeff 3) / (4 * a)
  have ha : a ≠ 0 := leading c hp
  have hl : P.leadingCoeff = P.coeff 4 := by rw [leadingCoeff, hp]
  have he : c.φ (W P) = (4*a)^4 * ∏ i ∈ c.roots, (m - (i + c.φ (C z))) := by
    rw [eval_mean P hp c.φ h4 ha, c.split, hl, eval_mul, eval_C, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    change (4*a)^4 * (a * _) / a = _
    rw [mul_left_comm, mul_div_cancel_left₀ _ ha]
  have ha0 : 0 ≤ c.ν a := by
    unfold a
    rw [integral c (ne_zero_of_map ha)]
    exact WithTop.coe_nonneg.mpr (Nat.cast_nonneg _)
  have h40 : 0 ≤ c.ν 4 := by
    have h := c.ν.map_le_add (c.ν.map_le_add (le_of_eq c.ν.map_one.symm)
      (le_of_eq c.ν.map_one.symm)) (c.ν.map_le_add (le_of_eq c.ν.map_one.symm)
      (le_of_eq c.ν.map_one.symm))
    norm_num at h
    exact h
  apply WithTop.coe_le_coe.mp
  rw [← integral c hw, he, c.ν.map_mul, c.ν.map_pow, c.ν.map_mul]
  refine le_trans (prod_lower _ _ _ _ ?_)
    (le_add_of_nonneg_left (nsmul_nonneg (add_nonneg h40 ha0) _))
  intro i hi
  rw [add_comm i, ← sub_sub]
  refine le_trans (le_min ?_ (c.lower i hi (hx i hi))) (c.ν.map_sub _ _)
  exact (WithTop.coe_le_coe.mpr (hle i hi)).trans (mean_order c hp h4 hx)

open Classical in
/-- The local mean test is zero unless all four scores are positive. -/
noncomputable def score (c : Chart P y z E) : ℚ :=
  if ∀ i ∈ c.roots, 0 < c.x i then ∑ i ∈ c.roots, c.x i else 0

/-- Use both credits on the same quartic at all sites. No local
discriminant or mean order is required as a hypothesis. -/
theorem blend_grid [Infinite F] {D R : ℕ} (hp : P.natDegree = 4)
    (hw : McaLayerDiscriminant.Fits D (4 * D + R) P) (hn : W P ≠ 0)
    (h4 : (4 : E) ≠ 0) (sites : Finset F) (center : F → F)
    (hD : 2 * D ≤ sites.card) (L x : F → ℚ)
    (charts : ∀ y ∈ sites, ∃ c : Chart P y (center y) E,
      L y = c.pairs ∧ x y = score c ∧ ∀ i ∈ c.roots, c.x i ≤ 1) :
    ∑ y ∈ sites, blend D (L y) (x y) ≤ (sites.card : ℚ) * (4 * D + R) := by
  apply blend_sum hp hw sites L x hD
  · intro y hy
    obtain ⟨c, hL, -⟩ := charts y hy
    rw [hL]
    exact c.order (by omega)
  · intro y hy
    obtain ⟨c, -, hx, hle⟩ := charts y hy
    rw [hx, score]
    split
    · exact local_order c hp h4 hn (by assumption) hle
    · exact Nat.cast_nonneg _

#print axioms blend_grid
#print axioms one_of_positive
#print axioms mean_order
#print axioms local_order

end ProximityGap.McaMeanOrder
