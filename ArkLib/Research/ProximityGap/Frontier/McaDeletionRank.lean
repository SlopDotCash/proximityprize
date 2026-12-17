/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaPolarMaximum
import Mathlib.Tactic.FieldSimp
import Batteries.Tactic.OpenPrivate

/-! # Polar rank after deleting regular assignments

The savings on repeated fixed factors increase the left multiplier.
The moving part is estimated on the actual remaining mass. The last
bound uses a rational tangent with an independent upper limit on x.
-/

set_option autoImplicit false
noncomputable section

namespace ProximityGap.McaDeletionRank

open Finset McaPolarMoments McaPolarMaximum
open private amgm from ArkLib.Research.ProximityGap.Frontier.McaPolarMaximum

variable {ι : Type*} {G : Finset ι} {m : ι → ℕ} {y cost save : ι → ℝ}
variable {V x X z p β ℓ v τ τ₀ S t : ℝ} {L r : ℕ}

/-- A repeated factor contributes its saving at every copy. Use zero for
the saving outside the forced product. -/
theorem delete_fixed
    (hlevel : L * τ ≤ (∑ i ∈ G, (m i : ℝ) * cost i) + t)
    (hv : 0 ≤ v) (hbudget : ∑ i ∈ G, (m i : ℝ) * y i ≤ z - x)
    (hcost : ∀ i ∈ G, cost i + save i ≤ v * y i)
    (hpaid : ∀ i ∈ G, L * save i ≤ (m i : ℝ) * save i) :
    L * (τ + ∑ i ∈ G, save i) ≤ v * (z - x) + t := by
  have h : (∑ i ∈ G, (m i : ℝ) * cost i) + L * ∑ i ∈ G, save i ≤
      v * ∑ i ∈ G, (m i : ℝ) * y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [hpaid i hi, mul_le_mul_of_nonneg_left (hcost i hi) (Nat.cast_nonneg (m i))]
  linarith only [hlevel, h, mul_le_mul_of_nonneg_left hbudget hv]

/-- After subtracting the forced savings, decrease the left mass and
increase only the mass in the moving square. -/
theorem normalize {v₂ Δ : ℝ}
    (h : L * (τ + ∑ i ∈ G, save i) ≤ v * (z - x) + t)
    (hs : 0 < S) (hleft : S ≤ τ + ∑ i ∈ G, save i)
    (hτ : τ ≤ τ₀) (hΔ : 0 ≤ v₂ * Δ) (ht : t ^ 2 ≤ τ * (v₂ * Δ)) :
    (L : ℝ) ≤ v / S * (z - x) + √(v₂ * τ₀ / S ^ 2 * Δ) := by
  have hroot : t / S ≤ √(v₂ * τ₀ / S ^ 2 * Δ) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (sq_pos_of_pos hs)]
    linarith only [ht, mul_le_mul_of_nonneg_right hτ hΔ]
  refine le_trans ?_ (add_le_add_right hroot _)
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs]
  exact (mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg L)).trans h

/-- The rational expression in the level summation. -/
def cap (V ℓ β z X p : ℝ) (L : ℕ) : ℝ :=
  V * ((X * slope ℓ β p + 8 * p * (ℓ * z - L)) / 5) ^ 5 /
    (120 * β ^ 4 * (β - p ^ 2))

/-- An arbitrary tangent with nonnegative slope is enough. The trial
point need not be the exact maximizer and X may be smaller than z. -/
theorem rank_cap (hx : 0 < x) (hxX : x ≤ X) (hV : 0 < V) (hb : 0 < β)
    (hp : 0 ≤ p) (hpb : p ^ 2 < β) (hs : 0 ≤ slope ℓ β p)
    (hcost : 0 ≤ β * (x ^ 2 - moving r x V))
    (hL : (L : ℝ) ≤ ℓ * (z - x) + √(β * (x ^ 2 - moving r x V))) :
    (r : ℝ) ≤ cap V ℓ β z X p L := by
  obtain ⟨hq, hr⟩ := rank_of_level hx hV hb hcost hL
  let q := demand L ℓ z x
  have hq₀ : 0 ≤ q := le_max_left _ _
  have hq₂ : q ^ 2 ≤ β :=
    (pow_le_pow_left₀ hq₀ hq 2).trans_eq (Real.sq_sqrt hb.le)
  have hqx : ℓ * x - (ℓ * z - L) ≤ x * q := by
    have h : ℓ - (ℓ * z - L) / x ≤ q := le_max_right _ _
    have hn := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_div_cancel₀ _ hx.ne'] at hn
    linarith only [hn]
  let c := (X * slope ℓ β p + 8 * p * (ℓ * z - L)) / 5
  have hsum : x * (β - p ^ 2) + 4 * (x * (β - q ^ 2)) ≤ 5 * c := by
    have hh := mul_nonneg (sub_nonneg.mpr hxX) hs
    unfold c
    unfold slope at hh ⊢
    linarith only [hh, mul_nonneg hx.le (sq_nonneg (q - p)),
      mul_le_mul_of_nonneg_left hqx hp]
  have hb' : 0 < β - p ^ 2 := sub_pos.mpr hpb
  have hprod := amgm (mul_nonneg hx.le hb'.le)
    (mul_nonneg hx.le (sub_nonneg.mpr hq₂)) hsum
  refine hr.trans ?_
  change V * x ^ 5 * (1 - q ^ 2 / β) ^ 4 / 120 ≤
    V * c ^ 5 / (120 * β ^ 4 * (β - p ^ 2))
  field_simp
  linarith only [hprod]

end ProximityGap.McaDeletionRank
