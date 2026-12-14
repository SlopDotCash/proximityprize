/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing Newton hit-moment certificates

The projection and Newton-polygon arguments supply contact ceilings and
budgets. This file verifies the quadratic test, the truncation in the
content order, the accounting for shared height excesses, and the strict
second-moment conclusion. The arithmetic witnesses are supplied inputs.
-/

namespace ProximityGap.NewtonHitMoment

open Finset

variable {R ι J K : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The three tests on a quadratic with nonnegative leading coefficient. -/
def Valid (C B q : R) : Prop :=
  0 ≤ C ∧ 0 ≤ C + B + q ∧ (0 ≤ B ∨ B ≤ -2 * q ∨ B ^ 2 ≤ 4 * C * q)

/-- The endpoint and interior tests suffice without dividing by the leading coefficient. -/
theorem quadratic {C B q p : R} (hq : 0 ≤ q) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : Valid C B q) : 0 ≤ C + B * p + q * p ^ 2 := by
  obtain ⟨hc, he, h | h | h⟩ := hv
  · exact add_nonneg (add_nonneg hc (mul_nonneg h hp)) (mul_nonneg hq (sq_nonneg _))
  · linarith only [he, mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hp'),
      mul_nonneg hq (sq_nonneg (1 - p))]
  · rcases hq.eq_or_lt with hzero | hq'
    · rw [← hzero] at h ⊢
      have hb : B = 0 := by nlinarith [sq_nonneg B]
      simpa [hb] using hc
    · apply nonneg_of_mul_nonneg_right _ hq'
      linarith only [h, sq_nonneg (2 * q * p + B)]

/-- Indicator of contact below five in the separant budget. -/
def low (g : R) : R := if g < 5 then 1 else 0

/-- Test at a ceiling G for the truncated content order H. Beyond H the
ceiling may increase by at most the content increment, starting at G ≥ 5. -/
theorem site_bound {c M w l s q h H g G P V p : R}
    (hM : 0 ≤ M) (hw : 0 ≤ w) (hl : 0 ≤ l) (hq : 0 ≤ q)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hh : H ≤ h) (hg : g ≤ G + (h - H)) (ht : H < h → 5 ≤ G)
    (hv : Valid (c + (M + w) * H + P) (s + V + l * low G - M * G) q) :
    M * (g * p) ≤ c + s * p + q * p ^ 2 + l * (low g * p) +
      ((M + w) * h + (P + V * p)) := by
  have hlow : low G ≤ low g := by
    unfold low
    split
    · rename_i hG
      have heq : H = h := hh.eq_or_lt.resolve_right fun hlt => (not_lt.mpr (ht hlt)) hG
      simp [show g < 5 by linarith]
    · split <;> simp
  linarith only [quadratic hq hp hp' hv,
    mul_le_mul_of_nonneg_right hlow (mul_nonneg hl hp),
    mul_le_mul_of_nonneg_right hg (mul_nonneg hM hp),
    mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hw
      (mul_nonneg hM (sub_nonneg.mpr hp')))]

/-- A strict affine comparison over an agreement interval only needs its endpoints. -/
theorem endpoints {lo hi A M s T B : R} (hlo : lo ≤ A) (hhi : A ≤ hi)
    (hl : B + s * lo < M * (T + lo)) (hu : B + s * hi < M * (T + hi)) :
    B + s * A < M * (T + A) := by
  rcases le_total s M with h | h
  · linarith only [hl, mul_le_mul_of_nonneg_left hlo (sub_nonneg.mpr h)]
  · linarith only [hu, mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr h)]

/-- Each row of the budget matrix can represent an evaluation, discriminant
or resultant. Its entries are the coefficients of the shared height excesses. -/
theorem weighted_budget (sites : Finset ι) (rows : Finset J) (groups : Finset K)
    (cost : ι → J → R) (u base : J → R) (coeff : J → K → R)
    (excess mult : K → R) (h : ι → R) {L H : R}
    (hL : 0 ≤ L) (hu : ∀ j ∈ rows, 0 ≤ u j)
    (hex : ∀ k ∈ groups, 0 ≤ excess k)
    (hrow : ∀ j ∈ rows, (∑ i ∈ sites, cost i j) ≤
      base j + ∑ k ∈ groups, coeff j k * excess k)
    (hcol : ∀ k ∈ groups, (∑ j ∈ rows, u j * coeff j k) ≤ L * mult k)
    (hh : (∑ i ∈ sites, h i) + (∑ k ∈ groups, mult k * excess k) ≤ H) :
    (∑ i ∈ sites, (L * h i + ∑ j ∈ rows, u j * cost i j)) ≤
      L * H + ∑ j ∈ rows, u j * base j := by
  have h1 := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj) (hu j hj)
  have h2 := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hcol k hk) (hex k hk)
  simp only [mul_add, mul_sum, sum_add_distrib] at h1
  rw [sum_comm (s := rows) (t := groups)] at h1
  simp only [sum_mul, mul_assoc] at h2
  rw [sum_add_distrib, ← mul_sum, sum_comm (s := sites) (t := rows)]
  have h3 := mul_le_mul_of_nonneg_left hh hL
  rw [mul_add, mul_sum groups _ L] at h3
  linarith only [h1, h2, h3]

/-- A certificate valid at the two agreement endpoints forces a strict
second moment. In the quarter-rate application X is (23 − r − m)D,
T is (r + m − 1)D − U − 7, and B collects the fixed row costs.
The hypothesis hb is the conclusion of weighted_budget after splitting
the pair and hit-evaluation contributions. -/
theorem moment (sites : Finset ι) (p g h G H P V : ι → R)
    {A lo hi T X B e E U Q c M s q w l : R}
    (hM : 0 ≤ M) (hw : 0 ≤ w) (hl : 0 ≤ l) (hq : 0 ≤ q)
    (ha : (∑ i ∈ sites, p i) = A) (hlo : lo ≤ A) (hhi : A ≤ hi)
    (hp : ∀ i ∈ sites, 0 ≤ p i) (hp' : ∀ i ∈ sites, p i ≤ 1)
    (he : e ≤ E)
    (hh : ∀ i ∈ sites, H i ≤ h i)
    (hg : ∀ i ∈ sites, g i ≤ G i + (h i - H i))
    (ht : ∀ i ∈ sites, H i < h i → 5 ≤ G i)
    (hv : ∀ i ∈ sites, Valid (c + (M + w) * H i + P i)
      (s + V i + l * low (G i) - M * G i) q)
    (hb : (∑ i ∈ sites, ((M + w) * h i + (P i + V i * p i))) ≤
      (M + w) * (X + e) + B)
    (hc : T + A + X + e ≤ ∑ i ∈ sites, g i * p i)
    (hu : (∑ i ∈ sites, low (g i) * p i) ≤ U)
    (hleft : c * sites.card + q * (Q * sites.card) + w * (X + E) + l * U + B +
      s * lo < M * (T + lo))
    (hright : c * sites.card + q * (Q * sites.card) + w * (X + E) + l * U + B +
      s * hi < M * (T + hi)) :
    Q * sites.card < ∑ i ∈ sites, p i ^ 2 := by
  by_contra! hsmall
  have hs := sum_le_sum (s := sites) fun i hi' =>
    site_bound hM hw hl hq (hp i hi') (hp' i hi') (hh i hi') (hg i hi')
      (ht i hi') (hv i hi')
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ha] at hs hb
  linarith only [hs, hb, endpoints hlo hhi hleft hright,
    mul_le_mul_of_nonneg_left hc hM, mul_le_mul_of_nonneg_left hu hl,
    mul_le_mul_of_nonneg_left he hw, mul_le_mul_of_nonneg_left hsmall hq]

#print axioms quadratic
#print axioms site_bound
#print axioms endpoints
#print axioms weighted_budget
#print axioms moment

end ProximityGap.NewtonHitMoment
