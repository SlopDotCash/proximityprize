/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Sixteenth-rate list safety from a second jet interpolant (`sixteenth-list-quotient-jets.md`)

Standalone Mathlib-only formalization of the Popoviciu variance bound, Cauchy-Schwarz mean
contact-order bound (2), depth-11 binary-split slot counter, and exact `r = 2500` exclusion
certificates in `docs/research/proximity-gap/sixteenth-list-quotient-jets.md`:

1. **`popoviciu_variance_bound`:** if `∀ x ∈ S, 0 ≤ o x ∧ o x ≤ L` (`S.card = n > 0`), then
   `n⁻¹ ∑ (o x - ō)^2 ≤ L^2 / 4`.
2. **`mean_contact_order_bound`:** from `∑ p_x = n s`, `n⁻¹ ∑ (p_x - s)^2 ≤ σ^2`,
   `∑ p_x o_x ≤ t + D_g - d + 1` (with `t = n s`), and `0 ≤ o_x ≤ D_g / d + v`, deduce
   `ō ≤ 1 + (D_g - d + 1) / t + (D_g / d + v) / (2 s) * σ`.
3. **`slotsFast_eq_sum`:** proves the depth-11 binary-split `slotsFast` (for `cap < 2048`)
   equals the defining `Finset.sum` over `range (cap + 1)`.
4. **`sixteenth_quotient_jets_params`:** exact kernel-verified checks for `n = 2^30`,
   `d = n/16 - 1`, `t = n/4 - 225,000`, `n - t = 805,531,368`, primary surplus `674,073,128`
   (`r = 5, h = 2`), degree `19`, `σ = 409349 / 40000000`, and all four `r = 2500` surplus
   endpoints (`22,264,566,186,843`, `2,732,977,875,336,257`, `547,943,952,596,483`, and
   `691,774,511,456,737`), plus the Bézout bounds against `M0 = n - 1000`.

Note: Standalone inequalities and finite certificate checks only. They do not formalize
scalarization, the Vandermonde local-rank formula `C(r, h)`, the quotient embedding proof,
the concavity verification over interior weights, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ProximityGap.SixteenthListQuotientJets

open Finset
open scoped BigOperators

private lemma cauchy_cov_sq {α : Type*} (S : Finset α) (a b : α → ℝ) :
    (∑ x ∈ S, a x * b x) ^ 2 ≤ (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) := by
  have hnn : ∀ u : ℝ, 0 ≤ ∑ x ∈ S, (a x - u * b x) ^ 2 :=
    fun u => sum_nonneg fun _ _ => sq_nonneg _
  have hquad : ∀ u : ℝ,
      0 ≤ (∑ x ∈ S, a x ^ 2) - 2 * u * (∑ x ∈ S, a x * b x) +
        u ^ 2 * (∑ x ∈ S, b x ^ 2) := by
    intro u
    have hid : ∑ x ∈ S, (a x - u * b x) ^ 2 =
        (∑ x ∈ S, a x ^ 2) - 2 * u * (∑ x ∈ S, a x * b x) +
          u ^ 2 * (∑ x ∈ S, b x ^ 2) := by
      have : ∀ x ∈ S, (a x - u * b x) ^ 2 =
          a x ^ 2 - 2 * u * (a x * b x) + u ^ 2 * b x ^ 2 := fun _ _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
    linarith [hnn u]
  by_cases hB : ∑ x ∈ S, b x ^ 2 = 0
  · have hb0 : ∀ x ∈ S, b x = 0 := fun x hx =>
      sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hB x hx)
    have hab : ∑ x ∈ S, a x * b x = 0 := sum_eq_zero fun x hx => by rw [hb0 x hx, mul_zero]
    simp [hab, hB]
  · have hBpos : 0 < ∑ x ∈ S, b x ^ 2 :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hB)
    have hq := hquad ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2))
    have hmul := mul_le_mul_of_nonneg_right hq hBpos.le
    have hsimp : ((∑ x ∈ S, a x ^ 2) -
        2 * ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2)) * (∑ x ∈ S, a x * b x) +
        ((∑ x ∈ S, a x * b x) / (∑ x ∈ S, b x ^ 2)) ^ 2 * (∑ x ∈ S, b x ^ 2)) *
        (∑ x ∈ S, b x ^ 2) =
        (∑ x ∈ S, a x ^ 2) * (∑ x ∈ S, b x ^ 2) - (∑ x ∈ S, a x * b x) ^ 2 := by
      field_simp [hBpos.ne']; ring
    linarith

/-- Popoviciu's variance bound on `[0, L]`: `n⁻¹ ∑ (o x - ō)^2 ≤ L^2 / 4`. -/
theorem popoviciu_variance_bound {α : Type*}
    (S : Finset α) (o : α → ℝ) (n : ℕ) (L : ℝ)
    (hS : S.card = n) (hn : 0 < n)
    (ho : ∀ x ∈ S, 0 ≤ o x ∧ o x ≤ L) :
    let om : ℝ := (∑ x ∈ S, o x) / (n : ℝ)
    (∑ x ∈ S, (o x - om) ^ 2) / (n : ℝ) ≤ L ^ 2 / 4 := by
  dsimp only
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  set om : ℝ := (∑ x ∈ S, o x) / (n : ℝ)
  have hsum_o : ∑ x ∈ S, o x = (n : ℝ) * om := by
    dsimp only [om]; field_simp [hnpos.ne']
  have hvar_shift : ∑ x ∈ S, (o x - om) ^ 2 ≤ ∑ x ∈ S, (o x - L / 2) ^ 2 := by
    have hid : ∑ x ∈ S, (o x - L / 2) ^ 2 =
        (∑ x ∈ S, (o x - om) ^ 2) + (n : ℝ) * (om - L / 2) ^ 2 := by
      have hpt : ∀ x ∈ S, (o x - L / 2) ^ 2 =
          (o x - om) ^ 2 + 2 * (om - L / 2) * (o x - om) + (om - L / 2) ^ 2 := fun _ _ => by ring
      have hz : ∑ x ∈ S, (o x - om) = 0 := by
        rw [sum_sub_distrib, sum_const, hS, nsmul_eq_mul, hsum_o]; ring
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, ← mul_sum, hz, mul_zero,
          add_zero, sum_const, hS, nsmul_eq_mul]
    linarith [mul_nonneg hnpos.le (sq_nonneg (om - L / 2))]
  have hpt_bd : ∑ x ∈ S, (o x - L / 2) ^ 2 ≤ (n : ℝ) * (L ^ 2 / 4) := by
    calc ∑ x ∈ S, (o x - L / 2) ^ 2
        ≤ ∑ _x ∈ S, L ^ 2 / 4 := sum_le_sum fun x hx => by
            have ⟨h0, hL⟩ := ho x hx
            nlinarith
      _ = (n : ℝ) * (L ^ 2 / 4) := by rw [sum_const, hS, nsmul_eq_mul]
  rw [div_le_iff₀ hnpos]; linarith

/-- Mean contact-order bound (2) via Popoviciu variance and Cauchy-Schwarz. -/
theorem mean_contact_order_bound {α : Type*}
    (S : Finset α) (p o : α → ℝ) (n : ℕ) (s t σ L : ℝ)
    (hS : S.card = n) (hn : 0 < n) (hs : 0 < s) (hσ : 0 ≤ σ) (hL : 0 ≤ L)
    (ht : t = (n : ℝ) * s)
    (hmean_p : ∑ x ∈ S, p x = t)
    (hvar_p : (∑ x ∈ S, (p x - s) ^ 2) / (n : ℝ) ≤ σ ^ 2)
    (ho : ∀ x ∈ S, 0 ≤ o x ∧ o x ≤ L)
    (D_extra : ℝ)
    (hpo : ∑ x ∈ S, p x * o x ≤ t + D_extra) :
    (∑ x ∈ S, o x) / (n : ℝ) ≤ 1 + D_extra / t + L / (2 * s) * σ := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have htpos : 0 < t := by rw [ht]; exact mul_pos hnpos hs
  set om : ℝ := (∑ x ∈ S, o x) / (n : ℝ)
  have hsum_o : ∑ x ∈ S, o x = (n : ℝ) * om := by
    dsimp only [om]; field_simp [hnpos.ne']
  have hcov_id : ∑ x ∈ S, (p x - s) * (o x - om) = (∑ x ∈ S, p x * o x) - t * om := by
    have hpt : ∀ x ∈ S, (p x - s) * (o x - om) =
        p x * o x - om * p x - s * o x + s * om := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
        ← mul_sum, ← mul_sum, sum_const, hS, nsmul_eq_mul, hmean_p, hsum_o, ht]
    ring
  have hvo := popoviciu_variance_bound S o n L hS hn ho
  have hcs := cauchy_cov_sq S (fun x => p x - s) (fun x => o x - om)
  have hvp_m : ∑ x ∈ S, (p x - s) ^ 2 ≤ (n : ℝ) * σ ^ 2 :=
    (div_le_iff₀ hnpos).mp hvar_p |>.trans_eq (mul_comm _ _)
  have hvo_m : ∑ x ∈ S, (o x - om) ^ 2 ≤ (n : ℝ) * (L ^ 2 / 4) :=
    (div_le_iff₀ hnpos).mp hvo |>.trans_eq (mul_comm _ _)
  have hsq : (∑ x ∈ S, (p x - s) * (o x - om)) ^ 2 ≤ ((n : ℝ) * σ * (L / 2)) ^ 2 := by
    calc (∑ x ∈ S, (p x - s) * (o x - om)) ^ 2
        ≤ (∑ x ∈ S, (p x - s) ^ 2) * (∑ x ∈ S, (o x - om) ^ 2) := hcs
      _ ≤ ((n : ℝ) * σ ^ 2) * ((n : ℝ) * (L ^ 2 / 4)) :=
          mul_le_mul hvp_m hvo_m (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = ((n : ℝ) * σ * (L / 2)) ^ 2 := by ring
  have hneg : -((n : ℝ) * σ * (L / 2)) ≤ ∑ x ∈ S, (p x - s) * (o x - om) := by
    nlinarith [show 0 ≤ (n : ℝ) * σ * (L / 2) by positivity]
  have htom : t * om ≤ t + D_extra + (n : ℝ) * σ * (L / 2) := by linarith
  have hdiv : om ≤ (t + D_extra + (n : ℝ) * σ * (L / 2)) / t :=
    (le_div_iff₀ htpos).mpr (by linarith)
  have hrhs : (t + D_extra + (n : ℝ) * σ * (L / 2)) / t =
      1 + D_extra / t + L / (2 * s) * σ := by
    rw [ht]; field_simp [hnpos.ne', hs.ne']
  linarith

/-- Interpolation rank function matching `probe_sixteenth_list_adaptive_quotient.py`. -/
def interpRank (order cap : ℕ) : ℕ :=
  if order = 0 then 0 else
  let a := min (order / 2) cap
  let savings :=
    a * (order - 1) * cap - (order - 1 + 2 * cap) * a * (a - 1) / 2 +
      a * (a - 1) * (2 * a - 1) / 3
  (cap + 1) * order * (order + 1) / 2 - savings

/-- Single term of the interpolation slot count at derivative power `p`. -/
def slotTerm (w d p : ℕ) : ℕ :=
  if w ≤ (d - 1) * p then 0 else
    let room := w - (d - 1) * p
    let h := (room + d - 1) / d
    h * room - d * h * (h - 1) / 2

/-- Depth-11 binary-split sum of `slotTerm w d` over `[lo, lo + len)`. -/
def slotsTree (w d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 0
  | 0, lo, 1 => slotTerm w d lo
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | _ + 1, lo, 1 => slotTerm w d lo
  | f + 1, lo, n =>
    let half := n / 2
    slotsTree w d f lo half + slotsTree w d f (lo + half) (n - half)

/-- Fast slot count for derivative cap `cap < 2048`. -/
def slotsFast (w cap d : ℕ) : ℕ := slotsTree w d 11 0 (cap + 1)

private lemma slotsTree_eq_sum (w d : ℕ) : ∀ (f lo n : ℕ), n ≤ 2 ^ f →
    slotsTree w d f lo n = ∑ p ∈ Ico lo (lo + n), slotTerm w d p
  | 0, lo, n, hn => by
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · simp [slotsTree]
    · rw [slotsTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, sum_singleton]
  | _ + 1, _, 0, _ => by simp [slotsTree]
  | _ + 1, lo, 1, _ => by
    rw [slotsTree, show lo + 1 = lo.succ by omega, Nat.Ico_succ_singleton, sum_singleton]
  | f + 1, lo, n + 2, hn => by
    have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
    have ih1 := slotsTree_eq_sum w d f lo ((n + 2) / 2) (by omega)
    have ih2 := slotsTree_eq_sum w d f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) (by omega)
    have hunf : slotsTree w d (f + 1) lo (n + 2) =
        slotsTree w d f lo ((n + 2) / 2) +
        slotsTree w d f (lo + (n + 2) / 2) (n + 2 - (n + 2) / 2) := rfl
    rw [hunf, ih1, ih2, show lo + (n + 2) / 2 + (n + 2 - (n + 2) / 2) = lo + (n + 2) by omega]
    exact sum_Ico_consecutive _ (by omega) (by omega)

/-- Exact equivalence between `slotsFast` and the defining sum over `range (cap + 1)`. -/
theorem slotsFast_eq_sum (w cap d : ℕ) (hcap : cap < 2048) :
    slotsFast w cap d = ∑ p ∈ range (cap + 1), slotTerm w d p := by
  have h := slotsTree_eq_sum w d 11 0 (cap + 1) (by omega)
  simpa [slotsFast, Nat.Ico_zero_eq_range] using h

/-- Exact parameters and all four `r = 2500` surplus endpoints from
`sixteenth-list-quotient-jets.md`. -/
theorem sixteenth_quotient_jets_params :
    let n : ℕ := 2 ^ 30
    let d : ℕ := n / 16 - 1
    let t : ℕ := n / 4 - 225000
    let s : ℚ := (t : ℚ) / n
    let R : ℚ := (d : ℚ) / n
    let M0 : ℕ := n - 1000
    let sig : ℚ := 409349 / 40000000
    let deg : ℕ := (5 * t - 1) / (d - 1)
    let r : ℕ := 2500
    let surp := fun (v h w : ℕ) =>
      let U : ℚ := 1 + ((w - d + 1 : ℕ) : ℚ) / t + ((w : ℚ) / d + v) / (2 * s) * sig
      let rd : ℕ := interpRank r h - interpRank r (h - v)
      let J : ℕ := interpRank r (h - v) - interpRank (r - 1) (h - v)
      ((slotsFast (r * t) h d - slotsFast (r * t - w) (h - v) d : ℕ) : ℚ) -
        (n : ℚ) * ((rd : ℚ) + (J : ℚ) * U)
    n - t = 805531368 ∧
    deg = 19 ∧
    slotsFast (5 * t) 2 d - n * interpRank 5 2 = 674073128 ∧
    R - s ^ 2 + (s - R) / M0 ≤ sig ^ 2 ∧
    deg * ((r * t - 1) / (d - 1)) < M0 ∧
    (22264566186843 : ℚ) ≤ surp 1 1975 (9 * n / 16 - 15) ∧
    (2732977875336257 : ℚ) ≤ surp 1 1975 (5 * t - 1) ∧
    (547943952596483 : ℚ) ≤ surp 2 625 (2 * (d - 1)) ∧
    (691774511456737 : ℚ) ≤ surp 2 625 (5 * t - 1) := by
  have hp : slotsFast (5 * (2 ^ 30 / 4 - 225000)) 2 (2 ^ 30 / 16 - 1) =
      674073128 + 2 ^ 30 * interpRank 5 2 := by decide
  have hs1a : slotsFast (2500 * (2 ^ 30 / 4 - 225000)) 1975 (2 ^ 30 / 16 - 1) -
      slotsFast (2500 * (2 ^ 30 / 4 - 225000) - (9 * 2 ^ 30 / 16 - 15)) 1974 (2 ^ 30 / 16 - 1) =
      12893161501991732 := by decide
  have hs1b : slotsFast (2500 * (2 ^ 30 / 4 - 225000)) 1975 (2 ^ 30 / 16 - 1) -
      slotsFast (2500 * (2 ^ 30 / 4 - 225000) - (5 * (2 ^ 30 / 4 - 225000) - 1))
        1974 (2 ^ 30 / 16 - 1) =
      25980980823100357 := by decide
  have hs2a : slotsFast (2500 * (2 ^ 30 / 4 - 225000)) 625 (2 ^ 30 / 16 - 1) -
      slotsFast (2500 * (2 ^ 30 / 4 - 225000) - 2 * (2 ^ 30 / 16 - 1 - 1))
        623 (2 ^ 30 / 16 - 1) =
      6699641230501855 := by decide
  have hs2b : slotsFast (2500 * (2 ^ 30 / 4 - 225000)) 625 (2 ^ 30 / 16 - 1) -
      slotsFast (2500 * (2 ^ 30 / 4 - 225000) - (5 * (2 ^ 30 / 4 - 225000) - 1))
        623 (2 ^ 30 / 16 - 1) =
      13981496400846727 := by decide
  have hr1 : interpRank 2500 1975 - interpRank 2500 1974 = 1563750 := by decide
  have hj1 : interpRank 2500 1974 - interpRank 2499 1974 = 3250625 := by decide
  have hr2 : interpRank 2500 625 - interpRank 2500 623 = 3910001 := by decide
  have hj2 : interpRank 2500 623 - interpRank 2499 623 = 1365624 := by decide
  dsimp only
  rw [hp, hs1a, hs1b, hs2a, hs2b, hr1, hj1, hr2, hj2]
  norm_num

end ProximityGap.SixteenthListQuotientJets
