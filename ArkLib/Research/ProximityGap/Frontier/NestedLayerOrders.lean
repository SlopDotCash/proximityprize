/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Contact orders on nested squarefree layers

The input is a list of differences between second and first orders, one
per layer. Layers are nested, so these nonnegative integers decrease
weakly. A single loss of order at a site costs at most one fifth after
the two contact bounds are combined.
-/

namespace ProximityGap.NestedLayerOrders

open Finset

/-- Once the first r layers have been accounted for, any further
positive order would already have saturated the cap. -/
theorem truncate {y : ℕ → ℕ} (hy : Antitone y) (a : ℕ) {r t : ℕ} (hrt : r ≤ t) :
    min r (a + ∑ i ∈ range t, y i) = min r (a + ∑ i ∈ range r, y i) := by
  by_cases hz : y r = 0
  · have he : ∑ i ∈ range r, y i = ∑ i ∈ range t, y i := by
      refine sum_subset (range_mono hrt) ?_
      intro i _ hi
      have hir : r ≤ i := by simpa using hi
      exact Nat.eq_zero_of_le_zero ((hy hir).trans hz.le)
    rw [he]
  · have h (m : ℕ) (hm : r ≤ m) : r ≤ a + ∑ i ∈ range m, y i := by
      have hs : ∑ _i ∈ range r, (1 : ℕ) ≤ ∑ i ∈ range r, y i := by
        refine sum_le_sum fun i hi => ?_
        exact (Nat.one_le_iff_ne_zero.mpr hz).trans (hy (mem_range.mp hi).le)
      have hu : ∑ i ∈ range r, y i ≤ ∑ i ∈ range m, y i :=
        sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun _ _ _ => Nat.zero_le _)
      simpa using hs.trans (hu.trans (Nat.le_add_left _ a))
    rw [min_eq_left (h t hrt), min_eq_left (h r le_rfl)]

/-- Price assigned to the weighted order at one site. -/
noncomputable def price (p : ℝ) := min (p / 4) (1 - p)

theorem price_le (p : ℝ) : price p ≤ 1 / 5 := by
  unfold price
  rcases le_total p (4 / 5) with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- Here v is content order, b the sum of ordinary orders of primitive
factors, s the retained difference and e the exceptional loss. -/
theorem blend {p g v b r s e : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hv : 0 ≤ v) (he : 0 ≤ e) (h₁ : g ≤ v + b + r)
    (h₂ : g ≤ v + b + (v + e + s)) :
    p * g ≤ v + p * b + p * r + price p * (s - r) + e / 5 := by
  have hβ : 0 ≤ price p := le_min (by positivity) (sub_nonneg.mpr hp')
  have hβ' : price p ≤ p := (min_le_left _ _).trans (by linarith)
  have hβv : price p ≤ 1 - p := min_le_right _ _
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hβ'),
    mul_le_mul_of_nonneg_left h₂ hβ, mul_le_mul_of_nonneg_right hβv hv,
    mul_le_mul_of_nonneg_right (price_le p) he]

/-- Local inequality with no nonrepetition assumption. Empty layers
can be appended to ensure r ≤ t. -/
theorem local_bound {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {g v b r t e : ℕ} {y : ℕ → ℕ} (hy : Antitone y) (hrt : r ≤ t)
    (h₁ : g ≤ v + b + r) (h₂ : g ≤ v + b + (v + e + ∑ i ∈ range t, y i)) :
    p * g ≤ v + p * b + p * r +
      price p * ((∑ i ∈ range r, (y i : ℝ)) - r) + (e : ℝ) / 5 := by
  have ht := truncate hy (v + e) hrt
  have hs : g ≤ v + b + (v + e + ∑ i ∈ range r, y i) := by omega
  exact blend hp hp' (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast h₁) (by exact_mod_cast hs)

/-- Summation over sites and layers. The exposed inputs are the ordinary
root-count budget for content, linear and deeper layers, and a separate
bound for each retained squarefree layer. -/
theorem aggregate {ι : Type*} (sites : Finset ι)
    (p : ι → ℝ) (g v b e : ι → ℕ) (B y : ι → ℕ → ℕ)
    {r t : ℕ} (hrt : r ≤ t) (H : ℕ → ℝ) (base K : ℝ)
    (hp : ∀ a ∈ sites, 0 ≤ p a) (hp' : ∀ a ∈ sites, p a ≤ 1)
    (hy : ∀ a ∈ sites, Antitone (y a))
    (h₁ : ∀ a ∈ sites, g a ≤ v a + (b a + ∑ i ∈ range r, B a i) + r)
    (h₂ : ∀ a ∈ sites, g a ≤ v a + (b a + ∑ i ∈ range r, B a i) +
      (v a + e a + ∑ i ∈ range t, y a i))
    (hbase : ∑ a ∈ sites, ((v a : ℝ) + p a * b a) ≤ base)
    (hbound : ∀ i ∈ range r,
      ∑ a ∈ sites, (p a * B a i + p a + price (p a) * ((y a i : ℝ) - 1)) ≤ H i + K) :
    ∑ a ∈ sites, p a * g a ≤ base + (∑ i ∈ range r, H i) + (r : ℝ) * K +
      (∑ a ∈ sites, (e a : ℝ)) / 5 := by
  let f (a : ι) (i : ℕ) := p a * B a i + p a + price (p a) * ((y a i : ℝ) - 1)
  have hs (a : ι) (ha : a ∈ sites) :
      p a * g a ≤ ((v a : ℝ) + p a * b a) + (∑ i ∈ range r, f a i) + (e a : ℝ) / 5 := by
    refine (local_bound (hp a ha) (hp' a ha) (hy a ha) hrt (h₁ a ha) (h₂ a ha)).trans_eq ?_
    simp only [f, sum_add_distrib, ← mul_sum, sum_sub_distrib,
      sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_sum]
    ring
  have h := sum_le_sum hs
  have heq : ∑ a ∈ sites, (e a : ℝ) / 5 = (∑ a ∈ sites, (e a : ℝ)) / 5 := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, sum_add_distrib, sum_comm, heq] at h
  have hu : ∑ i ∈ range r, ∑ a ∈ sites, f a i ≤
      (∑ i ∈ range r, H i) + (r : ℝ) * K := by
    simpa only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] using
      (show ∑ i ∈ range r, ∑ a ∈ sites, f a i ≤ ∑ i ∈ range r, (H i + K)
       from sum_le_sum hbound)
  linarith only [h, hbase, hu]

#print axioms aggregate

#print axioms truncate
#print axioms price
#print axioms price_le
#print axioms blend
#print axioms local_bound

end ProximityGap.NestedLayerOrders
