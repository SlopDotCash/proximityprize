/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyIntervalSpectrum
import Mathlib.Algebra.Order.Chebyshev

/-!
# Packing dilates with overlapping Fourier supports

A different summand may be used at every scale. This allows the endpoints of
an ordered pair in a short cell to depend on the step. At zero frequency all
scales can contribute, so we isolate that term exactly.
-/

namespace ProximityGap.PaleyDilationPacking

open Finset ZMod PaleyIntervalSpectrum

variable {p : ℕ} [NeZero p]

/-- The multiplicity bound is only required away from zero. -/
theorem packing (D : Finset (ZMod p)ˣ) (F : (ZMod p)ˣ → ZMod p → ℂ)
    (B : Finset (ZMod p)) (M : ℕ)
    (hsupp : ∀ d ∈ D, ∀ k ∉ B, dft (F d) k = 0)
    (hm : ∀ u : ZMod p, u ≠ 0 →
      (D.filter fun d : (ZMod p)ˣ => (d⁻¹).val * u ∈ B).card ≤ M) :
    (p : ℝ) * ∑ x : ZMod p, ‖∑ d ∈ D, F d (d.val * x)‖ ^ 2 ≤
      ‖∑ d ∈ D, ∑ x, F d x‖ ^ 2 +
        M * ∑ d ∈ D, (p : ℝ) * ∑ x, ‖F d x‖ ^ 2 := by
  let G (d : (ZMod p)ˣ) (x : ZMod p) := F d (d.val * x)
  let H := ∑ d ∈ D, G d
  have hh (u : ZMod p) : dft H u = ∑ d ∈ D, dft (G d) u := by
    simp only [H, map_sum, Finset.sum_apply]
  have hz : dft H 0 = ∑ d ∈ D, ∑ x, F d x := by
    rw [hh]
    refine sum_congr rfl fun d _ => ?_
    rw [dft_apply_zero]
    exact Fintype.sum_equiv d.mulLeft _ _ fun x => rfl
  have hfreq (u : ZMod p) (hu : u ≠ 0) :
      ‖dft H u‖ ^ 2 ≤ M * ∑ d ∈ D, ‖dft (G d) u‖ ^ 2 := by
    let S := D.filter fun d : (ZMod p)ˣ => (d⁻¹).val * u ∈ B
    have hsum : dft H u = ∑ d ∈ S, dft (G d) u := by
      rw [hh]
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro d hd h
      rw [show dft (G d) u = dft (F d) (↑(d⁻¹) * u) from dft_comp_unitMul _ _ _]
      exact hsupp d hd _ fun hb => h (mem_filter.mpr ⟨hd, hb⟩)
    rw [hsum]
    calc
      _ ≤ (∑ d ∈ S, ‖dft (G d) u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (S.card : ℝ) * ∑ d ∈ S, ‖dft (G d) u‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := by
        have hc : S.card ≤ M := hm u hu
        exact mul_le_mul (by exact_mod_cast hc)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _)
          (by positivity) (by positivity)
  have hmass (d : (ZMod p)ˣ) :
      ∑ u, ‖dft (G d) u‖ ^ 2 = (p : ℝ) * ∑ x, ‖F d x‖ ^ 2 := by
    rw [dft_sum_sq]
    congr 1
    exact Fintype.sum_equiv d.mulLeft _ _ fun x => rfl
  have hleft : (∑ x, ‖H x‖ ^ 2) = ∑ x : ZMod p, ‖∑ d ∈ D, F d (d.val * x)‖ ^ 2 := by
    simp only [H, G, Finset.sum_apply]
  rw [← hleft, ← dft_sum_sq, ← sum_erase_add _ _ (mem_univ (0 : ZMod p)), hz, add_comm]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∑ u ∈ univ.erase (0 : ZMod p), (M : ℝ) * ∑ d ∈ D, ‖dft (G d) u‖ ^ 2 :=
      sum_le_sum fun u hu => hfreq u (mem_erase.mp hu).1
    _ ≤ ∑ u, (M : ℝ) * ∑ d ∈ D, ‖dft (G d) u‖ ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = _ := by rw [← mul_sum, sum_comm]; simp_rw [hmass]

#print axioms packing

end ProximityGap.PaleyDilationPacking
