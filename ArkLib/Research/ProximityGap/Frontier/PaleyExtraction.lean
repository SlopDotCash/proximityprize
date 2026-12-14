/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/


import ArkLib.Research.ProximityGap.Frontier.PaleyApex
import ArkLib.Research.ProximityGap.Frontier.PaleyPrune

/-! # Extracting a small difference set in one translate from dense affine incidences -/

namespace ProximityGap.PaleyPopular

open Finset
open scoped Pointwise

/-- For an affine family use f(x) = cx with c nonzero. Missing rows and
columns may be included as isolated vertices of B. -/
theorem extraction {K : Type*} [AddCommGroup K] [DecidableEq K]
    (B T : Finset K) (N : K → Finset K)
    (hs : ∀ x ∈ B, N x ⊆ B) (f : K → K) (hf : Function.Injective f)
    (h : ∀ x ∈ B, ∀ y ∈ N x, y-f x ∈ T)
    (hne : B.Nonempty) {ρ : ℝ} (hr : 0 < ρ)
    (hd : ρ * (B.card : ℝ)^2 ≤ ∑ x ∈ B, ((N x).card : ℝ)) :
    ∃ x ∈ B, ∃ C ⊆ N x, (∀ y ∈ C, y-f x ∈ T) ∧
      ρ * B.card / 2 ≤ (C.card : ℝ) ∧
      ((C-C).card : ℝ) * ρ^5 * (B.card : ℝ)^3 ≤ 40000 * (T.card : ℝ)^4 := by
  let t : ℝ := ρ^2 * B.card / 100
  have hn := card_pos.mpr hne
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨x,hx,ha⟩ := apex B T N hs f hf h hne hr hd
  let P := rich T t
  change 3 * (ρ * B.card)^2 / 4 + 25 * (waste P (N x) : ℝ) ≤ ((N x).card : ℝ)^2 at ha
  have hw : 25 * (waste P (N x) : ℝ) ≤ ((N x).card : ℝ)^2 := by
    linarith only [ha, sq_nonneg (ρ * B.card)]
  have hs' : 5 * (ρ * B.card) ≤ 8 * ((N x).card : ℝ) := by
    have hw' : 0 ≤ (waste P (N x) : ℝ) := by positivity
    have hp : 0 ≤ 5 * (ρ * B.card) := by positivity
    have hq : 0 ≤ 8 * ((N x).card : ℝ) := by positivity
    by_contra! hh
    have he := mul_lt_mul_of_pos_right hh (add_pos_of_pos_of_nonneg (hq.trans_lt hh) hq)
    linarith only [ha, hw', sq_nonneg (ρ * B.card), he]
  have hnx : 0 < (N x).card := by
    have hp : 0 < 5 * (ρ * B.card) := by positivity
    have : 0 < ((N x).card : ℝ) := by linarith
    exact_mod_cast this
  have hb : 25 * waste P (N x) ≤ (N x).card ^ 2 := by exact_mod_cast hw
  obtain ⟨C,hC,hsize,hgood⟩ := prune (N x) P hnx hb
  refine ⟨x,hx,C,hC,fun y hy => h x hx y (hC hy),?_,?_⟩
  · have hh : 4 * ((N x).card : ℝ) ≤ 5 * C.card := by exact_mod_cast hsize
    linarith
  · have hh := four_edges (C := C) ht hnx hgood
    have hsmall : ρ * B.card ≤ 2 * ((N x).card : ℝ) := by
      linarith [show (0 : ℝ) ≤ (N x).card by positivity]
    have hmul := mul_le_mul_of_nonneg_left hsmall
      (by positivity : 0 ≤ ((C-C).card : ℝ) * ρ^4 * (B.card : ℝ)^2)
    unfold t at hh
    linarith only [hh,hmul]

#print axioms extraction

end ProximityGap.PaleyPopular
