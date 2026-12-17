/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedFibreJohnson
import ArkLib.Research.ProximityGap.Frontier.FibreShift
import ArkLib.Research.ProximityGap.Frontier.FibreEdge
import Mathlib.Tactic.Convert

/-! # Summing the vote bound over the edges of a fibre permutation -/

set_option autoImplicit false
open Finset
namespace ProximityGap.WeightedFibreJohnson

variable {Y M K : Type*} [Fintype Y] [Fintype M] [Fintype K] [DecidableEq K] {L : ℕ}

private theorem sumVotesAtSites (V : Y → M → K) (G : Fin L → Y → K) :
    (∑ y, ∑ x, votes G y (V y x)) = ∑ i, ∑ y, weight V y (G i y) := by
  rw [← pairing (weight V) G]
  refine sum_congr rfl fun y _ => ?_
  symm
  calc
    _ = ∑ z, ∑ x, if V y x = z then votes G y z else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_filter, sum_const, Nat.nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp

/-- Summing over all directed edges counts each site's votes twice.
Only edges whose endpoint symbols coincide incur the extra charge e. -/
theorem edgeSum (V : Y → M → K) (σ : Equiv.Perm M) (G : Fin L → Y → K)
    (d c e : ℕ) (h1 : ∀ t : ℕ, d * t + t ≤ t ^ 2 + c)
    (h2 : ∀ t : ℕ, 2 * d * t + t ≤ t ^ 2 + (2 * c + e)) :
    2 * d * (∑ i, ∑ y, weight V y (G i y)) + Fintype.card Y * Fintype.card M * L ≤
      Fintype.card M * (∑ y, ∑ z, (votes G y z) ^ 2) +
        2 * c * (Fintype.card Y * Fintype.card M) + e * «matches» V σ := by
  have hs (y : Y) : (∑ x, votes G y (V y (σ x))) = ∑ x, votes G y (V y x) :=
    Equiv.sum_comp σ (fun x => votes G y (V y x))
  have row (y : Y) :
      2 * d * (∑ x, votes G y (V y x)) + Fintype.card M * L ≤
        Fintype.card M * (∑ z, (votes G y z) ^ 2) + 2 * c * Fintype.card M +
          e * (univ.filter fun x => V y x = V y (σ x)).card := by
    have h := sum_le_sum (s := univ) fun x _ =>
      edgeBound G y (V y x) (V y (σ x)) h1 h2
    simp only [sum_add_distrib, ← mul_sum, hs, ← sum_filter, sum_const, card_univ,
      Nat.nsmul_eq_mul] at h
    convert h using 1 <;> ring
  have total := sum_le_sum (s := univ) fun y _ => row y
  simp only [sum_add_distrib, ← mul_sum, sumVotesAtSites, sum_const, card_univ,
    Nat.nsmul_eq_mul] at total
  unfold «matches»
  convert total using 1
  ring

#print axioms edgeSum
end ProximityGap.WeightedFibreJohnson
