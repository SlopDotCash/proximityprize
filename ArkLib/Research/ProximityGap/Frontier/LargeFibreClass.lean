/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedFibreJohnson
import ArkLib.Research.ProximityGap.Frontier.FibreShift
import Mathlib.Tactic.Linarith

/-! # A large class forces agreement with every fibre permutation

A candidate chooses one symbol per fibre. Suppose any two choices agree
on at most half the fibres. For 29 candidates at score a with 232 a² ≥ 105 n², a class
containing 29 candidates must agree with each permuted copy of the
normalized word on at least three quarters of the original n sites.
Taking two classes leaves at least n/2 simultaneous agreements.
-/
set_option autoImplicit false
open Finset
namespace ProximityGap.WeightedFibreJohnson

variable {Y M K : Type*} [Fintype Y] [Fintype M] [DecidableEq K]

/-- A certificate uses L members of a class and counts every hit,
including those on partially occupied fibres. -/
def Large (V : Y → M → K) (a L : ℕ) : Prop :=
  ∃ (G : Fin L → Y → K) (h : ℕ), 2*h ≤ Fintype.card Y ∧
    (∀ i, a ≤ ∑ y, weight V y (G i y)) ∧
    ∀ i j, i ≠ j → (univ.filter fun y => G i y = G j y).card ≤ h

private theorem shiftCount {a h N m E s L : ℕ}
    (step : 2*h ≤ N) (vote : L*a^2 ≤ E*(N+(L-1)*h))
    (pair : E+E ≤ (N*m+s)*m) :
    4*L*a^2 ≤ (L+1)*(N*m+s)*(N*m) := by
  cases L with
  | zero => simp
  | succ l =>
    simp only [Nat.add_sub_cancel] at vote
    have hs := Nat.mul_le_mul_left (l*E) step
    have hp := Nat.mul_le_mul_right ((l+2)*N) pair
    linarith only [hs, hp, vote]

variable [Fintype K] {V W : Y → M → K} {a L : ℕ}

/-- The score bound for one class, valid at every class size. -/
theorem Large.shift (hv : Large V a L) (σ : Equiv.Perm M) :
    4*L*a^2 ≤ (L+1)*(Fintype.card Y * Fintype.card M + «matches» V σ)*
      (Fintype.card Y * Fintype.card M) := by
  by_cases pos : 0 < L
  · obtain ⟨G,h,step,score,sep⟩ := hv
    have v := weightedJohnson (weight V) G (by simpa using pos) score sep
    rw [Fintype.card_fin] at v
    exact shiftCount step v (collisionShift V σ)
  · simp [show L = 0 by omega]

theorem Large.agreement (hv : Large V a L) (σ : Equiv.Perm M)
    (cut : 7*(L+1)*(Fintype.card Y * Fintype.card M)^2 ≤ 16*L*a^2) :
    3*(Fintype.card Y * Fintype.card M) ≤ 4*«matches» V σ := by
  by_cases hn : 0 < Fintype.card Y * Fintype.card M
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.succ_pos L) hn)
    simp only [Nat.succ_eq_add_one]
    linarith only [hv.shift σ, cut]
  · omega

theorem Large.common (hv : Large V a L) (hw : Large W a L) (σ : Equiv.Perm M)
    (cut : 7*(L+1)*(Fintype.card Y * Fintype.card M)^2 ≤ 16*L*a^2) :
    Fintype.card Y * Fintype.card M ≤
      2 * ∑ y, (univ.filter fun x => V y x = V y (σ x) ∧ W y x = W y (σ x)).card := by
  have h1 := hv.agreement σ cut
  have h2 := hw.agreement σ cut
  have h3 := matchesPair V W σ
  omega

/-- First integer score meeting the criterion at the sponsor length. -/
theorem productionScore :
    7*(29+1)*(2^30)^2 ≤ 16*29*(722354741:ℕ)^2 ∧
    16*29*(722354740:ℕ)^2 < 7*(29+1)*(2^30)^2 ∧
    7*(30+1)*(2^30)^2 ≤ 16*30*(721953321:ℕ)^2 ∧
    16*30*(721953320:ℕ)^2 < 7*(30+1)*(2^30)^2 := by
  decide

#print axioms Large.shift
#print axioms Large.agreement
#print axioms Large.common
#print axioms productionScore
end ProximityGap.WeightedFibreJohnson
