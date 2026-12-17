/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1828 at ae1537945f4ee4241ebb3e64997d8bb634ec07e3
-/
module

public import ArkLib.ProofSystem.Whir.PositionSampler
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity

/-! # Probability bounds for sampled positions -/

@[expose] public section

namespace Whir

open Finset
open scoped ENNReal

/-- A rational upper bound on the fraction of successful draws also bounds the same fraction
in the extended nonnegative reals. -/
theorem nat_div_le_of_rat_div_le {a b : ℕ} {q : ℚ} (hb : 0 < b) (h : (a : ℚ) / b ≤ q) :
    (a : ℝ≥0∞) / b ≤ ENNReal.ofReal (q : ℝ) := by
  have hr := ENNReal.ofReal_le_ofReal (Rat.cast_le (K := ℝ) |>.mpr h)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast] at hr
  exact hr

namespace PositionSampler

variable {ι : Type*} {C : Type*}

/-- **A rational miss bound gives the hypothesis of the position stage.** Let `S` obey its miss
bound, and let `S.miss g ≤ q` for every `g < A`. Then for every set of fewer than `A` positions,
the fraction of challenges whose sampled positions all lie in that set is at most
`ENNReal.ofReal (q : ℝ)`. The samplers `iid`, `dedup`, `subset` and `full`
obey `MissBound` (`iid_missBound`, `dedup_missBound`, `subset_missBound`, `full_missBound`). -/
theorem MissBound.miss_div_le_ofReal [Fintype C] [DecidableEq ι] (S : PositionSampler ι C)
    (hS : S.MissBound) (A : ℕ) {q : ℚ}
    (hq : ∀ g, g < A → S.miss g ≤ q) :
    ∀ good : Finset ι, good.card < A →
      (S.missCount good : ℝ≥0∞) / Fintype.card C ≤ ENNReal.ofReal (q : ℝ) := by
  intro good hg
  cases isEmpty_or_nonempty C with
  | inl h => simp [missCount]
  | inr h => exact nat_div_le_of_rat_div_le (by positivity) ((hS.miss_le good).trans (hq _ hg))

end PositionSampler

end Whir
