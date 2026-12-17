/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PrizeHeightloss
import Mathlib.Data.Nat.Choose.Basic

/-!
# The remaining quadratic pencil at 159 sites

The basis descent and the two polynomial profile counts are written in
dual-shift-growth.md. The strict inequality for the two-step shift holds
for every bounded-degree polynomial space with a consecutive overlap.
-/

namespace ProximityGap.DualShiftGrowth

open Polynomial Module Submodule

variable {K : Type*} [Field K]

/-- Multiplication by the polynomial variable. -/
noncomputable def shift (V : Submodule K K[X]) : Submodule K K[X] := V.map (LinearMap.mulLeft K X)

/-- Repeated shifts of a nonzero polynomial eventually leave any fixed degree bound. -/
theorem no_stable_part (W : Submodule K K[X]) (m : ℕ)
    (bounded : ∀ f ∈ W, f.natDegree ≤ m) (stable : ∀ f ∈ W, X * f ∈ W) :
    W = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  rw [Submodule.mem_bot]
  by_contra h
  have hp (j : ℕ) : X ^ j * f ∈ W := by
    induction j with
    | zero => simpa using hf
    | succ j ih => rw [pow_succ', mul_assoc]; exact stable _ ih
  have hb := bounded _ (hp (m+1))
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) h, natDegree_X_pow] at hb
  omega

/-- An overlap with the one-step shift gives a strict increase of the
intersection with that shift when the two-step shift is added. -/
theorem strict_overlap (V : Submodule K K[X]) (m : ℕ)
    (bounded : ∀ f ∈ V, f.natDegree ≤ m) (nonzero : V ⊓ shift V ≠ ⊥) :
    V ⊓ shift V < (V ⊔ shift (shift V)) ⊓ shift V := by
  refine lt_of_le_of_ne (inf_le_inf_right _ le_sup_left) ?_
  intro eq
  apply nonzero
  apply no_stable_part (V ⊓ shift V) m (fun f hf => bounded f hf.1)
  intro f hf
  rw [eq]
  exact ⟨(le_sup_right : shift (shift V) ≤ V ⊔ shift (shift V)) ⟨f, hf.2, rfl⟩, ⟨f, hf.1, rfl⟩⟩

/-- If the ordinary linear shift fails to double the dimension, a
two-step pencil adds strictly more than the last full growth increment. -/
theorem strict_two_step (V : Submodule K K[X]) [FiniteDimensional K V]
    (m : ℕ) (bounded : ∀ f ∈ V, f.natDegree ≤ m)
    (small : finrank K ↥(V ⊔ shift V) < 2 * finrank K V) :
    finrank K V + finrank K ↥((V ⊔ shift (shift V)) ⊔ shift V) <
      finrank K ↥(V ⊔ shift V) + finrank K ↥(V ⊔ shift (shift V)) := by
  have inj : Function.Injective (LinearMap.mulLeft K (X : K[X])) :=
    fun _ _ h => mul_left_cancel₀ X_ne_zero h
  have hdim : finrank K V = finrank K (shift V) :=
    (Submodule.equivMapOfInjective _ inj V).finrank_eq
  let _ : FiniteDimensional K (shift V) := by unfold shift; infer_instance
  let _ : FiniteDimensional K (shift (shift V)) := by unfold shift; infer_instance
  have h₁ := V.finrank_sup_add_finrank_inf_eq (shift V)
  have h₂ := (V ⊔ shift (shift V) : Submodule K K[X]).finrank_sup_add_finrank_inf_eq (shift V)
  have hn : V ⊓ shift V ≠ ⊥ := by
    intro he
    have hz := Submodule.finrank_eq_zero.mpr he
    omega
  have h₃ := Submodule.finrank_lt_finrank_of_lt (strict_overlap V m bounded hn)
  omega

/-- The rank at the exceptional profile exceeds the proposed ceiling of 68. -/
theorem exceptional_two_step (V : Submodule K K[X]) [FiniteDimensional K V]
    (bounded : ∀ f ∈ V, f.natDegree ≤ 77) (hv : finrank K V = 65)
    (h₁ : finrank K ↥(V ⊔ shift V) = 75)
    (h₂ : finrank K ↥((V ⊔ shift (shift V)) ⊔ shift V) = 78) :
    69 ≤ finrank K ↥(V ⊔ shift (shift V)) := by
  have := strict_two_step V 77 bounded (by omega)
  omega

/-- No coprime pencil of degree four or higher fits in the same rank budget. -/
theorem height_three (V : Submodule K K[X]) [FiniteDimensional K V]
    (bounded : ∀ f ∈ V, f.natDegree ≤ 77) (hv : finrank K V = 65)
    (a b : K[X]) (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    (hg : finrank K ↥(V.map (LinearMap.mulLeft K a) ⊔
      V.map (LinearMap.mulLeft K b)) ≤ 68) : b.natDegree ≤ 3 := by
  have := PrizeHeightloss.pencil_growth_capacity V a b ha hb hab 77 3 bounded
    (by omega) 21
  omega

theorem three_multipliers :
    (140 : ℕ).choose 70 < 154095187621958656428822154526901524485 * (72 : ℕ).choose 2 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 70 ≤ 140)]
  decide +kernel

#print axioms strict_two_step
#print axioms exceptional_two_step
#print axioms height_three
#print axioms three_multipliers

end ProximityGap.DualShiftGrowth
