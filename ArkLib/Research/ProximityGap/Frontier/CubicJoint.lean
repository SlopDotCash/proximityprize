/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicLocatorLift
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.RingTheory.AdjoinRoot

/-!
# Joint remainder invariant

Use the pair consisting of the normalized factor in the cubic quotient
and the constant term. A split at a node with label u contributes the
same phase u to both coordinates, with a square in the second coordinate.
-/

namespace ProximityGap.CubicJoint

open Polynomial Finset CubicLocatorLift

noncomputable section

variable {F : Type} [Field F]

abbrev cube (F : Type) [Field F] := (X ^ 3 - 1 : F[X])
abbrev Pair (F : Type) [Field F] := AdjoinRoot (cube F) × F
abbrev ev (F : Type) [Field F] := AdjoinRoot.mk (cube F)

def phase : F →* Pair F where
  toFun u := (ev F (C u), u ^ 2)
  map_one' := by simp
  map_mul' u v := by simp [mul_pow]

def entry (u : F) : Pair F :=
  (ev F (-X) * ev F (X - C u), -u)

theorem split_entry (u v : F) (huv : u * v ^ 2 = 1) :
    entry u = phase u * (entry v * entry (-v)) := by
  have h : ev F (X - C u) = ev F ((-X * C u) * ((X - C v) * (X - C (-v)))) :=
    AdjoinRoot.mk_eq_mk.mpr (negative_doubling u v huv)
  rw [map_mul, map_mul, map_mul] at h
  apply Prod.ext
  · change ev F (-X) * ev F (X - C u) =
      ev F (C u) * ((ev F (-X) * ev F (X - C v)) * (ev F (-X) * ev F (X - C (-v))))
    rw [h]
    ac_rfl
  · change -u = u ^ 2 * (-v * - -v)
    linear_combination u * huv

/-- Products of normalized factors recover both locator values. -/
theorem collect {I : Type} (a : I → F) (S : Finset I) :
    (∏ i ∈ S, entry (a i)) =
      ((ev F (-X)) ^ S.card * ev F (loc a S), (loc a S).eval 0) := by
  apply Prod.ext
  · rw [Prod.fst_prod]
    simp only [entry, loc, map_prod, Finset.prod_mul_distrib, prod_const]
  · rw [Prod.snd_prod]
    simp [entry, loc, eval_prod]

private theorem cancel_phase {R : Type} [CommRing R] (z a b : R) (n : ℕ)
    (unit : z ^ 6 = 1) (h : z ^ n * a = z ^ n * b) : a = b := by
  have hc : z ^ (5 * n) * z ^ n = 1 := by
    rw [← pow_add, show 5 * n + n = 6 * n by omega, pow_mul, unit, one_pow]
  simpa only [← mul_assoc, hc, one_mul] using congrArg (z ^ (5 * n) * ·) h

/-- The same entry product at equal size implies the two locators
agree modulo the entire degree-four divisor. -/
theorem same_remainder {I : Type} (a : I → F) (S T : Finset I)
    (sz : S.card = T.card)
    (h : (∏ i ∈ S, entry (a i)) = ∏ i ∈ T, entry (a i)) :
    denom F ∣ loc a S - loc a T := by
  rw [collect, collect, sz, Prod.mk.injEq] at h
  apply denom_dvd h.2.symm
  have cube_eq : ev F X ^ 3 = 1 := by
    have eq : ev F (X ^ 3 - 1) = 0 := AdjoinRoot.mk_self
    rw [map_sub, map_pow, map_one, sub_eq_zero] at eq
    exact eq
  have unit : ev F (-X) ^ 6 = 1 := by
    rw [map_neg, show (6 : ℕ) = 3 * 2 by rfl, pow_mul, neg_pow, cube_eq]
    norm_num
  apply AdjoinRoot.mk_eq_mk.mp
  exact cancel_phase _ _ _ _ unit h.1

#print axioms split_entry
#print axioms same_remainder

end

end ProximityGap.CubicJoint
