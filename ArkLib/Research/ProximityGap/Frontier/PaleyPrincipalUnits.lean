/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Principal units for the frequency of a progression block

In a finite residue ring with t² = 0, multiplication of units of the form
1 + t x adds the parameters. Extend their phase to all units at once.
The application takes t = N₀ in the ring modulo v N₀ with v dividing N₀.
-/

namespace ProximityGap.PaleyPrincipalUnits

variable {R M : Type*} [CommRing R] [CommMonoid M]

/-- Units congruent to one modulo the principal ideal. -/
def principal (t : R) : Subgroup Rˣ where
  carrier := {u | ∃ x : R, (u : R) = 1 + t * x}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y + t * x * y, ?_⟩
    rw [Units.val_mul, hx, hy]
    ring
  inv_mem' := by
    rintro a ⟨x, hx⟩
    refine ⟨-x * (↑a⁻¹ : R), ?_⟩
    have h := a.val_inv
    rw [hx] at h
    linear_combination h

/-- A single character works on every principal unit, independently of
the residue class used to represent it. -/
theorem extend_phase [Finite Rˣ] [HasEnoughRootsOfUnity M (Monoid.exponent Rˣ)]
    (t : R) (ht : t * t = 0) (e : R → Mˣ)
    (he : ∀ x y, e (x + y) = e x * e y) (hz : e 0 = 1) :
    ∃ η : Rˣ →* Mˣ, ∀ (a : Rˣ) (x : R), (a : R) = 1 + t * x → η a = e (t * x) := by
  let H := principal t
  let f : H →* Mˣ := {
    toFun := fun a => e ((↑a.val : R) - 1)
    map_one' := by simp [hz]
    map_mul' := by
      intro a b
      obtain ⟨x, hx⟩ := a.property
      obtain ⟨y, hy⟩ := b.property
      change e ((↑(a.val * b.val) : R) - 1) = e ((↑a.val : R) - 1) * e ((↑b.val : R) - 1)
      rw [← he, Units.val_mul, hx, hy]
      congr 1
      linear_combination x * y * ht
  }
  obtain ⟨η, hη⟩ := MonoidHom.domRestrict_surjective M H f
  refine ⟨η, fun a x hx => ?_⟩
  let b : H := ⟨a, ⟨x, hx⟩⟩
  have h : η a = e ((a : R) - 1) := DFunLike.congr_fun hη b
  simpa [hx] using h

/-- If d inverts the common residue up to the annihilator of t, the
ratio of the two character values depends only on their displacement. -/
theorem translate (t d : R) (e : R → Mˣ) (η : Rˣ →* Mˣ)
    (he : ∀ (a : Rˣ) (x : R), (a : R) = 1 + t * x → η a = e (t * x))
    (a b : Rˣ) (x : R) (ha : t * (a : R) * d = t)
    (hb : (b : R) = (a : R) + t * x) :
    η b / η a = e (t * (d * x)) := by
  rw [← map_div]
  apply he
  apply (Units.mul_left_inj a).mp
  have hi : (↑a⁻¹ : R) * (a : R) = 1 := a.inv_val
  rw [div_eq_mul_inv, Units.val_mul, mul_assoc, hi, mul_one, hb]
  linear_combination -x * ha

/-- Balancing the improved rational approximation after retaining
only the prescribed unit class modulo v. -/
theorem balance (v q β Q Y W L : ℝ) (hY : 0 ≤ Y) (hQ : 0 < Q)
    (hq : q ≤ Q) (hβ : q * β * v * Q ≤ 1) (h : W * L = v * Q ^ 2 * Y) :
    q * Y + q * β * (W * L) ≤ 2 * Q * Y := by
  rw [h]
  linarith only [mul_le_mul_of_nonneg_right hq hY,
    mul_le_mul_of_nonneg_right hβ (mul_nonneg hQ.le hY)]

#print axioms extend_phase
#print axioms translate
#print axioms balance

end ProximityGap.PaleyPrincipalUnits
