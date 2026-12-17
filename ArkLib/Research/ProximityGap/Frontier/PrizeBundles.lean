/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Denominator multiplicity in rational pencil powers

A polynomial chain with rational ratio `a / b` forces the full power of
its reduced denominator to divide the initial member. Applying the same
argument to the final member bounds the height of the ratio.

The generic Hermite ranks and the population theorem are written in
`docs/research/proximity-gap/pp26-bundles.md`; this module does not assert
their geometric hypotheses or an end-to-end list theorem.
-/

namespace ProximityGap.PrizeBundles

open Polynomial

variable {F : Type*} [Field F]

/-- Clearing the endpoint of a rational chain retains denominator multiplicity. -/
theorem denominator_power_dvd {a b v w : F[X]} {ell : ℕ}
    (hab : IsCoprime a b) (h : b ^ ell * w = a ^ ell * v) :
    b ^ ell ∣ v := by
  apply (hab.symm.pow : IsCoprime (b ^ ell) (a ^ ell)).dvd_of_dvd_mul_left
  exact ⟨w, h.symm⟩

/-- The final chain member retains the corresponding numerator multiplicity. -/
theorem numerator_power_dvd {a b v w : F[X]} {ell : ℕ}
    (hab : IsCoprime a b) (h : b ^ ell * w = a ^ ell * v) :
    a ^ ell ∣ w :=
  denominator_power_dvd hab.symm h.symm

/-- Every factor of the reduced denominator contributes its full power. -/
theorem residual_factor_power_dvd {a b v w factor : F[X]} {ell : ℕ}
    (hab : IsCoprime a b) (h : b ^ ell * w = a ^ ell * v)
    (hfactor : factor ∣ b) : factor ^ ell ∣ v :=
  (pow_dvd_pow_of_dvd hfactor ell).trans (denominator_power_dvd hab h)

/-- Polynomial endpoints of degree at most `e` bound the ratio's height. -/
theorem chain_height_bound {a b v w : F[X]} {ell e : ℕ}
    (hab : IsCoprime a b) (h : b ^ ell * w = a ^ ell * v)
    (hv : v ≠ 0) (hw : w ≠ 0)
    (hvdeg : v.natDegree ≤ e) (hwdeg : w.natDegree ≤ e) :
    ell * max a.natDegree b.natDegree ≤ e := by
  have ha : ell * a.natDegree ≤ e := by
    have hdeg := natDegree_le_of_dvd (numerator_power_dvd hab h) hw
    rw [natDegree_pow] at hdeg
    exact hdeg.trans hwdeg
  have hb : ell * b.natDegree ≤ e := by
    have hdeg := natDegree_le_of_dvd (denominator_power_dvd hab h) hv
    rw [natDegree_pow] at hdeg
    exact hdeg.trans hvdeg
  rcases le_total a.natDegree b.natDegree with hle | hle
  · simpa only [max_eq_right hle] using hb
  · simpa only [max_eq_left hle] using ha

/-- The population improvement is an exact integer identity. -/
theorem population_gain :
    140457559935390841199589537827082032850 -
      130210942532276696181699819029880187378 =
      (10246617403114145017889718797201845472 : ℕ) := by
  decide

/-- The new ceiling lies strictly below the BLS scalar budget. -/
theorem population_below_budget :
    (130210942532276696181699819029880187378 : ℕ) <
      154095187621958656428822154526901524485 := by
  decide

#print axioms denominator_power_dvd
#print axioms numerator_power_dvd
#print axioms residual_factor_power_dvd
#print axioms chain_height_bound
#print axioms population_gain
#print axioms population_below_budget

end ProximityGap.PrizeBundles
