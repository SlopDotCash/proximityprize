/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Algebra.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Threshold for isolating missing physical sites in nominal quotient masks

A scalar-valued obstruction kills the lower shifts. A repeated
evaluation parameter then forces hits in an entire fiber away from
the errors of three labels. In the opposite construction the
barycentric weights can be changed by exchanging a single node.
-/
set_option autoImplicit false
namespace ProximityGap.McaHoleThreshold
open Module

variable {F V U : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup U] [Module F U]

/-- Every pivot projection of the obstruction kernel loses at least
the rank of the entire obstruction. -/
theorem pivotLoss [FiniteDimensional F V] [FiniteDimensional F U]
    (L : V →ₗ[F] U) (T : V →ₗ[F] F) (A : U →ₗ[F] F) (factor : A.comp L = T)
    (nonzero : ∃ v, T v ≠ 0) :
    finrank F (LinearMap.ker A) + 1 ≤ finrank F U := by
  obtain ⟨v, hv⟩ := nonzero
  have nz : A (L v) ≠ 0 := by rwa [← LinearMap.comp_apply, factor]
  let w : LinearMap.range A := ⟨A (L v), L v, rfl⟩
  have wn : w ≠ 0 := fun h => nz (congrArg Subtype.val h)
  have pos : 0 < finrank F (LinearMap.range A) := finrank_pos_iff.mpr ⟨⟨w, 0, wn⟩⟩
  have rk := A.finrank_range_add_finrank_ker
  omega

/-- An output in a single constant line cannot move under a
nonconstant scalar multiplication unless that output vanishes. -/
theorem scalarShift {K : Type} [Field K] [Algebra F K]
    (φ a : K) (ha : a ≠ 0) (nonconstant : ∀ z : F, φ ≠ algebraMap F K z)
    (u v : F) (shift : algebraMap F K v * a = φ * (algebraMap F K u * a)) :
    u = 0 ∧ v = 0 := by
  have e := mul_right_cancel₀ ha (shift.trans (mul_assoc _ _ _).symm)
  by_cases h : u = 0
  · rw [h, map_zero, mul_zero] at e
    exact ⟨h, (algebraMap F K).injective (e.trans (map_zero _).symm)⟩
  exfalso
  apply nonconstant (v / u)
  rw [map_div₀]
  have hn : algebraMap F K u ≠ 0 := by
    intro he
    exact h ((algebraMap F K).injective (he.trans (map_zero _).symm))
  exact (eq_div_iff hn).mpr e.symm

/-- Combined support argument. A repeated parameter would contribute
nearly a fiber of extras, so there is room for at most one. -/
theorem support (m c a r u marked repeats holes extras : ℕ)
    (pair : 2 ≤ c) (pos : 1 ≤ r) (pivots : c ≤ m)
    (dimension : 5 * c + (m - c - 1) * r ≤ 256)
    (lower : r = 1 → c + 1 ≤ a ∧ m + 3 * a + u + c ≤ 256 ∧ m ≤ a + u + marked)
    (roots : r = 1 → c = 2 → marked ≤ 132 + 2 * repeats)
    (price : r = 1 → c = 2 → repeats * (4194304 - 3 * holes) ≤ extras)
    (budget : extras ≤ 4194304 - 2) (cap : holes ≤ 17403) : m ≤ 241 := by
  by_contra! large
  have one : r = 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left (m - c - 1) (show 2 ≤ r by omega)
    omega
  rcases lower one with ⟨ha, cost, count⟩
  have two : c = 2 := by omega
  have markedBound := roots one two
  have repCost := price one two
  have minSize := Nat.mul_le_mul_left repeats (show 4142095 ≤ 4194304 - 3 * holes by omega)
  omega

/-- At a repeated point the derivative of the simple locator is
nonzero. When the beneficiaries hit it forces the extra discrepancy to zero. -/
theorem derivative (a b c d e p q r : F) (nz : d ≠ 0) (scale : e ≠ 0)
    (eq : a * p + b * q + c * r + d * e = 0) (hp : p = 0) (hq : q = 0) (hr : r = 0) :
    False := by
  simp only [hp, hq, hr, mul_zero, zero_add] at eq
  exact mul_ne_zero nz scale eq

/-- The update for one summand of the partial fraction after
exchanging w for z. -/
theorem exchange (a w z x : F) (xa : x ≠ a) (za : z ≠ a) (xz : x ≠ z) :
    (a - w) / (a - z) / (x - a) =
      ((x - w) / (x - a) - (z - w) / (z - a)) / (x - z) := by
  field_simp
  ring

/-- A common root of two updated controls obeys an equation independent of w. -/
theorem eliminate (x w z a b c d : F) (ne : x ≠ w)
    (h : (x - w) * a = (z - w) * b) (k : (x - w) * c = (z - w) * d) :
    a * d - c * b = 0 := by
  apply (mul_eq_zero.mp (show (x - w) * (a * d - c * b) = 0 by
    linear_combination d * h - b * k)).resolve_left (sub_ne_zero.mpr ne)

/-- A candidate root can exclude at most one deleted site. -/
theorem deletion (x z w v a b : F) (ne : x ≠ z) (nz : b ≠ 0)
    (h : (x - w) * a = (z - w) * b) (k : (x - v) * a = (z - v) * b) : w = v := by
  have diff : a ≠ b := by
    rintro rfl
    apply ne
    exact sub_left_inj.mp (mul_right_cancel₀ nz h)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (w - v) * (a - b) = 0 by
    linear_combination k - h)).resolve_right (sub_ne_zero.mpr diff))

/-- The two adjacent thresholds, the hole exchange and the finite-field room. -/
theorem arithmetic :
    241 * 17403 < 4194304 ∧ 182 * 17404 + 59 * 17403 = 4194304 + 1 ∧
    17403 + 4 * 17402 < 4194304 ∧ 2 * (2 * 17403 - 1) < 182 * 17404 ∧
    133 * 4194304 - 17404 = 557825028 ∧
    242 * 1073741824 * 28921 + 241 * 120 + 241 * 241 < 2 ^ 53 ∧
    Nat.Coprime 119 256 := by
  decide

end ProximityGap.McaHoleThreshold

#print axioms ProximityGap.McaHoleThreshold.pivotLoss
#print axioms ProximityGap.McaHoleThreshold.scalarShift
#print axioms ProximityGap.McaHoleThreshold.support
#print axioms ProximityGap.McaHoleThreshold.derivative
#print axioms ProximityGap.McaHoleThreshold.exchange
#print axioms ProximityGap.McaHoleThreshold.eliminate
#print axioms ProximityGap.McaHoleThreshold.deletion
#print axioms ProximityGap.McaHoleThreshold.arithmetic
