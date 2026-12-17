/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalities

/-!
# Chords on an interpolation basis

An equality on a labelled cycle determines its last vertex. A pair of
lists of chords may be matched arbitrarily in the local height estimate.
The finite checks on roots of unity are separate.
-/

set_option autoImplicit false
namespace ProximityGap.ListLocalHeights
open Finset

section Cycles
variable {K : Type*} [Field K]

/-- Two edge labels would identify both residuals and then both vertices. -/
theorem unique_label {a b r s x y : K} (hab : a ≠ b) (hr : r ≠ 0)
    (e : (a - x) * r = (b - x) * s) (f : (a - y) * r = (b - y) * s) : x = y := by
  have eq : (x-y)*(r-s) = 0 := by linear_combination f-e
  rcases mul_eq_zero.mp eq with h|h
  · exact sub_eq_zero.mp h
  · rw [← sub_eq_zero.mp h] at e
    exact (hab (sub_left_inj.mp (mul_right_cancel₀ hr e))).elim

/-- Hold all vertices but one fixed in the cycle constraint. -/
theorem unique_vertex {x y a b c d : K} (hxy : x ≠ y) (hc : c ≠ 0)
    (e : (a - x) * c = (a - y) * d) (f : (b - x) * c = (b - y) * d) : a = b := by
  have eq : (a-b)*(c-d) = 0 := by linear_combination e-f
  rcases mul_eq_zero.mp eq with h|h
  · exact sub_eq_zero.mp h
  · rw [← sub_eq_zero.mp h] at e
    exact (hxy (sub_right_inj.mp (mul_right_cancel₀ hc e))).elim

/-- Multiplying the local edge equations cancels all nonzero residuals. -/
theorem cycle_product {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (a x r : ι → K) (hr : ∀ i, r i ≠ 0)
    (e : ∀ i, (a i - x i) * r i = (a (σ i) - x i) * r (σ i)) :
    ∏ i, (a i-x i) = ∏ i, (a (σ i)-x i) := by
  have h := prod_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [prod_mul_distrib, prod_mul_distrib, Equiv.prod_comp σ r] at h
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr fun i _ => hr i) h

end Cycles

section Heights
variable {ι : Type*} (s : Finset ι)

/-- One side of a normalized product inequality. -/
theorem normalized (hs : s.Nonempty) (x z : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hz : ∀ i ∈ s, 0 < z i) :
    (∏ i ∈ s, x i) / (∏ i ∈ s, z i) ^ (s.card : ℝ)⁻¹ ≤
      (∑ i ∈ s, x i^s.card / z i) / s.card := by
  have hd := card_pos.mpr hs
  have h := Real.geom_mean_le_arith_mean s (fun _ => 1)
    (fun i => x i^s.card / z i) (by simp) (by simpa using hd)
    (fun i hi => div_nonneg (pow_nonneg (hx i hi) _) (hz i hi).le)
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one,
    prod_div_distrib, prod_pow] at h
  have hp : 0 ≤ ∏ i ∈ s, x i := prod_nonneg hx
  rw [Real.div_rpow (pow_nonneg hp _) (prod_pos hz).le,
    Real.pow_rpow_inv_natCast hp hd.ne'] at h
  exact h

/-- Pairing may be chosen separately for each application of this bound. -/
theorem paired (hs : s.Nonempty) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hy : ∀ i ∈ s, 0 < y i) :
    ((∏ i ∈ s, x i) + ∏ i ∈ s, y i)^s.card ≤
      ∏ i ∈ s, (x i^s.card + y i^s.card) := by
  let z := fun i => x i^s.card + y i^s.card
  have hz : ∀ i ∈ s, 0 < z i :=
    fun i h => add_pos (pow_pos (hx i h) _) (pow_pos (hy i h) _)
  have e := add_le_add (normalized s hs x z (fun i h => (hx i h).le) hz)
    (normalized s hs y z (fun i h => (hy i h).le) hz)
  have eq : (∑ i ∈ s, (x i^s.card / z i + y i^s.card / z i)) = (s.card : ℝ) := by
    trans ∑ _i ∈ s, (1 : ℝ)
    · apply sum_congr rfl
      intro i hi
      rw [← add_div]
      exact div_self (hz i hi).ne'
    · simp
  have hd := card_pos.mpr hs
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast hd
  have hp := prod_pos hz
  rw [← add_div, ← add_div, ← sum_add_distrib, eq, div_self hpos.ne'] at e
  have h := (div_le_one (Real.rpow_pos_of_pos hp _)).mp e
  have h' := pow_le_pow_left₀ (add_pos (prod_pos hx) (prod_pos hy)).le h s.card
  rw [Real.rpow_inv_natCast_pow hp.le hd.ne'] at h'
  exact h'

/-- Recover the small complementary factor of an odd square root. -/
theorem recover_factor {p q r m : ℕ} (e : r = p * q) (hm : p % m = 1)
    (h : r < p * m) : r % m = q := by
  have hq : q < m := by
    rw [e] at h
    exact Nat.lt_of_mul_lt_mul_left h
  rw [e, Nat.mul_mod, hm, one_mul, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq]

end Heights

#print axioms unique_label
#print axioms unique_vertex
#print axioms cycle_product
#print axioms normalized
#print axioms paired
#print axioms recover_factor

end ProximityGap.ListLocalHeights
