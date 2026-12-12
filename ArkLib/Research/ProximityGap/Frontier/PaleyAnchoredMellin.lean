/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Ring

/-!
# Fourier diagonalization of the two-anchor moment tests

Use additive notation on a finite abelian group, in particular the additive type tag on
the multiplicative group of a prime field. Then the difference of two coordinates is the
ratio occurring after a projectivity places the anchors at infinity and zero. The last
two theorems give the two nonredundant tests after positive rescaling of each matrix.
-/

noncomputable section

namespace ProximityGap.PaleyAnchoredMellin

open Matrix Finset
open scoped ComplexOrder

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Multiplicative Fourier coefficient, using additive notation for the indexing group. -/
def mellin (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ := ∑ x, f x * ψ x

/-- Translation-invariant matrix whose first row is the function supplied. -/
def kernel (f : G → ℂ) : Matrix G G ℂ := Matrix.of fun i j => f (j - i)

private def table (G : Type*) [AddCommGroup G] : Matrix G (AddChar G ℂ) ℂ :=
  Matrix.of fun i ψ => ψ i

private theorem table_orthogonal [DecidableEq (AddChar G ℂ)] :
    (table G)ᴴ * table G = (Fintype.card G : ℂ) • (1 : Matrix (AddChar G ℂ) (AddChar G ℂ) ℂ) := by
  ext ψ φ
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hs : ∑ x : G, ((table G)ᴴ ψ x * table G x φ) = ∑ x, (φ - ψ) x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Matrix.conjTranspose_apply, AddChar.sub_apply, AddChar.map_neg_eq_conj]
    exact mul_comm _ _
  rw [hs, AddChar.sum_eq_ite]
  simp [sub_eq_zero, eq_comm, smul_eq_mul, mul_ite]

private theorem table_complete [DecidableEq G] :
    table G * (table G)ᴴ = (Fintype.card G : ℂ) • (1 : Matrix G G ℂ) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
  have hs : ∑ ψ : AddChar G ℂ, table G i ψ * (table G)ᴴ ψ j = ∑ ψ : AddChar G ℂ, ψ (i - j) := by
    apply Finset.sum_congr rfl
    intro ψ _
    rw [Matrix.conjTranspose_apply, sub_eq_add_neg, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj]
    rfl
  rw [hs, AddChar.sum_apply_eq_ite]
  simp [sub_eq_zero, smul_eq_mul, mul_ite]

private theorem diagonalize [DecidableEq (AddChar G ℂ)] (f : G → ℂ) :
    kernel f * table G = table G * Matrix.diagonal (mellin f) := by
  ext i ψ
  rw [Matrix.mul_diagonal, Matrix.mul_apply, mellin, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j => ?_
  change f (j - i) * ψ j = ψ i * (f (j - i) * ψ (j - i))
  rw [← mul_assoc, mul_comm (ψ i), mul_assoc, ← AddChar.map_add_eq_mul,
    add_comm i (j - i), sub_add_cancel]

private theorem unscale {I : Type*} {M : Matrix I I ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : ((n : ℂ) • M).PosSemidef) : M.PosSemidef := by
  have hi : 0 ≤ (n : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simpa only [smul_smul, inv_mul_cancel₀ hn', one_smul] using h.smul hi

/-- All characters, including the principal one, exactly test positivity of a ratio matrix. -/
theorem kernel_posSemidef_iff (f : G → ℂ) :
    (kernel f).PosSemidef ↔ ∀ ψ, 0 ≤ mellin f ψ := by
  classical
  rw [← Matrix.posSemidef_diagonal_iff]
  constructor
  · intro h
    have hd := h.conjTranspose_mul_mul_same (table G)
    rw [Matrix.mul_assoc, diagonalize, ← Matrix.mul_assoc, table_orthogonal,
      Matrix.smul_mul, Matrix.one_mul] at hd
    exact unscale Fintype.card_ne_zero hd
  · intro h
    have hk := h.mul_mul_conjTranspose_same (table G)
    rw [← diagonalize, Matrix.mul_assoc, table_complete, Matrix.mul_smul,
      Matrix.mul_one] at hk
    exact unscale Fintype.card_ne_zero hk

variable [DecidableEq G]

/-- Diagonal t and off-diagonal a + b times the prescribed ratio law, with zero mass at zero. -/
def anchored (ν : G → ℂ) (t a b : ℂ) : G → ℂ :=
  fun z => (if z = 0 then t - a else 0) + a + b * ν z

/-- The principal eigenvalue and all the nonprincipal Mellin tests of an anchored block. -/
theorem anchored_posSemidef_iff (ν : G → ℂ) (hν : ∑ z, ν z = 1) (t a b : ℂ) :
    (kernel (anchored ν t a b)).PosSemidef ↔
      0 ≤ t + ((Fintype.card G : ℂ) - 1) * a + b ∧
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 → 0 ≤ t - a + b * mellin ν ψ := by
  classical
  have h (ψ : AddChar G ℂ) :
      mellin (anchored ν t a b) ψ =
        t - a + a * (∑ z, ψ z) + b * mellin ν ψ := by
    simp [mellin, anchored, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [kernel_posSemidef_iff]
  have hzero : mellin (anchored ν t a b) 0 = t + ((Fintype.card G : ℂ) - 1) * a + b := by
    rw [h]
    simp [mellin, hν]
    ring
  have hne (ψ : AddChar G ℂ) (hψ : ψ ≠ 0) :
      mellin (anchored ν t a b) ψ = t - a + b * mellin ν ψ := by
    rw [h, AddChar.sum_eq_zero_iff_ne_zero.mpr hψ, mul_zero, add_zero]
  constructor
  · intro ht
    exact ⟨hzero ▸ ht 0, fun ψ hψ => hne ψ hψ ▸ ht ψ⟩
  · rintro ⟨hz, ht⟩ ψ
    by_cases hψ : ψ = 0
    · rwa [hψ, hzero]
    · rw [hne ψ hψ]
      exact ht ψ hψ

/-- Both anchors inside, scaled by the reciprocal conditional singleton mass. -/
theorem both_inside (ν : G → ℂ) (hν : ∑ z, ν z = 1) (k : ℂ) :
    (kernel (anchored ν 1 0 (k - 3))).PosSemidef ↔
      0 ≤ k - 2 ∧ ∀ ψ : AddChar G ℂ, ψ ≠ 0 → 0 ≤ 1 + (k - 3) * mellin ν ψ := by
  rw [anchored_posSemidef_iff ν hν, mul_zero, add_zero, sub_zero,
    show (1 : ℂ) + (k - 3) = k - 2 by ring]

/-- Exactly one anchor inside, scaled by the number outside divided by singleton mass. -/
theorem one_inside (ν : G → ℂ) (hν : ∑ z, ν z = 1) (k : ℂ) :
    (kernel (anchored ν ((Fintype.card G : ℂ) + 2 - k) (k - 2) (-(k - 2) * (k - 3)))).PosSemidef ↔
      0 ≤ ((Fintype.card G : ℂ) + 2 - k) * (k - 1) ∧
      ∀ ψ : AddChar G ℂ, ψ ≠ 0 →
        0 ≤ (Fintype.card G : ℂ) + 4 - 2 * k - (k - 2) * (k - 3) * mellin ν ψ := by
  rw [anchored_posSemidef_iff ν hν]
  apply and_congr
  · ring_nf
  · apply forall_congr'
    intro ψ
    apply forall_congr'
    intro _
    ring_nf

#print axioms kernel_posSemidef_iff
#print axioms anchored_posSemidef_iff
#print axioms both_inside
#print axioms one_inside

end ProximityGap.PaleyAnchoredMellin
