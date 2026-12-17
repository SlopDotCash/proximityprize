/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Moving holes and extra incidences inside rational fibers

Conditions on the selected fibers are vector spans, and those outside
are kernels of functionals. An isomorphism transports both the folded
fit and failure of a joint fit. At a unique compatible pair, counting
independent changes of the individual holes bounds their total number.
-/

set_option autoImplicit false
namespace ProximityGap.McaFiberDefects
open Module

variable {F V I H B : Type} [Field F] [AddCommGroup V] [Module F V]

/-- A word agrees on a mask if the discrepancy lies in the space R
of words zero on the prescribed sites. -/
def Fits (C R : Submodule F V) (w : V) : Prop :=
  ∃ p ∈ C, w - p ∈ R

/-- The discrepancy test is invariant under an isomorphism carrying
both the code and the mask kernel to their counterparts. -/
theorem fitEquiv (C R S : Submodule F V) (M : V ≃ₗ[F] V)
    (code : ∀ p, M p ∈ C ↔ p ∈ C) (masks : ∀ v, M v ∈ S ↔ v ∈ R) (w : V) :
    Fits C S (M w) ↔ Fits C R w := by
  constructor
  · rintro ⟨q, hq, eq⟩
    obtain ⟨p, rfl⟩ := M.surjective q
    exact ⟨p, (code _).mp hq, (masks _).mp (by rw [map_sub]; exact eq)⟩
  · rintro ⟨p, hp, eq⟩
    exact ⟨M p, (code _).mpr hp, by rw [← map_sub]; exact (masks _).mpr eq⟩

/-- One linear automorphism preserves genuineness simultaneously
on all labels, even if a full mask could subsequently grow. -/
theorem transport (C : Submodule F V) (R S : I → Submodule F V) (M : V ≃ₗ[F] V)
    (code : ∀ p, M p ∈ C ↔ p ∈ C) (masks : ∀ i v, M v ∈ S i ↔ v ∈ R i)
    (u v : V) (t : I → F)
    (hit : ∀ i, Fits C (R i) (u + t i • v))
    (bad : ∀ i, ¬(Fits C (R i) u ∧ Fits C (R i) v)) :
    ∀ i, Fits C (S i) (M u + t i • M v) ∧ ¬(Fits C (S i) (M u) ∧ Fits C (S i) (M v)) := by
  intro i
  rw [← map_smul, ← map_add, fitEquiv C _ _ M code (masks i),
    fitEquiv C _ _ M code (masks i), fitEquiv C _ _ M code (masks i)]
  exact ⟨hit i, bad i⟩

/-- A single extra site permits every relocation preserving the zero pattern. -/
theorem oneRow (D D' : H → F) (pattern : ∀ a, D a = 0 ↔ D' a = 0) :
    ∃ s : H → F, ∀ a, s a ≠ 0 ∧ D' a * s a = D a := by
  classical
  refine ⟨fun a => if D a = 0 then 1 else D a / D' a, fun a => ?_⟩
  by_cases h : D a = 0
  · simp [h, (pattern a).mp h]
  have hn := mt (pattern a).mpr h
  simp only [ite_eq_right h]
  exact ⟨div_ne_zero h hn, by field_simp⟩

/-- The rectangular obstruction to rescaling. -/
theorem rectangle (D D' : B → H → F) (s : H → F) (r : B → F)
    (ns : ∀ a, s a ≠ 0) (scale : ∀ x a, D' x a * s a = r x * D x a)
    (x z : B) (a c : H) :
    D' x a * D' z c * (D x c * D z a) = D' x c * D' z a * (D x a * D z c) := by
  apply mul_right_cancel₀ (mul_ne_zero (ns a) (ns c))
  linear_combination
    D' z c * D x c * D z a * s c * scale x a +
    r x * D x a * D x c * D z a * scale z c -
    D' z a * D x a * D z c * s a * scale x c -
    r x * D x c * D x a * D z c * scale z a

/-- On a complete rectangle a single reference row and column suffice. -/
theorem rescale (D D' : B → H → F)
    (nz : ∀ x a, D x a ≠ 0) (nz' : ∀ x a, D' x a ≠ 0) (z : B) (c : H)
    (rect : ∀ x a, D' x a * D' z c * (D x c * D z a) =
      D' x c * D' z a * (D x a * D z c)) :
    ∃ s : H → F, ∃ r : B → F, (∀ a, s a ≠ 0) ∧ (∀ x, r x ≠ 0) ∧
      ∀ x a, D' x a * s a = r x * D x a := by
  refine ⟨fun a => D z a / D' z a, fun x => D' x c * D z c / (D x c * D' z c),
    fun a => div_ne_zero (nz z a) (nz' z a),
    fun x => div_ne_zero (mul_ne_zero (nz' x c) (nz z c)) (mul_ne_zero (nz x c) (nz' z c)), ?_⟩
  intro x a
  dsimp only
  field_simp [nz, nz']
  linear_combination rect x a

/-- The only simultaneous changes invisible to all extra-hit tests
are constant. Retain one coordinate to make the combined map injective. -/
theorem numberOfHoles [Fintype H] [Fintype B] (a : H)
    (W : B → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    [∀ x, FiniteDimensional F (W x)]
    (L : (H → F) →ₗ[F] (∀ x, W x))
    (unique : ∀ v, L v = 0 → ∀ i, v i = v a) :
    Fintype.card H ≤ 1 + ∑ x, finrank F (W x) := by
  let P := (LinearMap.proj a : (H → F) →ₗ[F] F).prod L
  have hinj : Function.Injective P := by
    intro u v eq
    have left : u a = v a := congrArg Prod.fst eq
    have right : L u = L v := congrArg Prod.snd eq
    have zero : L (u - v) = 0 := by rw [map_sub, right, sub_self]
    funext i
    have h := unique _ zero i
    simp only [Pi.sub_apply, left, sub_self] at h
    exact sub_eq_zero.mp h
  have dim := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [finrank_pi, finrank_prod, finrank_self, finrank_pi_fintype] using dim

/-- Restricting the discrepancy vector to the extra labels loses
at least one dimension if the sum of the original columns was nonzero. -/
theorem rankDrop [FiniteDimensional F V] (L : V →ₗ[F] (I → F))
    (v : V) (ne : v ≠ 0) (zero : L v = 0) :
    finrank F (LinearMap.range L) + 1 ≤ finrank F V := by
  let w : LinearMap.ker L := ⟨v, zero⟩
  have wn : w ≠ 0 := fun h => ne (congrArg Subtype.val h)
  have pos : 0 < finrank F (LinearMap.ker L) := finrank_pos_iff.mpr ⟨⟨w, 0, wn⟩⟩
  have rk := L.finrank_range_add_finrank_ker
  omega

/-- At a mixed position, all the other columns control the diagonal
column as well. No derivative term needs a new dimension. -/
theorem diagonal [Fintype H] (v : H → V) (a : H) (W : Submodule F V)
    (sum : ∑ i, v i = 0) (rest : ∀ i, i ≠ a → v i ∈ W) : v a ∈ W := by
  classical
  have mem : ∑ i ∈ Finset.univ.erase a, v i ∈ W :=
    Submodule.sum_mem W fun i hi => rest i (Finset.mem_erase.mp hi).1
  have eq := Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)
  rw [sum, add_eq_zero_iff_eq_neg] at eq
  exact eq.symm ▸ W.neg_mem mem

/-- If there is a single extra condition, its columns cannot have
a proper subrelation. A zero column would contradict uniqueness. -/
theorem oneSite [DecidableEq H] (L : (H → F) →ₗ[F] V)
    (unique : ∀ v, L v = 0 → ∀ i j, v i = v j) (a c : H) (ne : a ≠ c) :
    L (Pi.single a 1) ≠ 0 := by
  intro zero
  have eq := unique _ zero a c
  simp [ne.symm] at eq

/-- The maximal quotient dimension and the conversion of the
per-label erasure budget to a common set. -/
theorem bls (r h b e : ℕ) (det : r * (133 - 128) ≤ 2 * (256 - 133))
    (localBound : h ≤ 1 + b * r) (errors : e ≤ 16912) :
    r ≤ 49 ∧ h ≤ 1 + 49 * b ∧ 248 * e < 4194304 ∧ 249 * e ≤ 5 * 4194304 := by
  have small : r ≤ 49 := by omega
  have le := Nat.mul_le_mul_left b small
  rw [Nat.mul_comm b 49] at le
  omega

end ProximityGap.McaFiberDefects

#print axioms ProximityGap.McaFiberDefects.fitEquiv
#print axioms ProximityGap.McaFiberDefects.transport
#print axioms ProximityGap.McaFiberDefects.oneRow
#print axioms ProximityGap.McaFiberDefects.rectangle
#print axioms ProximityGap.McaFiberDefects.rescale
#print axioms ProximityGap.McaFiberDefects.numberOfHoles
#print axioms ProximityGap.McaFiberDefects.rankDrop
#print axioms ProximityGap.McaFiberDefects.diagonal
#print axioms ProximityGap.McaFiberDefects.oneSite
#print axioms ProximityGap.McaFiberDefects.bls
