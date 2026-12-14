/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Localization at two orientations of a four-site ratio

The scale law can be chosen separately at each orientation. Its
normalizing constant is the reciprocal collision probability after
one additional multiplicative convolution. The incidence comparison
needs the collision probability of the original histogram only.
-/
set_option autoImplicit false
open Finset
noncomputable section
namespace ProximityGap.PaleyTwoScales

variable {G : Type*} [CommGroup G] [Fintype G]

def conv (μ m : G → ℝ) (y : G) : ℝ := ∑ u, m u * μ (y/u)
def score (m K : G → ℝ) (x : G) : ℝ := ∑ u, m u * K (x*u)

theorem dual (μ m K : G → ℝ) :
    (∑ x, μ x * score m K x) = ∑ y, conv μ m y * K y := by
  unfold conv score
  simp only [mul_sum, sum_mul]
  rw [sum_comm, sum_comm (f := fun y u => m u * μ (y/u) * K y)]
  refine sum_congr rfl fun u _ => ?_
  refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun x => ?_
  change μ x * (m u * K (x*u)) = m u * μ (x*u/u) * K (x*u)
  rw [mul_div_cancel_right]
  ring

theorem localized (μ m : G → ℝ) (L : ℝ)
    (h : L * (∑ y, conv μ m y ^ 2) = 1) :
    (∑ x, μ x * score m (fun y => L * conv μ m y) x) = 1 := by
  rw [dual, ← h, mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  ring

section Adaptive
variable {I : Type*} [Fintype I] [DecidableEq G]

/-- Law of a map from a finite weighted sample. -/
def proj (r : I → ℝ) (f : I → G) (x : G) : ℝ :=
  ∑ i, if f i = x then r i else 0

omit [CommGroup G] in
theorem proj_sum (r : I → ℝ) (f : I → G) (K : G → ℝ) :
    (∑ x, proj r f x * K x) = ∑ i, r i * K (f i) := by
  unfold proj
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

def testScore (r : I → ℝ) (f : I → G) (m : G → ℝ) (L : ℝ) (i : I) : ℝ :=
  score m (fun y => L * conv (proj r f) m y) (f i)

theorem localized_map (r : I → ℝ) (f : I → G) (m : G → ℝ) (L : ℝ)
    (h : L * (∑ y, conv (proj r f) m y ^ 2) = 1) :
    (∑ i, r i * testScore r f m L i) = 1 := by
  have h' := localized (proj r f) m L h
  rw [proj_sum] at h'
  exact h'

/-- The second chart uses the first chart's score as density.
Both the new law and the final product have unit total mass. -/
theorem adaptive_pair (r : I → ℝ) (f g : I → G) (m n : G → ℝ) (L M : ℝ)
    (h : L * (∑ y, conv (proj r f) m y ^ 2) = 1)
    (k : M * (∑ y, conv (proj (fun i => r i * testScore r f m L i) g) n y ^ 2) = 1) :
    let r' := fun i => r i * testScore r f m L i
    (∑ i, r' i) = 1 ∧
      (∑ i, r i * (testScore r f m L i * testScore r' g n M i)) = 1 := by
  refine ⟨localized_map r f m L h, ?_⟩
  simpa only [mul_assoc] using
    localized_map (fun i => r i * testScore r f m L i) g n M k

#print axioms proj_sum
#print axioms localized_map
#print axioms adaptive_pair
end Adaptive

section Bounds
variable {I U V : Type*} [Fintype I] [Fintype U] [Fintype V]

theorem mean_square (m f : U → ℝ) (hm : ∀ u, 0 ≤ m u) (hs : ∑ u, m u = 1) :
    (∑ u, m u * f u)^2 ≤ ∑ u, m u * (f u)^2 := by
  have h : (∑ u, m u * f u)^2 ≤ (∑ u, m u) * ∑ u, m u * (f u)^2 := by
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun u _ => hm u)
      (fun u _ => mul_nonneg (hm u) (sq_nonneg _)) ?_
    intro u _
    exact le_of_eq (by ring)
  rwa [hs, one_mul] at h

/-- Taking A z u = K₁(zu), B z v = K₂((1-z)v) gives the weighted
incidence estimate before the point-line theorem is invoked. -/
theorem two_scales (r : I → ℝ) (m : U → ℝ) (n : V → ℝ)
    (A : I → U → ℝ) (B : I → V → ℝ)
    (hm : ∀ u, 0 ≤ m u) (hn : ∀ v, 0 ≤ n v)
    (sm : ∑ u, m u = 1) (sn : ∑ v, n v = 1) :
    (∑ z, r z * ((∑ u, m u * A z u) * ∑ v, n v * B z v))^2 ≤
      (∑ z, r z ^ 2) * ∑ z, ∑ u, ∑ v, m u * n v * (A z u)^2 * (B z v)^2 := by
  refine (sum_mul_sq_le_sq_mul_sq univ r
    (fun z => (∑ u, m u * A z u) * ∑ v, n v * B z v)).trans ?_
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
    (sum_nonneg fun z _ => sq_nonneg _)
  rw [mul_pow]
  have h := mean_square m (A z) hm sm
  have g := mean_square n (B z) hn sn
  refine (mul_le_mul h g (sq_nonneg _) ((sq_nonneg _).trans h)).trans ?_
  rw [sum_mul_sum]
  exact le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring)
end Bounds

theorem orientation {F : Type*} [Field F] {x : F} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    (1-x)⁻¹ + (1-x⁻¹)⁻¹ = 1 := by
  have hn : 1-x ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [show 1-x⁻¹ = -(1-x)/x by field_simp; ring]
  field_simp
  ring

#print axioms dual
#print axioms localized
#print axioms mean_square
#print axioms two_scales
#print axioms orientation
end ProximityGap.PaleyTwoScales
