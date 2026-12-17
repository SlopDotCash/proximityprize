/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary quotient interpolation for active MCA factors

See [the half-rate calculation](../../../../docs/research/proximity-gap/mca-factor-quotient.md).
The polynomial realizations, the resultant and the graph estimates remain
inputs. The local images and global multiples may have different dimensions.
-/

set_option autoImplicit false
namespace ProximityGap.McaFactorQuotient
open Module Finset

/-- Unless the proper resultant pays for the assigned labels, all local
solutions are forbidden and the quotient dimension inequality is forced. -/
theorem forced_budget {K V W U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (E : V →ₗ[K] W) (G : U →ₗ[K] W) (hinj : Function.Injective G)
    (B : Submodule K V) {m b u v n : ℕ}
    (resultant : ∀ x, E x ∈ LinearMap.range G → x ∉ B → n ≤ (m+u)*b+v*m)
    (hv : b+v ≤ 1900) (hu : u ≤ 135000)
    (expensive : 1900*m+135000*b < n) :
    finrank K V + finrank K U ≤ finrank K W + finrank K B := by
  apply McaQuotient.step E G hinj B
  intro x hx
  by_contra he
  have h := resultant x hx he
  have h₁ := Nat.mul_le_mul_right m hv
  have h₂ := Nat.mul_le_mul_right b hu
  rw [Nat.add_mul, Nat.mul_comm b m] at h₁
  rw [Nat.add_mul] at h
  omega

/-- Integer tangent to the factorial second moment, including the diagonal. -/
theorem moment {ι : Type*} (S : Finset ι) (i : ι → ℤ) (k U : ℤ)
    (h : ∑ x ∈ S, i x*(i x-1) ≤ U) :
    2*k*(∑ x ∈ S, i x) ≤ U + S.card*k*(k+1) := by
  have hx : ∀ x ∈ S, 2*k*i x ≤ i x*(i x-1)+k*(k+1) := by
    intro x _
    by_cases he : i x ≤ k
    · nlinarith [mul_nonneg (show 0 ≤ k-i x by omega) (show 0 ≤ k+1-i x by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ i x-k by omega) (show 0 ≤ i x-k-1 by omega)]
  have hb := Finset.sum_le_sum hx
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← mul_assoc] at hb
  exact hb.trans (add_le_add_left h _)

/-- Source dimension of the smaller space as a function of the removed
weight. The scalar multiplicities are allowed to vary by column. -/
def columns {ι : Type*} (S : Finset ι) (mult : ι → ℕ) (cap : ι → ℤ) (w : ℤ) : ℤ :=
  ∑ i ∈ S, (mult i : ℤ) * max (cap i-w) 0

theorem columns_chord {ι : Type*} (S : Finset ι) (mult : ι → ℕ) (cap : ι → ℤ)
    {l w h : ℤ} (hl : l ≤ w) (hh : w ≤ h) :
    (h-l)*columns S mult cap w ≤
      (h-w)*columns S mult cap l + (w-l)*columns S mult cap h := by
  unfold columns
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hpoint : (h-l)*max (cap i-w) 0 ≤
      (h-w)*max (cap i-l) 0 + (w-l)*max (cap i-h) 0 := by
    have a : 0 ≤ h-w := by omega
    have b : 0 ≤ w-l := by omega
    have c : 0 ≤ h-l := by omega
    rcases le_total 0 (cap i-w) with hp | hp
    · rw [max_eq_left hp]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left (cap i-l) 0) a,
        mul_le_mul_of_nonneg_left (le_max_left (cap i-h) 0) b]
    · rw [max_eq_right hp, mul_zero]
      exact add_nonneg (mul_nonneg a (le_max_right _ _)) (mul_nonneg b (le_max_right _ _))
  have hm := mul_le_mul_of_nonneg_left hpoint (Int.natCast_nonneg (mult i))
  linarith only [hm]

/-- Compare a scaled column count with an affine budget throughout an
integer weight interval. The endpoints may coincide. -/
theorem endpoints {ι : Type*} (S : Finset ι) (mult : ι → ℕ) (cap : ι → ℤ)
    {l w h a b d : ℤ} (hl : l ≤ w) (hh : w ≤ h) (hd : 0 ≤ d)
    (left : d*columns S mult cap l ≤ a*l+b)
    (right : d*columns S mult cap h ≤ a*h+b) :
    d*columns S mult cap w ≤ a*w+b := by
  by_cases he : l = h
  · have : w=l := by omega
    rwa [this]
  have h₁ := mul_le_mul_of_nonneg_left (columns_chord S mult cap hl hh) hd
  have h₂ := mul_le_mul_of_nonneg_left left (show 0 ≤ h-w by omega)
  have h₃ := mul_le_mul_of_nonneg_left right (show 0 ≤ w-l by omega)
  apply le_of_mul_le_mul_left _ (show 0 < h-l by omega)
  linarith only [h₁,h₂,h₃]

/-- Eliminate total order between the two comparisons. A proposed plane cap
is accepted if even its next integer would give a strict surplus. -/
theorem plane_cap {A m F step I k M hi : ℤ}
    (ha : 0 < A) (hs : 0 < step) (hk : 0 < k)
    (needed : A*m+F ≤ step*I) (upper : 2*k*I ≤ M)
    (reject : step*M < 2*k*(A*(hi+1)+F)) : m ≤ hi := by
  by_contra h
  have hem := mul_le_mul_of_nonneg_left (show hi+1 ≤ m by omega) ha.le
  have h₁ := mul_le_mul_of_nonneg_left
    ((add_le_add_left hem F).trans needed) (show 0 ≤ 2*k by omega)
  have h₂ := mul_le_mul_of_nonneg_left upper hs.le
  linarith only [h₁,h₂,reject]

/-- Every partition of an exact total value degree fits the recurrence.
The table need only majorize the tested transitions. -/
theorem fee_bound {ι : Type*} (S : Finset ι) (degree : ι → ℕ)
    (fee table : ℕ → ℕ) (v : ℕ) (hpos : ∀ i ∈ S, 0 < degree i)
    (hstep : ∀ i ≤ v, ∀ b, 0 < b → b ≤ i → table (i-b)+fee b ≤ table i)
    (htotal : ∑ i ∈ S, degree i ≤ v) :
    ∑ i ∈ S, fee (degree i) ≤ table (∑ i ∈ S, degree i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [Finset.sum_insert hx] at htotal
    rw [Finset.sum_insert hx,Finset.sum_insert hx]
    have h := ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi)) (by omega)
    have hh := hstep _ htotal (degree x) (hpos x (Finset.mem_insert_self ..)) (by omega)
    rw [Nat.add_sub_cancel_left] at hh
    omega

#print axioms forced_budget
#print axioms moment
#print axioms endpoints
#print axioms plane_cap
#print axioms fee_bound

end ProximityGap.McaFactorQuotient
