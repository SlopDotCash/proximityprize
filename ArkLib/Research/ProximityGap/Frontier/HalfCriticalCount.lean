/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A critical point count at the half-rate successor

Use a variable height in the same two linear maps as in the
logarithmic tangent construction. The bounds on ranks and the
partial determinant inequality on a hypothetical identity are
geometric inputs, described in half-critical-count.md.
-/

set_option autoImplicit false

namespace ProximityGap.HalfCriticalCount
open Module

/-- A representation of degree at most five would have to exceed
half the pencil degree in its coefficient height. -/
theorem height {m h d : ℕ} (hd : d ≤ 5)
    (order : 2*m + 9*m ≤ 2*h + 2*d*m) : m ≤ 2*h := by
  rw [Nat.mul_assoc 2 d m] at order
  have hdm := Nat.mul_le_mul_right m hd
  omega

/-- At production length, the source after imposing jet conditions
must fit in the space left by the common zeros. The variable r counts
the guaranteed additional contacts and ρ is the moving target degree. -/
theorem critical_sites {K V W E : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [AddCommGroup E] [Module K E]
    (jet : V →ₗ[K] W) (ev : LinearMap.ker jet →ₗ[K] E)
    (h m r ρ c : ℕ) (hm : m = 268435455) (hh : h = 134217727)
    (hr : m-1 ≤ r) (hρ : ρ ≤ 2)
    (cols : 6*(h+1) + 3*(h+1-ρ) ≤ finrank K V)
    (rows : finrank K (LinearMap.range jet) ≤ 7*(h+1))
    (image : finrank K (LinearMap.range ev) + 9*m+r ≤
      h + 5*m + (2^30 + m + c) + 1)
    (partialDet : ∀ v : LinearMap.ker jet, v ≠ 0 → ev v = 0 →
      ∃ a d : ℕ, a ≤ h ∧ d ≤ 5 ∧ 2*m + 9*m ≤ 2*a + 2*d*m) :
    134217717 + (r - (m-1)) + 3*(2-ρ) ≤ c := by
  have hker : finrank K (LinearMap.ker ev) = 0 := by
    by_contra hpos
    let _ : Nontrivial (LinearMap.ker ev) :=
      finrank_pos_iff.mp (Nat.pos_of_ne_zero hpos)
    obtain ⟨v, hv⟩ := exists_ne (0 : LinearMap.ker ev)
    obtain ⟨a, d, ha, hd, hD⟩ :=
      partialDet v.val (fun he => hv (Subtype.ext he)) v.property
    have := height hd hD
    omega
  have := jet.finrank_range_add_finrank_ker
  have hev := ev.finrank_range_add_finrank_ker
  omega

#print axioms height
#print axioms critical_sites

end ProximityGap.HalfCriticalCount
