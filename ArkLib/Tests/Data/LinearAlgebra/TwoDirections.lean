/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
The endpoint example uses ECUsam's KoalaBear bounds from ShadowBridge.lean at
proximity-prize/proximity-prize@eaccad16921ea207491a723c30b3ab80a1d5a120.
-/
import ArkLib.Extensions.Data.LinearAlgebra.TwoDirectionFiltration
import ArkLib.Extensions.Data.Polynomial.Multivariate.TransverseDirections

/-!
# Tests for dimension bounds and simultaneous transverse directions

Recover the two-interval numerical conclusion from the supplied endpoint bounds.
Test the finite-field selection criterion at the first allowed field size for two
four-variable prime ideals. The ideals may use different coordinate pairs.
-/

namespace TwoDirectionsTest

open Module Finset ArkLib.TwoDirectionFiltration

example {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)
    [∀ i, FiniteDimensional K (V i)]
    (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n + 1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n + 1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x))
    (detect : ∀ i < 750, ∀ x ∈ V (i + 1), A x ∈ V (i + 1) →
      B x ∈ V (i + 1) → x ∈ V (i + 2))
    (h₀ : finrank K (V 0) ≤ 1911342284634230)
    (h₁ : finrank K (V 442) ≤ 411414780973513)
    (h₂ : finrank K (V 750) = 0) :
    (∑ i ∈ range 750, finrank K (V i)) < 693715416538454622 := by
  have first := prefix_sum_le V A B hv ha hb comm 442 (fun i hi => detect i (by omega))
  have last := sum_finrank_le V A B hv ha hb comm 442 308 detect
  rw [show finrank K (V (442 + 308)) = 0 from h₂] at last
  rw [show (750 : ℕ) = 442 + 308 by decide, sum_range_add]
  omega

/-- A single rank estimate at order 5 bounds the sum up to order 10 when
the contribution from orders 5 through 10 has been certified separately. -/
example {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : ℕ → Submodule K E) (A B : E →ₗ[K] E)
    [∀ i, FiniteDimensional K (V i)]
    (hv : Antitone V)
    (ha : ∀ n, ∀ x ∈ V (n + 1), A x ∈ V n)
    (hb : ∀ n, ∀ x ∈ V (n + 1), B x ∈ V n)
    (comm : ∀ x, A (B x) = B (A x))
    (detect : ∀ i, i + 1 < 5 → ∀ x ∈ V (i + 1), A x ∈ V (i + 1) →
      B x ∈ V (i + 1) → x ∈ V (i + 2))
    (h₀ : finrank K (V 0) ≤ 100)
    (h₅ : finrank K (V 5) ≤ 40)
    (htail : (∑ r ∈ Icc 5 10, finrank K (V r)) ≤ 150) :
    (∑ r ∈ Icc 1 10, finrank K (V r)) < 471 :=
  sum_lt_of_tail (d := fun r => finrank K (V r)) (C := finrank K (V 0))
    (fun _ hrs => codim_ratio V A B hv ha hb comm hrs detect)
    (fun r _ => Submodule.finrank_mono (hv (Nat.zero_le r))) (by decide) (by decide)
    h₅ htail (by omega)

open MvPolynomial ArkLib.TransverseDirections

example {K : Type*} [Field K] [Fintype K] (size : Fintype.card K = 31)
    (P : Bool → Ideal (MvPolynomial (Fin 4) K)) (hp : ∀ i, (P i).IsPrime)
    (u v : Bool → Fin 4) (hne : ∀ i, u i ≠ v i)
    (hu : ∀ i, X (u i) ∈ P i) (hv : ∀ i, X (v i) ∈ P i) :
    ∃ x : K, ∀ i, ∃ f g : MvPolynomial (Fin 4) K, f ∈ P i ∧ g ∈ P i ∧
      (∑ j, x ^ j.val • pderiv j f) * (∑ j, x ^ (4 * j.val) • pderiv j g) -
      (∑ j, x ^ j.val • pderiv j g) * (∑ j, x ^ (4 * j.val) • pderiv j f) ∉ P i := by
  have minor (i : Bool) (_ : i ∈ univ) : ∃ f g : MvPolynomial (Fin 4) K,
      f ∈ P i ∧ g ∈ P i ∧ ∃ a b : Fin 4,
        pderiv a f * pderiv b g - pderiv b f * pderiv a g ∉ P i := by
    refine ⟨X (u i), X (v i), hu i, hv i, u i, v i, ?_⟩
    rw [pderiv_X_self, pderiv_X_self, pderiv_X_of_ne (hne i),
      pderiv_X_of_ne (hne i).symm, one_mul, zero_mul, sub_zero]
    exact (hp i).one_notMem
  obtain ⟨x, _, hx⟩ := exists_transverse_mem univ (univ : Finset K)
    (by simp [size]) P (fun i _ => hp i) minor
  exact ⟨x, fun i => hx i (mem_univ i)⟩

/-- For a principal prime the common factor condition is automatic.
The exponent may equal the characteristic. -/
example {K : Type*} [Field K] {p n : ℕ} [CharP K p]
    {F x : MvPolynomial (Fin n) K} [hP : (Ideal.span {F}).IsPrime]
    {a : Fin n → K} (hd : directionalDerivative a F ∉ Ideal.span {F}) :
    MemSymbolicPower (Ideal.span {F}) p x ↔ F ^ p ∣ x :=
  memSymbolicPower_iff_pow_dvd (Ideal.subset_span (Set.mem_singleton F)) hd
    (fun _ hy _ => Ideal.mem_span_singleton.mp hy) le_rfl le_rfl

end TwoDirectionsTest

/-- info: 'ArkLib.TwoDirectionFiltration.shadow_two' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TwoDirectionFiltration.shadow_two

/-- info: 'ArkLib.TwoDirectionFiltration.sum_finrank_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TwoDirectionFiltration.sum_finrank_le

/-- info: 'ArkLib.TwoDirectionFiltration.prefix_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TwoDirectionFiltration.prefix_sum_le

/-- info: 'ArkLib.TransverseDirections.exists_directions_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.exists_directions_mem

/-- info: 'ArkLib.TransverseDirections.minor_of_sep_pair' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.minor_of_sep_pair

/-- info: 'ArkLib.TransverseDirections.pderiv_memSymbolicPower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.pderiv_memSymbolicPower

/-- info: 'ArkLib.TransverseDirections.mem_of_pow_mul_memSymbolicPower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.mem_of_pow_mul_memSymbolicPower

/-- info: 'ArkLib.TransverseDirections.pow_dvd_of_memSymbolicPower' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.pow_dvd_of_memSymbolicPower

/-- info: 'ArkLib.TransverseDirections.memSymbolicPower_iff_pow_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.memSymbolicPower_iff_pow_dvd

/-- info: 'ArkLib.TransverseDirections.memSymbolicPower_succ_of_dir' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.memSymbolicPower_succ_of_dir

/-- info: 'ArkLib.TransverseDirections.exists_transverse_mem' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.exists_transverse_mem

/-- info: 'ArkLib.TransverseDirections.exists_transverse' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TransverseDirections.exists_transverse

/-- info: 'ArkLib.TwoDirectionFiltration.codim_ratio' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TwoDirectionFiltration.codim_ratio

/-- info: 'ArkLib.TwoDirectionFiltration.sum_lt_of_tail' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ArkLib.TwoDirectionFiltration.sum_lt_of_tail
