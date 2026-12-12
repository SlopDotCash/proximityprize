/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! # The derivative of the separant and a triangular family of relations

The algebraic identity on the quadratic chart uses cancellation by the
separant alone. The dimension estimate applies to a finite filtration whose
relations are injective in the highest layer. See mca-separant.md for
the application and the separate geometric and computational arguments.
-/

set_option autoImplicit false
namespace ProximityGap.McaSeparant
open Module Finset

/-- On the open graph, differentiate S t + C R = 0 with the scaled
derivation. The hypotheses give the product rule and the three derivatives
for a quadratic last variable. The coefficient C can vanish. -/
theorem scaled {K : Type*} [Field K] (S t C R PS PC PR Rz At : K)
    (hs : S ≠ 0) (ht : S * t = -(C * R))
    (hd : S * (PS + t) * t + S * At + S * PC * R + C * (S * PR - R * Rz) = 0) :
    At = -(PC * R) - C * PR - t * Rz - t * (PS + t) := by
  apply mul_left_cancel₀ hs
  calc
    S * At = S * At - (S * (PS + t) * t + S * At + S * PC * R + C * (S * PR - R * Rz)) := by
      rw [hd, sub_zero]
    _ = S * (-(PC * R) - C * PR - t * Rz - t * (PS + t)) + (S * t + C * R) * Rz := by ring
    _ = _ := by rw [ht, neg_add_cancel, zero_mul, add_zero]

/-- Relations in successively higher layers are independent when each
leading map is injective. Apply this to the kernel of graph restriction. -/
theorem triangular {K : Type*} [Field K] {n : ℕ}
    {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W]
    (U : Fin n → Type*) [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]
    [∀ i, FiniteDimensional K (U i)]
    (L : ∀ i, U i →ₗ[K] V) (T : Fin n → V →ₗ[K] W)
    (top : ∀ i, Function.Injective ((T i).comp (L i)))
    (lower : ∀ i j, j < i → ∀ x, T i (L j x) = 0) :
    ∑ i, finrank K (U i) ≤ finrank K V := by
  classical
  let E : (∀ i, U i) →ₗ[K] V := ∑ i, (L i).comp (LinearMap.proj i)
  have hinj : Function.Injective E := by
    apply (injective_iff_map_eq_zero E).2
    intro x hx
    by_contra hne
    let s := univ.filter fun i => x i ≠ 0
    have hs : s.Nonempty := by
      by_contra hempty
      apply hne
      funext i
      by_contra hi
      exact hempty ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    let m := s.max' hs
    have hm : x m ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
    apply hm
    apply top m
    rw [map_zero, LinearMap.comp_apply]
    have he : ∑ i, L i (x i) = 0 := by
      simpa [E, LinearMap.sum_apply] using hx
    have hz := congrArg (T m) he
    rw [map_sum, map_zero, sum_eq_single m] at hz
    · exact hz
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · exact lower m j h _
      · have hj0 : x j = 0 := by
          by_contra hn
          exact (not_le_of_gt h) (le_max' s j (mem_filter.mpr ⟨mem_univ _, hn⟩))
        rw [hj0, map_zero, map_zero]
    · simp
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi_fintype] at h
  exact h

/-- The commutator comparison permits a smaller global debit on one factor. -/
theorem singleContact {D σ δ A : ℕ} (h : 3 * σ ≤ 4 * (δ - D)) (hd : D ≤ δ)
    (hlow : δ ≤ 3 * A + D) : 3 * σ ≤ 4 * (δ - D) ∧ σ ≤ δ + (A - D) := by
  omega

/-- The fixed and final charges are added only once per rate. -/
theorem bills :
    (12315209018934305017914168428743102495 : ℕ) + 138860321007403583304788923587037263750 ≤
      154095187621958656428822154526901524485 ∧
    (10585656407878920430449506528157198584 : ℕ) + 143176916919286038307176181290199572874 ≤
      154095187621958656428822154526901524485 ∧
    2^30 + 1 - 322483511 = (751258314 : ℕ) ∧
    2^30 + 1 - 214600000 = (859141825 : ℕ) := by decide

#print axioms scaled
#print axioms triangular
#print axioms singleContact
#print axioms bills

end ProximityGap.McaSeparant
