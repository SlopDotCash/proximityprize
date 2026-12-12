/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank increments and simultaneous coefficient charges for Taylor layers

The local input is an order constraint on each nonzero coefficient of a
relation modulo the earlier layers. The linear algebra here gives the rank
increment in (3) of simultaneous-rank.md and stacks the retained parts of
the maps over an arbitrary finite grid. The derivation of the order constraints
from the polynomial substitution and the translation argument identifying the
retained images are separate.
-/

namespace ProximityGap.TaylorLayerRank

open Module

variable {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Fintype I] [Fintype J]

/-- Coefficients of a family of polynomials of prescribed strict degree bounds. -/
abbrev Coeff (K : Type*) (width : I → ℕ) := ∀ i, Fin (width i) → K

theorem coeff_finrank (width : I → ℕ) :
    finrank K (Coeff K width) = ∑ i, width i := by
  unfold Coeff
  rw [finrank_pi_fintype]
  simp only [finrank_pi, Fintype.card_fin]

/-- An initial segment of each new coefficient is independent modulo the
earlier image if every relation kills that segment. -/
theorem increment (old full : Submodule K W) (width : I → ℕ)
    (addLayer : Coeff K width →ₗ[K] W)
    (hsub : old ≤ full) (hnew : LinearMap.range addLayer ≤ full)
    (hrel : ∀ a, addLayer a ∈ old → ∀ i j, a i j = 0) :
    finrank K old + ∑ i, width i ≤ finrank K full := by
  have hz : ∀ a, addLayer a ∈ old → a = 0 :=
    fun a ha => funext fun i => funext fun j => hrel a ha i j
  have inj : Function.Injective addLayer := by
    intro a b h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub, h, sub_self]
    exact old.zero_mem
  have disj : Disjoint old (LinearMap.range addLayer) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ha ⟨a, rfl⟩
    rw [hz a ha, map_zero]
  rw [← coeff_finrank (K := K) width, ← LinearMap.finrank_range_of_inj inj,
      ← Submodule.finrank_sup_add_finrank_inf_eq, disj.eq_bot, finrank_bot, add_zero]
  exact Submodule.finrank_mono (sup_le hsub hnew)

/-- The two backward-coordinate constraints and the invariant weight constraint.
Setting the third bound to zero recovers the basic height. -/
def height (b c r extra : ℕ) : ℕ :=
  max ((b + 4) / 5) (max ((b + r + 3 - c) / 4) extra)

theorem height_le_iff (b c r extra s : ℕ) :
    height b c r extra ≤ s ↔ b ≤ 5*s ∧ b+r ≤ 4*s+c ∧ extra ≤ s := by
  unfold height
  omega

/-- A layer indexed by derivative monomials, with contact requirement b,
last degree cap c and actual last exponents r. For the weight refinement
take extra i = m + h i - (t + W) in natural subtraction. -/
theorem layer_rank (old full : Submodule K W) (b c : ℕ) (r extra : I → ℕ)
    (addLayer : Coeff K (fun i => height b c (r i) (extra i)) →ₗ[K] W)
    (hsub : old ≤ full) (hnew : LinearMap.range addLayer ≤ full)
    (hrel : ∀ a, addLayer a ∈ old → ∀ i j, a i j ≠ 0 →
      b ≤ 5*j.val ∧ b+r i ≤ 4*j.val+c ∧ extra i ≤ j.val) :
    finrank K old + ∑ i, height b c (r i) (extra i) ≤ finrank K full := by
  apply increment old full _ addLayer hsub hnew
  intro a ha i j
  by_contra h
  exact (Nat.not_le.mpr j.isLt) ((height_le_iff ..).mpr (hrel a ha i j h))

/-- Stacking local tests costs at most the sum of the retained image
dimensions plus the dimension of the discarded global coefficients once.
The local rank allowances may vary from site to site. -/
theorem simultaneous (old : J → Submodule K W) (bound saving : J → ℕ)
    (hlocal : ∀ j, finrank K (old j) + saving j ≤ bound j)
    (width : I → ℕ) (project : V →ₗ[K] Coeff K width)
    (discard : Coeff K width →ₗ[K] (J → W)) (retain : V →ₗ[K] (J → W))
    (hret : ∀ v j, retain v j ∈ old j) :
    finrank K (LinearMap.range (retain + discard.comp project)) + ∑ j, saving j ≤
      ∑ j, bound j + ∑ i, width i := by
  let stack : (∀ j, old j) →ₗ[K] (J → W) :=
    { toFun := fun f j => (f j : W)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hr : LinearMap.range retain ≤ LinearMap.range stack := by
    rintro _ ⟨v, rfl⟩
    exact ⟨fun j => ⟨retain v j, hret v j⟩, rfl⟩
  have hsub : LinearMap.range (retain + discard.comp project) ≤
      LinearMap.range stack ⊔ LinearMap.range discard :=
    (LinearMap.range_add_le ..).trans
      (sup_le_sup hr (LinearMap.range_comp_le_range project discard))
  have h := (Submodule.finrank_mono hsub).trans
    ((Submodule.finrank_add_le_finrank_add_finrank ..).trans
      (Nat.add_le_add stack.finrank_range_le discard.finrank_range_le))
  rw [finrank_pi_fintype, coeff_finrank] at h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlocal j)
  rw [Finset.sum_add_distrib] at hsum
  omega

/-- Uniform finite-width estimate, in additive form to avoid signed subtraction.
Index I runs over the discarded monomials. The width of each global
coefficient is charged once and its prefix height is credited at every site.
For a relation it suffices to control the layer of largest active index,
as earlier layers may contaminate lower coefficients. -/
theorem simultaneous_layer_rank
    (old full : J → Submodule K W) (R c : ℕ) (level b r extra width : I → ℕ)
    (prefixMap : J → Coeff K (fun i => height (b i) c (r i) (extra i)) →ₗ[K] W)
    (hfull : ∀ j, finrank K (full j) ≤ R)
    (hsub : ∀ j, old j ≤ full j)
    (hnew : ∀ j, LinearMap.range (prefixMap j) ≤ full j)
    (hrel : ∀ j a, prefixMap j a ∈ old j → ∀ i,
      (∀ k, a k ≠ 0 → level k ≤ level i) → ∀ u, a i u ≠ 0 →
      b i ≤ 5*u.val ∧ b i+r i ≤ 4*u.val+c ∧ extra i ≤ u.val)
    (project : V →ₗ[K] Coeff K width)
    (discard : Coeff K width →ₗ[K] (J → W)) (retain : V →ₗ[K] (J → W))
    (hret : ∀ v j, retain v j ∈ old j) :
    finrank K (LinearMap.range (retain + discard.comp project)) +
      Fintype.card J * (∑ i, height (b i) c (r i) (extra i)) ≤
      Fintype.card J * R + ∑ i, width i := by
  classical
  let gain := ∑ i, height (b i) c (r i) (extra i)
  have hlocal : ∀ j, finrank K (old j) + gain ≤ R := by
    intro j
    refine le_trans (increment (old j) (full j) _ (prefixMap j)
      (hsub j) (hnew j) ?_) (hfull j)
    intro a ha i u
    by_contra hu
    let active := Finset.univ.filter fun k => a k ≠ 0
    have hi : i ∈ active := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun he => hu (congrFun he u)⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image active level ⟨i, hi⟩
    have hn := (Finset.mem_filter.mp hk).2
    apply hn
    funext v
    by_contra hv
    have ht := hrel j a ha k
      (fun l hl => hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)) v hv
    exact (Nat.not_le.mpr v.isLt) ((height_le_iff ..).mpr ht)
  have hs := simultaneous old (fun _ => R) (fun _ => gain)
    hlocal width project discard retain hret
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, gain] using hs

#print axioms simultaneous_layer_rank
#print axioms layer_rank
#print axioms simultaneous

end ProximityGap.TaylorLayerRank
