/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaForcedCount

/-! # Rank cost of a supported deformation

For each pair separately, cancel the leading coefficients of its
difference. Each dimension beyond the first saves one root. -/

set_option autoImplicit false
open Polynomial Finset Code
open scoped NNReal ENNReal

namespace ProximityGap.McaForcedVandermonde
variable {F I J M : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype I] [LinearOrder J] [AddCommGroup M] [Module F M]

omit [Fintype F] [DecidableEq F] in
/-- A nonzero polynomial in the image can be chosen with degree plus
the rank of the image at most one more than the degree bound. -/
theorem short_image (φ : M →ₗ[F] F[X]) {k : ℕ}
    (hd : ∀ u, (φ u).natDegree ≤ k) (hr : 0 < Module.finrank F (LinearMap.range φ)) :
    ∃ u, φ u ≠ 0 ∧ (φ u).natDegree + Module.finrank F (LinearMap.range φ) ≤ k + 1 := by
  let V := LinearMap.range φ
  let r := Module.finrank F V - 1
  let T : V →ₗ[F] (Fin r → F) :=
    { toFun := fun f i => (f : F[X]).coeff (k-i.val)
      map_add' := by intro f g; ext i; simp
      map_smul' := by intro c f; ext i; simp }
  have hk : LinearMap.ker T ≠ ⊥ := by
    intro h
    have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Module.finrank_fin_fun] at hi
    change Module.finrank F (LinearMap.range φ) ≤ Module.finrank F (LinearMap.range φ) - 1 at hi
    omega
  obtain ⟨g,hg,hne⟩ := (Submodule.ne_bot_iff _).mp hk
  obtain ⟨u,hu⟩ := g.property
  have hn : φ u ≠ 0 := fun e => hne (Subtype.ext (hu.symm.trans e))
  refine ⟨u, hn, ?_⟩
  have hb := hd u
  by_contra! h
  have hj : k - (φ u).natDegree < r := by
    change k - (φ u).natDegree < Module.finrank F (LinearMap.range φ) - 1
    omega
  have hz := congrFun (LinearMap.mem_ker.mp hg) ⟨_,hj⟩
  change (g : F[X]).coeff (k - (k - (φ u).natDegree)) = 0 at hz
  rw [← hu, Nat.sub_sub_self hb, coeff_natDegree] at hz
  exact leadingCoeff_ne_zero.mpr hn hz

open Classical in
/-- Forced external collisions, common physical hits and independent
directions for each pair all draw on the same degree budget. -/
theorem rank_budget (D : I ↪ F) (L : Finset J) (f : J → M →ₗ[F] F[X])
    (y : M → I → F) (δ : ℝ≥0) {k : ℕ} (hk : 0 < k)
    (hq : Nat.card F < 2^256)
    (hd : ∀ u, ∀ i ∈ L, (f i u).natDegree ≤ k)
    (ha : ∀ u, ∀ i ∈ L, ∃ S : Finset I,
      (1-δ)*Fintype.card I ≤ (S.card : ℝ≥0) ∧ k < S.card ∧
      ∀ x ∈ S, y u x = (f i u).eval (D x))
    (hsafe : ∀ v w : I → F,
      (univ.filter (mcaEvent (F:=F) (ReedSolomon.code D k : Set (I → F)) δ v w)).card ≤
        Nat.card F / 2^128)
    (S : J × J → Finset I)
    (hs : ∀ e ∈ edges L, ∀ x ∈ S e, ∀ u,
      (f e.1 u).eval (D x) = (f e.2 u).eval (D x))
    (hr : ∀ e ∈ edges L, 0 < Module.finrank F (LinearMap.range (f e.1 - f e.2))) :
    (Fintype.card F - Fintype.card I) * (L.card - Nat.card F / 2^128) +
      (∑ e ∈ edges L, (S e).card) +
      (∑ e ∈ edges L, Module.finrank F (LinearMap.range (f e.1 - f e.2))) ≤
        (edges L).card * (k + 1) := by
  classical
  have get (e : J × J) (he : e ∈ edges L) :
      ∃ u, (f e.1 - f e.2) u ≠ 0 ∧ ((f e.1 - f e.2) u).natDegree +
        Module.finrank F (LinearMap.range (f e.1 - f e.2)) ≤ k + 1 := by
    refine short_image _ (fun u => ?_) (hr e he)
    obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp (mem_filter.mp he).1
    exact (natDegree_sub_le ..).trans (max_le (hd u _ h₁) (hd u _ h₂))
  choose! u hn hu using get
  let G := fun e : J × J => (f e.1 - f e.2) (u e)
  have ht := simultaneous_budget D L f y δ hk hq hd ha hsafe G S hn
    (fun e he x hx => by simp only [G, LinearMap.sub_apply, eval_sub, hs e he x hx, sub_self])
    (fun e _ z _ hz => by simp only [G, LinearMap.sub_apply, eval_sub, hz, sub_self])
  refine (Nat.add_le_add_right ht _).trans ?_
  rw [← sum_add_distrib]
  exact (sum_le_sum hu).trans (by rw [sum_const, smul_eq_mul])

#print axioms short_image
#print axioms rank_budget
end ProximityGap.McaForcedVandermonde
