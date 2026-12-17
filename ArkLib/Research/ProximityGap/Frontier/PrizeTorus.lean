/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic

/-!
# Intersection dimensions along a finite linear orbit

An algebraic maximum principle for supermodular functions replaces positive
Hermitian projections. The characteristic is unrestricted. The cyclotomic
specialization and the split-field applications are written in `pp26-torus.md`.
-/
set_option autoImplicit false
noncomputable section

namespace ArkLib.ProximityGap.Frontier.PrizeTorus
open Module Submodule Finset

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
  [FiniteDimensional F E]

/-- A bounded supermodular function has an invariant maximizer. Rank is used
only to choose a largest-dimensional maximizer; no positivity on the field is used. -/
theorem supermodular_maximum {I : Type*}
    (T : I → (E ≃ₗ[F] E)) (f : Submodule F E → ℤ)
    (hbdd : ∃ b : ℤ, ∀ W, f W ≤ b)
    (hsuper : ∀ U W, f U + f W ≤ f (U ⊔ W) + f (U ⊓ W))
    (hinv : ∀ i W, f (W.map (T i).toLinearMap) = f W) :
    ∃ W, (∀ i, W.map (T i).toLinearMap = W) ∧ ∀ U, f U ≤ f W := by
  classical
  obtain ⟨m, ⟨W₀, hW₀⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W, f W = z)
    (by obtain ⟨b, hb⟩ := hbdd; exact ⟨b, fun z ⟨W, hW⟩ => hW ▸ hb W⟩)
    ⟨f ⊥, ⊥, rfl⟩
  have hm' (W : Submodule F E) : f W ≤ m := hm _ ⟨W, rfl⟩
  obtain ⟨r, ⟨W, hW, hr⟩, hmaxr⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ W : Submodule F E, f W = m ∧ (finrank F W : ℤ) = z)
    (by
      refine ⟨finrank F E, ?_⟩
      rintro z ⟨W, _, rfl⟩
      exact_mod_cast Submodule.finrank_le W)
    ⟨finrank F W₀, W₀, hW₀, rfl⟩
  refine ⟨W, ?_, fun U => hW ▸ hm' U⟩
  intro i
  let W' := W.map (T i).toLinearMap
  have hW' : f W' = m := (hinv i W).trans hW
  have hs := hsuper W W'
  have hsup : f (W ⊔ W') = m := by
    have := hm' (W ⊓ W')
    have := hm' (W ⊔ W')
    omega
  have hrank : finrank F ↥(W ⊔ W') ≤ finrank F W := by
    have h := hmaxr _ ⟨W ⊔ W', hsup, rfl⟩
    rw [← hr] at h
    exact_mod_cast h
  have heq : W = W ⊔ W' := Submodule.eq_of_le_of_finrank_le le_sup_left hrank
  have hle : W' ≤ W := heq.symm ▸ le_sup_right
  apply Submodule.eq_of_le_of_finrank_le hle
  exact (T i).finrank_map_eq W |>.ge

/-- Intersection dimension is supermodular in either input. -/
theorem intersection_supermodular (U W V : Submodule F E) :
    finrank F ↥(U ⊓ V) + finrank F ↥(W ⊓ V) ≤
      finrank F ↥((U ⊔ W) ⊓ V) + finrank F ↥((U ⊓ W) ⊓ V) := by
  have hle : (U ⊓ V) ⊔ (W ⊓ V) ≤ (U ⊔ W) ⊓ V :=
    sup_le (inf_le_inf le_sup_left le_rfl) (inf_le_inf le_sup_right le_rfl)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ V) (W ⊓ V)
  have hi : (U ⊓ V) ⊓ (W ⊓ V) = (U ⊓ W) ⊓ V := by
    ext x
    simp only [Submodule.mem_inf]
    tauto
  rw [hi] at hd
  have := Submodule.finrank_mono hle
  omega

variable {G : Type*} [Group G] [Fintype G]

/-- Total intersection dimension, including multiplicities greater than one. -/
def orbitMass (ρ : G →* (E ≃ₗ[F] E)) (U V : Submodule F E) : ℤ :=
  ∑ g : G, (finrank F ↥(U ⊓ V.map (ρ g).toLinearMap) : ℤ)

omit [FiniteDimensional F E] [Fintype G] in
private theorem translate_mul (ρ : G →* (E ≃ₗ[F] E))
    (g h : G) (V : Submodule F E) :
    V.map (ρ (g*h)).toLinearMap =
      (V.map (ρ h).toLinearMap).map (ρ g).toLinearMap := by
  rw [map_mul]
  exact Submodule.map_comp _ _ _

omit [FiniteDimensional F E] in
/-- The orbit sum is invariant under translating its first input. -/
theorem orbitMass_invariant (ρ : G →* (E ≃ₗ[F] E))
    (h : G) (U V : Submodule F E) :
    orbitMass ρ (U.map (ρ h).toLinearMap) V = orbitMass ρ U V := by
  unfold orbitMass
  trans ∑ g : G, (finrank F ↥(U.map (ρ h).toLinearMap ⊓
    V.map (ρ (h*g)).toLinearMap) : ℤ)
  · exact (Equiv.sum_comp (Equiv.mulLeft h) _).symm
  apply Finset.sum_congr rfl
  intro g _
  rw [translate_mul, ← Submodule.map_inf _ (ρ h).injective]
  exact_mod_cast (ρ h).finrank_map_eq (U ⊓ V.map (ρ g).toLinearMap)

omit [FiniteDimensional F E] in
/-- A fixed first subspace has a constant intersection dimension along the orbit. -/
theorem orbitMass_fixed (ρ : G →* (E ≃ₗ[F] E))
    (W V : Submodule F E)
    (hW : ∀ g, W.map (ρ g).toLinearMap = W) :
    orbitMass ρ W V = Fintype.card G * (finrank F ↥(W ⊓ V) : ℤ) := by
  unfold orbitMass
  have hi (g : G) :
      (finrank F ↥(W ⊓ V.map (ρ g).toLinearMap) : ℤ) =
        (finrank F ↥(W ⊓ V) : ℤ) := by
    have heq : W ⊓ V.map (ρ g).toLinearMap = (W ⊓ V).map (ρ g).toLinearMap := by
      rw [Submodule.map_inf _ (ρ g).injective, hW g]
    rw [heq]
    exact_mod_cast (ρ g).finrank_map_eq (W ⊓ V)
  simp_rw [hi]
  simp

/-- It suffices to check normalized intersection bounds on invariant subspaces.
This is meaningful even for a fully split representation in finite characteristic. -/
theorem orbitMass_le_of_invariant_balance
    (ρ : G →* (E ≃ₗ[F] E)) (V : Submodule F E) (a b : ℕ)
    (hbalance : ∀ W : Submodule F E,
      (∀ g, W.map (ρ g).toLinearMap = W) →
      b * finrank F ↥(W ⊓ V) ≤ a * finrank F W)
    (U : Submodule F E) :
    (b : ℤ) * orbitMass ρ U V ≤
      (Fintype.card G : ℤ) * a * finrank F U := by
  let f : Submodule F E → ℤ := fun W =>
    b * orbitMass ρ W V - (Fintype.card G : ℤ) * a * finrank F W
  have hbound (W : Submodule F E) :
      orbitMass ρ W V ≤ (Fintype.card G : ℤ) * finrank F V := by
    calc
      orbitMass ρ W V ≤ ∑ g : G, (finrank F V : ℤ) := by
        apply Finset.sum_le_sum
        intro g _
        have ht := Submodule.finrank_mono
          (inf_le_right : W ⊓ V.map (ρ g).toLinearMap ≤ V.map (ρ g).toLinearMap)
        rw [(ρ g).finrank_map_eq] at ht
        exact_mod_cast ht
      _ = _ := by simp
  have hsuper (W Z : Submodule F E) : f W + f Z ≤ f (W ⊔ Z) + f (W ⊓ Z) := by
    have hs : orbitMass ρ W V + orbitMass ρ Z V ≤
        orbitMass ρ (W ⊔ Z) V + orbitMass ρ (W ⊓ Z) V := by
      unfold orbitMass
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro g _
      exact_mod_cast intersection_supermodular W Z (V.map (ρ g).toLinearMap)
    have hd : (finrank F ↥(W ⊔ Z) : ℤ) + finrank F ↥(W ⊓ Z) =
        finrank F W + finrank F Z := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq W Z
    dsimp [f]
    have hd' := congrArg (fun z : ℤ => (Fintype.card G : ℤ) * a * z) hd
    nlinarith only [hd', mul_le_mul_of_nonneg_left hs (show (0 : ℤ) ≤ b by positivity)]
  obtain ⟨W, hW, hmax⟩ := supermodular_maximum (fun g => ρ g) f
    (by
      refine ⟨(b : ℤ) * Fintype.card G * finrank F V, ?_⟩
      intro W
      dsimp [f]
      have := mul_le_mul_of_nonneg_left (hbound W) (show (0 : ℤ) ≤ b by positivity)
      have : (0 : ℤ) ≤ (Fintype.card G : ℤ) * a * finrank F W := by positivity
      nlinarith)
    hsuper
    (by
      intro g W
      dsimp [f]
      rw [orbitMass_invariant, (ρ g).finrank_map_eq])
  have hzero : f W ≤ 0 := by
    have hb : (b : ℤ) * finrank F ↥(W ⊓ V) ≤ (a : ℤ) * finrank F W := by
      exact_mod_cast hbalance W hW
    dsimp [f]
    rw [orbitMass_fixed ρ W V hW]
    nlinarith [mul_le_mul_of_nonneg_left hb
      (show (0 : ℤ) ≤ Fintype.card G by positivity)]
  have := (hmax U).trans hzero
  dsimp [f] at this
  linarith

/-- In an irreducible representation of dimension D, total intersection mass
is at most |G| dim(U) dim(V) / D, over any field. -/
theorem orbitMass_irreducible
    (ρ : G →* (E ≃ₗ[F] E))
    (hirr : ∀ W : Submodule F E,
      (∀ g, W.map (ρ g).toLinearMap = W) → W = ⊥ ∨ W = ⊤)
    (U V : Submodule F E) :
    (finrank F E : ℤ) * orbitMass ρ U V ≤
      (Fintype.card G : ℤ) * finrank F U * finrank F V := by
  have h := orbitMass_le_of_invariant_balance ρ V
    (finrank F V) (finrank F E) (fun W hW => ?_) U
  · nlinarith [h]
  · rcases hirr W hW with rfl | rfl
    · simp
    · rw [top_inf_eq]
      simp [mul_comm]

/-- The denominator can be the smallest dimension of a nonzero invariant
subspace. This also covers reducible primitive regular representations. -/
theorem orbitMass_minimal_dimension
    (ρ : G →* (E ≃ₗ[F] E)) (d : ℕ)
    (hmin : ∀ W : Submodule F E,
      (∀ g, W.map (ρ g).toLinearMap = W) → W ≠ ⊥ → d ≤ finrank F W)
    (U V : Submodule F E) :
    (d : ℤ) * orbitMass ρ U V ≤
      (Fintype.card G : ℤ) * finrank F U * finrank F V := by
  have h := orbitMass_le_of_invariant_balance ρ V (finrank F V) d
    (fun W hW => ?_) U
  · nlinarith [h]
  · by_cases hz : W = ⊥
    · subst W; simp
    · have hi := Submodule.finrank_mono (inf_le_right : W ⊓ V ≤ V)
      have hd := hmin W hW hz
      nlinarith

/-- The invariant balance test is necessary as well as sufficient. -/
theorem orbitMass_balance_iff
    (ρ : G →* (E ≃ₗ[F] E)) (V : Submodule F E) (a b : ℕ) :
    (∀ U : Submodule F E, (b : ℤ) * orbitMass ρ U V ≤
      (Fintype.card G : ℤ) * a * finrank F U) ↔
    (∀ W : Submodule F E, (∀ g, W.map (ρ g).toLinearMap = W) →
      b * finrank F ↥(W ⊓ V) ≤ a * finrank F W) := by
  constructor
  · intro h W hW
    have hw := h W
    rw [orbitMass_fixed ρ W V hW] at hw
    have hp : (0 : ℤ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    have he : (Fintype.card G : ℤ) * ((b : ℤ) * finrank F ↥(W ⊓ V)) ≤
        (Fintype.card G : ℤ) * ((a : ℤ) * finrank F W) := by nlinarith [hw]
    exact_mod_cast (le_of_mul_le_mul_left he hp)
  · intro h U
    exact orbitMass_le_of_invariant_balance ρ V a b h U

set_option format.width 240
#print axioms supermodular_maximum
#print axioms intersection_supermodular
#print axioms orbitMass_le_of_invariant_balance
#print axioms orbitMass_irreducible
#print axioms orbitMass_minimal_dimension
#print axioms orbitMass_balance_iff
end ArkLib.ProximityGap.Frontier.PrizeTorus
