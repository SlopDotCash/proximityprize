/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Data.Finset.QueryCount
public import ArkLib.Data.Probability.Instances
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Soundness

/-!
# Out-of-domain collisions in WHIR

Contract the multilinear extension on a powers point. Distinct close words
give distinct univariate polynomials, so each unordered pair collides on
at most the degree of their difference. The finite count also applies
when the claimed dimension exceeds the domain size.
-/

@[expose] public section

namespace Whir.Spec

open Finset LinearMvExtension OracleComp
open scoped NNReal ENNReal

variable {F : Type} [Field F] {n m : ℕ}

/-- On a codeword, the evaluation used by the out-of-domain test recovers
the Reed–Solomon representative evaluated at the same field element. -/
theorem eval_codewordMle (D : Domain.SmoothCosetFftDomain n F)
    {u : Fin (2 ^ n) → F} (hu : u ∈ ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m))
    (z : F) :
    (codewordMle D m u).eval (powPoint m z) =
      (ReedSolomon.toPolynomial ⟨u, hu⟩).eval z := by
  rw [codewordMle, dite_eq_left hu]
  -- The original representative was selected with classical equality on the grid.
  rw [Subsingleton.elim (fun a b : Fin (2 ^ n) ↦ Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin (2 ^ n)))]
  refine (eval_powAlgHom _ z).symm.trans ?_
  have hc := powContraction_linearMvExtensionLMap (m := m)
    (ReedSolomon.toPolynomialLT (domain := (D : Fin (2 ^ n) ↪ F)) ⟨u, hu⟩)
  rw [LinearMap.comp_apply, linearMvExtensionLMap_apply, powContraction_apply] at hc
  rw [hc]
  rfl

variable [Fintype F]

open Classical in
/-- Count the challenges at which a pair of distinct nearby words collides. -/
theorem card_oodCollision_le (D : Domain.SmoothCosetFftDomain n F) (m : ℕ)
    (f : Fin (2 ^ n) → F) (δ : ℝ≥0) :
    (univ.filter (OodCollision D m f δ)).card ≤
      (Code.closeCodewordsRel
        (ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m) :
          Set (Fin (2 ^ n) → F)) f δ).ncard.choose 2 * (2 ^ m - 1) := by
  let C : Set (Fin (2 ^ n) → F) := ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m)
  let L := Code.closeCodewordsRel C f δ
  let T := (Set.toFinite L).toFinset
  let a := fun (u : Fin (2 ^ n) → F) (z : F) ↦ (codewordMle D m u).eval (powPoint m z)
  let bad := fun (s : Finset (Fin (2 ^ n) → F)) (z : F) ↦ ∀ x ∈ s, ∀ y ∈ s, a x z = a y z
  change _ ≤ L.ncard.choose 2 * _
  rw [Set.ncard_eq_toFinset_card L (Set.toFinite L), ← card_powersetCard]
  refine le_trans ?_ (card_filter_exists_le (T.powersetCard 2) bad ?_)
  · refine card_le_card fun z hz ↦ ?_
    obtain ⟨x, hx, y, hy, hne, hxy⟩ := (mem_filter.mp hz).2
    refine mem_filter.mpr ⟨mem_univ _, {x, y}, mem_powersetCard.mpr ?_, ?_⟩
    · exact ⟨insert_subset ((Set.toFinite L).mem_toFinset.mpr hx)
        (singleton_subset_iff.mpr ((Set.toFinite L).mem_toFinset.mpr hy)), card_pair hne⟩
    · change a x z = a y z at hxy
      simp only [bad, mem_insert, mem_singleton]
      rintro u (rfl | rfl) v (rfl | rfl) <;> simp [hxy]
  · intro s hs
    obtain ⟨x, y, hne, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
    have close : ∀ {u}, u ∈ T → u ∈ C :=
      fun {_} hu ↦ Code.closeCodewordsRel_subset_code (C := C) δ f
        ((Set.toFinite L).mem_toFinset.mp hu)
    have hx : x ∈ C := close ((mem_powersetCard.mp hs).1 (by simp : x ∈ ({x, y} : Finset _)))
    have hy : y ∈ C := close ((mem_powersetCard.mp hs).1 (by simp : y ∈ ({x, y} : Finset _)))
    let p := ReedSolomon.toPolynomial (domain := (D : Fin (2 ^ n) ↪ F)) (deg := 2 ^ m) ⟨x, hx⟩
    let q := ReedSolomon.toPolynomial (domain := (D : Fin (2 ^ n) ↪ F)) (deg := 2 ^ m) ⟨y, hy⟩
    have hpq : p - q ≠ 0 := by
      intro eq
      apply hne
      funext i
      have e := congrArg (Polynomial.eval (D i)) (sub_eq_zero.mp eq)
      have ev : ∀ u : ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m),
          (ReedSolomon.toPolynomial u).eval (D i) = u.val i :=
        fun u ↦ ReedSolomon.toPolynomial_eval_at_domain
          (domain := (D : Fin (2 ^ n) ↪ F)) (i := i) (c := u)
      exact (ev ⟨x, hx⟩).symm.trans (e.trans (ev ⟨y, hy⟩))
    have hdeg : (p - q).natDegree < 2 ^ m :=
      (Polynomial.natDegree_lt_iff_degree_lt hpq).mpr
        ((Polynomial.degree_sub_le p q).trans_lt (max_lt
          (ReedSolomon.toPolynomial_lt_deg _) (ReedSolomon.toPolynomial_lt_deg _)))
    refine le_trans ?_ (le_trans (Multiset.toFinset_card_le (p - q).roots)
      ((Polynomial.card_roots' _).trans (Nat.le_sub_one_of_lt hdeg)))
    apply card_le_card
    intro z hz
    have he := (mem_filter.mp hz).2 x (by simp) y (by simp)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpq, Polynomial.IsRoot.def,
      Polynomial.eval_sub, sub_eq_zero]
    simpa only [a, eval_codewordMle D hx, eval_codewordMle D hy] using he

private theorem pair_charge {M q : ℕ} {ℓ : ℝ≥0} (hm : (M : ℝ) ≤ ℓ)
    (hq : 0 < q) (m : ℕ) :
    (↑(M.choose 2 * (2 ^ m - 1)) : ℝ≥0∞) / q ≤
      ↑(2 ^ m * ℓ ^ 2 / (2 * q) : ℝ≥0) := by
  have q0 : (q : ℝ≥0) ≠ 0 := by positivity
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast q, ← ENNReal.coe_div q0,
    ENNReal.coe_le_coe]
  rw [div_mul_eq_div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ (by norm_num : (0 : ℝ≥0) < 2)]
  have ch : M.choose 2 * 2 ≤ M ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_mul_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have p : M.choose 2 * (2 ^ m - 1) * 2 ≤ 2 ^ m * M ^ 2 := by
    rw [mul_comm (M.choose 2), mul_assoc]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ch
  have h' : (M : ℝ≥0) ≤ ℓ := by exact_mod_cast hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2)
    (by positivity : (0 : ℝ≥0) ≤ 2 ^ m))
  exact_mod_cast p

/-- The collision probability is bounded by the list-size budget at every
ambient dimension, including dimensions beyond the domain. -/
theorem oodCollision_probability [SampleableType F] (D : Domain.SmoothCosetFftDomain n F)
    (m : ℕ) (δ ℓ : ℝ≥0)
    (hlist : Code.IsListDecodable
      (ReedSolomon.code (D : Fin (2 ^ n) ↪ F) (2 ^ m) : Set (Fin (2 ^ n) → F)) δ ℓ)
    (f : Fin (2 ^ n) → F) :
    Pr{let z ← $ᵗ F}[OodCollision D m f δ z] ≤ (outOfDomainError F m ℓ : ℝ≥0) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  exact (ENNReal.div_le_div_right (Nat.cast_le.mpr (card_oodCollision_le D m f δ)) _).trans
    (pair_charge ((Code.isListDecodable_iff_forall_ncard_le.mp hlist f).2)
      Fintype.card_pos m)

end Whir.Spec
