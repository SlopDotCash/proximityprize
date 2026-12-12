/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Transporting a cubic locator list to a smooth coset

For a subgroup of order `h * m`, enumerate the site in row `i`, column `j`
by the generator exponent `i + m * j`. Raising the site to the power `h`
then depends only on its row. A dilation of the input variable and a
permutation of coordinates preserve the degree bound and all error counts.
-/

namespace ProximityGap.CubicCoset

open Finset Polynomial

variable {I J F : Type} [Field F] [Fintype I]

/-- Normalize a coset and index its points by the fibres of a power map.
The supplied enumeration suffices to establish finiteness of the subgroup. -/
theorem coordinates (D : I ↪ F) (H : Subgroup Fˣ) (sites : I ≃ H) (c : F)
    (hsite : ∀ i, D i = c * ((sites i : Fˣ) : F))
    {h m : ℕ} (hn : Fintype.card I = h * m) :
    ∃ (ζ : F), IsPrimitiveRoot ζ m ∧
      ∃ (D0 : Fin m × Fin h ↪ F) (e : I ≃ Fin m × Fin h),
        (∀ i j, D0 (i, j)^h = ζ^i.val) ∧ ∀ i, D i = c * D0 (e i) := by
  let : Fintype H := Fintype.ofEquiv I sites
  have hcard : Fintype.card H = h * m := (Fintype.card_congr sites).symm.trans hn
  have hpos : 0 < h * m := hcard ▸ Fintype.card_pos
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
  have hroot : IsPrimitiveRoot g (h * m) := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    rw [hg, Nat.card_eq_fintype_card, hcard]
  let idx : Fin m × Fin h ≃ Fin (h * m) := (Equiv.prodComm _ _).trans finProdFinEquiv
  let point (ij : Fin m × Fin h) := g ^ (idx ij).val
  let powers : Fin m × Fin h ≃ H := Equiv.ofBijective point
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j he => idx.injective (Fin.ext (hroot.pow_inj (idx i).isLt (idx j).isLt he)),
        by rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]⟩)
  let emb : H →* F := (Units.coeHom F).comp H.subtype
  have inj : Function.Injective emb := Units.val_injective.comp Subtype.val_injective
  let D0 : Fin m × Fin h ↪ F := ⟨fun ij => emb (powers ij), inj.comp powers.injective⟩
  have hprimitive := hroot.map_of_injective inj
  refine ⟨emb g ^ h, IsPrimitiveRoot.pow hpos hprimitive rfl,
    D0, sites.trans powers.symm, ?_, ?_⟩
  · intro i j
    change emb (g ^ (i.val + m * j.val)) ^ h = (emb g ^ h) ^ i.val
    rw [map_pow, ← pow_mul, Nat.add_mul, Nat.mul_comm i.val h, pow_add,
      show m * j.val * h = h * m * j.val by ac_rfl,
      pow_mul (emb g) (h * m), hprimitive.pow_eq_one, one_pow, mul_one, pow_mul]
  · intro i
    rw [hsite]
    exact congrArg (fun x => c * emb x) (powers.apply_symm_apply (sites i)).symm

variable [DecidableEq F]

/-- Transfer an entire scalar list, preserving cardinality and the error bound. -/
theorem transport [Fintype J] (D : I ↪ F) (D0 : J ↪ F) (e : I ≃ J)
    (c : F) (hc : c ≠ 0) (scale : ∀ i, D i = c * D0 (e i))
    {k errors count : ℕ} (w : J → F) (words : Finset (J → F))
    (hcount : count ≤ words.card)
    (valid : ∀ v ∈ words, (∃ P : F[X], P.natDegree < k ∧ ∀ x, v x = P.eval (D0 x)) ∧
      (univ.filter fun x => v x ≠ w x).card ≤ errors) :
    ∃ (w' : I → F) (words' : Finset (I → F)),
      count ≤ words'.card ∧
      ∀ v ∈ words', (∃ P : F[X], P.natDegree < k ∧ ∀ x, v x = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w' x).card ≤ errors := by
  let pull : (J → F) ↪ (I → F) :=
    ⟨fun v i => v (e i), fun v u he => funext fun j => by
      simpa using congrFun he (e.symm j)⟩
  refine ⟨pull w, words.map pull, by rwa [card_map], ?_⟩
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
  obtain ⟨⟨P, hP, evalP⟩, herr⟩ := valid u hu
  constructor
  · refine ⟨P.comp (C c⁻¹ * X), ?_, ?_⟩
    · rwa [natDegree_comp, natDegree_C_mul_X _ (inv_ne_zero hc), mul_one]
    · intro i
      change u (e i) = _
      rw [evalP, eval_comp, eval_mul, eval_C, eval_X, scale, inv_mul_cancel_left₀ hc]
  · refine le_trans (card_equiv e ?_).le herr
    intro i
    simp only [mem_filter, mem_univ, true_and]
    exact Iff.rfl

/-- The normalized quarter-rate list on power fibres gives the same scalar
list bound for every enumeration of the multiplicative coset. -/
theorem quarter (D : I ↪ F) (H : Subgroup Fˣ) (sites : I ≃ H) (c : F)
    (hc : c ≠ 0) (hsite : ∀ i, D i = c * ((sites i : Fˣ) : F))
    (hn : Fintype.card I = 1073741824)
    (seed : ∀ (ζ : F), IsPrimitiveRoot ζ 512 → ∀ (D0 : Fin 512 × Fin 2097152 ↪ F),
      (∀ i j, D0 (i, j) ^ 2097152 = ζ ^ i.val) →
      ∃ (w : Fin 512 × Fin 2097152 → F) (words : Finset (Fin 512 × Fin 2097152 → F)),
        1523565898729716373901726759818351373228935 ≤ words.card ∧
        ∀ v ∈ words, (∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x = P.eval (D0 x)) ∧
          (univ.filter fun x => v x ≠ w x).card ≤ 794820609) :
    ∃ (w : I → F) (words : Finset (I → F)),
      1523565898729716373901726759818351373228935 ≤ words.card ∧
      ∀ v ∈ words, (∃ P : F[X], P.natDegree < 268435456 ∧ ∀ x, v x = P.eval (D x)) ∧
        (univ.filter fun x => v x ≠ w x).card ≤ 794820609 := by
  obtain ⟨ζ, hζ, D0, e, powers, scale⟩ :=
    coordinates D H sites c hsite (h := 2097152) (m := 512) hn
  obtain ⟨w, words, hcount, valid⟩ := seed ζ hζ D0 powers
  exact transport D D0 e c hc scale w words hcount valid

#print axioms quarter

end ProximityGap.CubicCoset
