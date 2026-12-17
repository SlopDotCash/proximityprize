/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CommonProductWitness
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import Mathlib.FieldTheory.Finite.Basic

/-! # At least 116 quadratic messages on every smooth sixteen-site coset -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace ProximityGap.SixteenAffineFourWitness
open Finset Polynomial Code
variable {I F : Type} [Fintype I] [Field F] [DecidableEq F]

def supports : Finset (Finset (Fin 16)) :=
  (univ.powersetCard 4).filter fun S => (∑ i ∈ S, i.val) % 16 = 2

theorem supports_card : supports.card = 116 := by decide

/-- Every ordering of a smooth multiplicative coset is a scaled, reindexed primitive orbit. -/
private theorem reindex {F I : Type} [Field F] [DecidableEq F] [Fintype I] {n : ℕ}
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I=n) :
    ∃ (z : F) (s : (F)ˣ) (f : I ≃ Fin n), IsPrimitiveRoot z n ∧
      ∀ i, D i=(s : F)*z^(f i).val := by
  classical
  let H := ReedSolomon.Smooth.H D
  obtain ⟨c,hc⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let : Fintype H := Fintype.ofEquiv I c
  have cH : Fintype.card H=n := (Fintype.card_congr c).symm.trans hn
  obtain ⟨g,hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := H)).mp inferInstance
  let z := ((g : (F)ˣ) : F)
  have hz : IsPrimitiveRoot z n := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    change orderOf ((g : (F)ˣ) : F)=n
    rw [orderOf_units,Subgroup.orderOf_coe,hg,Nat.card_eq_fintype_card,cH]
  let idx (i : Fin n) : H := g^i.val
  have inj : Function.Injective idx := fun i j h => Fin.ext (hz.pow_inj i.isLt j.isLt
    (congrArg (fun b : H => ((b : (F)ˣ) : F)) h))
  let e := Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨inj,(Fintype.card_fin _).trans cH.symm⟩)
  refine ⟨z,ReedSolomon.Smooth.a D,c.trans e.symm,hz,fun i => (hc i).trans ?_⟩
  congr 1
  exact congrArg (fun b : H => ((b : (F)ˣ) : F)) (e.apply_symm_apply (c i)).symm


/-- The exact cyclic support certificate gives 116 distinct quadratic messages
at four agreements, independently of the field size and characteristic. -/
theorem list_lower (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16) :
    (116 : ℕ∞) ≤ Lambda (ReedSolomon.code D 3 : Set (I → F)) (12 / 16) := by
  classical
  obtain ⟨z,s,e,hz,hD⟩ := reindex D hn
  let family := supports.image (fun S => S.map e.symm.toEmbedding)
  have size : ∀ T ∈ family, T.card = 4 := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    rw [card_map]
    exact (mem_powersetCard.mp (mem_filter.mp hS).1).2
  have product : ∀ T ∈ family, ∏ i ∈ T, D i = (s : F)^4 * z^2 := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := mem_image.mp hT
    obtain ⟨hcard,hsum⟩ := mem_filter.mp hS
    have hc := (mem_powersetCard.mp hcard).2
    rw [prod_map]
    simp only [Equiv.coe_toEmbedding, hD, Equiv.apply_symm_apply]
    rw [prod_mul_distrib, prod_const, hc, prod_pow_eq_pow_sum]
    congr 1
    rw [← pow_mod_orderOf, hz.eq_orderOf.symm, hsum]
  have card : family.card = 116 := by
    rw [card_image_of_injective _ (fun S T h => Finset.map_injective _ h)]
    exact supports_card
  have nonzero : ∀ i, D i ≠ 0 := by
    intro i
    rw [hD i]
    exact mul_ne_zero s.ne_zero (pow_ne_zero _ (hz.ne_zero (by decide)))
  have bound := CommonProductWitness.list_lower D nonzero family (k := 3) (by decide)
    size (fun S hS T hT => (product S hS).trans (product T hT).symm)
  simpa only [card, hn, Nat.reduceAdd, Nat.reduceSub, Nat.cast_ofNat] using bound

#print axioms list_lower
end ProximityGap.SixteenAffineFourWitness
