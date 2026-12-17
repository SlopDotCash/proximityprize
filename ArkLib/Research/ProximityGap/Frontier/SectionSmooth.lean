/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.Smooth.AdicCompletion

/-! # Formal branches at smooth points of the parameter map

Use for B a neighborhood or local ring at a chosen target.
The algebra structure over K[X,Y,Z] sends the variables to the three
equations. Formal smoothness refers to this map, not just to B over K.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.SectionHilbert
open MvPolynomial

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

variable [Algebra (MvPolynomial (Fin 3) K) B] [IsScalarTower K (MvPolynomial (Fin 3) K) B]

private def origin (ev : B →ₐ[K] K)
    (hz : ∀ i : Fin 3, ev (algebraMap (MvPolynomial (Fin 3) K) B (MvPolynomial.X i)) = 0) :
    B →ₐ[(MvPolynomial (Fin 3) K)] ((MvPolynomial (Fin 3) K) ⧸ (idealOfVars (Fin 3) K)) where
  __ := (Ideal.Quotient.mk (idealOfVars (Fin 3) K)).comp (MvPolynomial.C.comp ev.toRingHom)
  commutes' := by
    let f := (Ideal.Quotient.mk (idealOfVars (Fin 3) K)).comp (MvPolynomial.C.comp ev.toRingHom)
    have h : f.comp (algebraMap (MvPolynomial (Fin 3) K) B) = Ideal.Quotient.mk (idealOfVars (Fin 3) K) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change Ideal.Quotient.mk (idealOfVars (Fin 3) K) (MvPolynomial.C
          (ev (algebraMap (MvPolynomial (Fin 3) K) B (algebraMap K (MvPolynomial (Fin 3) K) a)))) = _
        rw [← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) B,ev.commutes]
        rfl
      · intro i
        change Ideal.Quotient.mk (idealOfVars (Fin 3) K)
          (MvPolynomial.C (ev (algebraMap (MvPolynomial (Fin 3) K) B (MvPolynomial.X i)))) = _
        rw [hz,map_zero,map_zero]
        symm
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        apply Ideal.subset_span
        exact ⟨i, rfl⟩
    exact fun a => DFunLike.congr_fun h a

set_option backward.isDefEq.respectTransparency false in
private theorem readOrigin (p : MvPowerSeries (Fin 3) K) (a : K)
    (he : AdicCompletion.evalOneₐ (idealOfVars (Fin 3) K) (MvPowerSeries.toAdicCompletion (Fin 3) K p) =
      Ideal.Quotient.mk (idealOfVars (Fin 3) K) (MvPolynomial.C a)) :
    MvPowerSeries.constantCoeff p = a := by
  change Ideal.Quotient.mk (idealOfVars (Fin 3) K) (MvPowerSeries.truncTotal 1 p) = _ at he
  rw [Ideal.Quotient.eq] at he
  have h : MvPowerSeries.truncTotal 1 p - MvPolynomial.C a ∈ (idealOfVars (Fin 3) K) ^ 1 := by simpa using he
  have e := (MvPolynomial.mem_pow_idealOfVars_iff' 1 _).mp h 0 (by simp)
  rw [MvPolynomial.coeff_sub,MvPowerSeries.coeff_truncTotal _ (by simp),
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at e
  rw [MvPolynomial.coeff_zero_C] at e
  exact sub_eq_zero.mp e

set_option backward.isDefEq.respectTransparency false in
theorem smoothBranch [Algebra.FormallySmooth (MvPolynomial (Fin 3) K) B] (ev : B →ₐ[K] K)
    (hz : ∀ i : Fin 3, ev (algebraMap (MvPolynomial (Fin 3) K) B (MvPolynomial.X i)) = 0) :
    ∃ p : B →ₐ[K] MvPowerSeries (Fin 3) K,
      (∀ i : Fin 3, p (algebraMap (MvPolynomial (Fin 3) K) B (MvPolynomial.X i)) = MvPowerSeries.X i) ∧
      ∀ b, MvPowerSeries.constantCoeff (p b) = ev b := by
  obtain ⟨g,hg⟩ :=
    Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq (origin ev hz)
  let e := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 3) K
  let q := e.symm.toAlgHom.comp g
  let p : B →ₐ[K] MvPowerSeries (Fin 3) K :=
    { __ := q.toRingHom
      commutes' := by
        intro a
        change q (algebraMap K B a) = _
        rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin 3) K) B,q.commutes]
        exact MvPolynomial.coe_C a }
  refine ⟨p,fun i => ?_,fun b => ?_⟩
  · change q (algebraMap (MvPolynomial (Fin 3) K) B (MvPolynomial.X i)) = _
    rw [q.commutes]
    exact MvPolynomial.coe_X i
  · apply readOrigin
    change AdicCompletion.evalOneₐ (idealOfVars (Fin 3) K) (e (e.symm (g b))) = _
    rw [e.apply_symm_apply]
    exact DFunLike.congr_fun hg b

#print axioms smoothBranch
end ProximityGap.SectionHilbert
