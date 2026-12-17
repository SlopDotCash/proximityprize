/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.McaTwoMarkBounds
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! # Simultaneous Hermite interpolation on marked rows

At the critical degree, the first Taylor coefficients determine the polynomial
by the sum of root multiplicities. Extend the prescribed jets by zero on
unmarked rows and interpolate independently in each row.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.McaHermiteRows

open Finset Polynomial Module

variable {F I : Type} [Field F] (s : Finset F) (q : F → ℕ)

private def singleJets (H : ℕ) : degreeLT F H →ₗ[F] ((y : ↥s) → Fin (q y.val) → F) where
  toFun p y j := (taylor y.val p.val).coeff j.val
  map_add' p r := by funext y j; simp
  map_smul' a p := by funext y j; simp

private theorem single_surjective :
    Function.Surjective (singleJets s q (∑ y ∈ s, q y)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp
  · apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    apply Subtype.ext
    change p.val = 0
    by_contra hn
    have hlt := (natDegree_lt_iff_degree_lt hn).mpr (mem_degreeLT.mp p.property)
    refine hlt.not_ge ((sum_le_sum ?_).trans (sum_rootMultiplicity_le_natDegree (W := p.val) s))
    intro y hy
    rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
    by_contra! hj
    have hz := congrFun (congrFun hp ⟨y, hy⟩) ⟨_, hj⟩
    exact (trailingCoeff_ne_zero.mpr ((taylor_eq_zero y p.val).not.mpr hn)) hz
  · rw [(degreeLTEquiv F _).finrank_eq, finrank_fin_fun, finrank_pi_fintype]
    simp [← sum_attach s q]

variable [DecidableEq F] [Fintype I] (marks : I → Finset F) (H : ℕ)

/-- Site-indexed Taylor data for all rows marking that site. -/
abbrev Target := (y : ↥s) → (↥(univ.filter fun i => y.val ∈ marks i)) → Fin (q y.val) → F

/-- Taylor coefficients on marked rows. -/
def jets : (I → degreeLT F H) →ₗ[F] Target s q marks where
  toFun P y i := singleJets s q H (P i.val) y
  map_add' P R := by funext y i; simp
  map_smul' a P := by funext y i; simp

theorem jets_apply (P : I → degreeLT F H) (y : ↥s)
    (i : ↥(univ.filter fun i => y.val ∈ marks i)) (j : Fin (q y.val)) :
    jets s q marks H P y i j = (taylor y.val (P i.val).val).coeff j.val := rfl

/-- The degree budget only needs to cover one full row of jets. -/
theorem jets_surjective (hH : ∑ y ∈ s, q y ≤ H) :
    Function.Surjective (jets s q marks H) := by
  classical
  intro b
  let d (i : I) (y : ↥s) : Fin (q y.val) → F :=
    if h : i ∈ univ.filter (fun i => y.val ∈ marks i) then b y ⟨i, h⟩ else 0
  choose P hP using fun i => single_surjective s q (d i)
  refine ⟨fun i => ⟨(P i).val, degreeLT_mono hH (P i).property⟩, ?_⟩
  funext y i
  exact (congrFun (hP i.val) y).trans (dite_eq_left i.property)

/-- Exact dimension, counting a full jet for each incidence. -/
theorem finrank_target :
    finrank F (Target s q marks) = ∑ y ∈ s, McaTwoMarkBounds.multiplicity univ marks y * q y := by
  unfold Target
  rw [finrank_pi_fintype,
    ← sum_attach s (fun y => McaTwoMarkBounds.multiplicity univ marks y * q y)]
  simp [finrank_pi_fintype, McaTwoMarkBounds.multiplicity]

#print axioms jets_surjective
#print axioms finrank_target

end ProximityGap.McaHermiteRows
