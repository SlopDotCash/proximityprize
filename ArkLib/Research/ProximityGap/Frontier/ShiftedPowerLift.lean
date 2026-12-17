/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Data.Fintype.BigOperators

/-! # Finite shifted power lifts

Coordinatewise shifted powers have constant finite fiber size away from the
coordinate branch values. Surjectivity includes the branch values. The
associated polynomial pullback is injective and converts weighted degree
into an upper bound for ordinary total degree.
-/
set_option autoImplicit false
open Finset MvPolynomial

namespace ProximityGap.ShiftedPowerLift

noncomputable section
variable {F σ : Type*} [Field F]

/-- The shifted power map on affine space. -/
def powerMap (w : σ → ℕ) (γ x : σ → F) : σ → F :=
  fun i => x i ^ w i + γ i

/-- Polynomial pullback along the shifted power map. -/
def pullback (w : σ → ℕ) (γ : σ → F) :
    MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
  aeval fun i => X i ^ w i + C (γ i)

/-- Surjectivity holds also above branch values and in inseparable characteristic. -/
theorem powerMap_surjective [IsAlgClosed F]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (γ : σ → F) :
    Function.Surjective (powerMap w γ) := by
  intro y
  choose x hx using fun i => IsAlgClosed.exists_pow_nat_eq (y i - γ i) (hw i)
  refine ⟨x, funext fun i => ?_⟩
  simp only [powerMap, hx, sub_add_cancel]

/-- Evaluation commutes with pullback; no positivity or closure is required. -/
theorem eval_pullback (w : σ → ℕ) (γ x : σ → F) (g : MvPolynomial σ F) :
    eval x (pullback w γ g) = eval (powerMap w γ x) g := by
  change aeval x (aeval (fun i => X i ^ w i + C (γ i)) g) = _
  rw [comp_aeval_apply]
  simp only [map_add, map_pow, aeval_X, aeval_C]
  rfl

/-- Surjectivity on points over an infinite field makes pullback injective. -/
theorem pullback_injective [IsAlgClosed F]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (γ : σ → F) :
    Function.Injective (pullback w γ) := by
  intro g h heq
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := powerMap_surjective w hw γ y
  simpa only [eval_pullback] using congrArg (eval x) heq

/-- The degree estimate for a single substituted monomial. -/
theorem totalDegree_pullback_monomial_le (w : σ → ℕ) (γ : σ → F)
    (d : σ →₀ ℕ) (c : F) :
    (pullback w γ (monomial d c)).totalDegree ≤ Finsupp.weight w d := by
  rw [pullback, aeval_monomial]
  change (C c * d.prod (fun i k => (X i ^ w i + C (γ i)) ^ k)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (totalDegree_pow _ _).trans ?_
  have hi : (X i ^ w i + C (γ i) : MvPolynomial σ F).totalDegree ≤ w i := by
    exact (totalDegree_add _ _).trans (by simp)
  simpa only [nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_left (d i) hi

/-- Weighted degree bounds ordinary degree after the power substitution.
Zero weights are allowed in this inequality. -/
theorem totalDegree_pullback_le (w : σ → ℕ) (γ : σ → F)
    (g : MvPolynomial σ F) :
    (pullback w γ g).totalDegree ≤ g.weightedTotalDegree w := by
  conv_lhs => rw [g.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro d hd
  exact (totalDegree_pullback_monomial_le w γ d (g.coeff d)).trans
    (le_weightedTotalDegree w hd)

open Classical in
/-- A finite set of distinct roots of one coordinate equation. -/
def coordinateRoots (n : ℕ) (a : F) : Finset F :=
  (Polynomial.nthRoots n a).toFinset

open Classical in
theorem mem_coordinateRoots (n : ℕ) (hn : 0 < n) (a x : F) :
    x ∈ coordinateRoots n a ↔ x ^ n = a := by
  simp [coordinateRoots, Polynomial.mem_nthRoots hn]

open Classical in
/-- At the branch value there is exactly one distinct root, irrespective of characteristic. -/
theorem coordinateRoots_zero (n : ℕ) (hn : 0 < n) :
    coordinateRoots n (0 : F) = {0} := by
  ext x
  rw [mem_coordinateRoots n hn]
  simp [pow_eq_zero_iff hn.ne']

open Classical in
/-- Away from zero the separable power equation has exactly its degree many roots. -/
theorem card_coordinateRoots [IsAlgClosed F] (n : ℕ) (_hn : 0 < n)
    (hchar : (n : F) ≠ 0) (a : F) (ha : a ≠ 0) :
    (coordinateRoots n a).card = n := by
  have hs := Polynomial.separable_X_pow_sub_C a hchar ha
  rw [coordinateRoots, Polynomial.nthRoots,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs),
    ← (IsAlgClosed.splits (Polynomial.X ^ n - Polynomial.C a)).natDegree_eq_card_roots]
  exact Polynomial.natDegree_X_pow_sub_C a

section Finite
variable [Fintype σ]

open Classical in
/-- The whole finite fiber, not a selected subset of roots. -/
def fiber (w : σ → ℕ) (γ y : σ → F) : Finset (σ → F) :=
  Fintype.piFinset fun i => coordinateRoots (w i) (y i - γ i)

theorem mem_fiber (w : σ → ℕ) (hw : ∀ i, 0 < w i) (γ y x : σ → F) :
    x ∈ fiber w γ y ↔ powerMap w γ x = y := by
  simp only [fiber, Fintype.mem_piFinset, mem_coordinateRoots _ (hw _),
    powerMap, funext_iff]
  exact forall_congr' fun i => eq_sub_iff_add_eq

theorem card_fiber [IsAlgClosed F] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hchar : ∀ i, (w i : F) ≠ 0) (γ y : σ → F)
    (avoid : ∀ i, γ i ≠ y i) : (fiber w γ y).card = ∏ i, w i := by
  classical
  rw [fiber, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  exact card_coordinateRoots (w i) (hw i) (hchar i) (y i - γ i)
    (sub_ne_zero.mpr (avoid i).symm)

open Classical in
/-- Exact fiber cardinality including every coordinate branch value. -/
theorem card_fiber_with_branch [IsAlgClosed F] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hchar : ∀ i, (w i : F) ≠ 0) (γ y : σ → F) :
    (fiber w γ y).card = ∏ i, if y i = γ i then 1 else w i := by
  classical
  rw [fiber, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : y i = γ i
  · simp [hi, coordinateRoots_zero _ (hw i)]
  · rw [ite_eq_right hi]
    exact card_coordinateRoots (w i) (hw i) (hchar i) (y i - γ i) (sub_ne_zero.mpr hi)

/-- Every coordinate of a lift over an avoiding target is nonzero. -/
theorem fiber_coordinate_ne_zero (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (γ y x : σ → F) (avoid : ∀ i, γ i ≠ y i) (hx : x ∈ fiber w γ y) (i : σ) :
    x i ≠ 0 := by
  have hi := congrFun ((mem_fiber w hw γ y x).mp hx) i
  intro hz
  simp only [powerMap, hz, zero_pow (hw i).ne', zero_add] at hi
  exact avoid i hi

/-- The coordinate derivative factors are nonzero at every avoiding lift. -/
theorem fiber_derivative_factor_ne_zero (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hchar : ∀ i, (w i : F) ≠ 0) (γ y x : σ → F)
    (avoid : ∀ i, γ i ≠ y i) (hx : x ∈ fiber w γ y) (i : σ) :
    (w i : F) * x i ^ (w i - 1) ≠ 0 :=
  mul_ne_zero (hchar i) (pow_ne_zero _ (fiber_coordinate_ne_zero w hw γ y x avoid hx i))

open Classical in
/-- All lifts of all members of a finite set. -/
def preimage (w : σ → ℕ) (γ : σ → F) (J : Finset (σ → F)) : Finset (σ → F) :=
  J.biUnion (fiber w γ)

open Classical in
theorem mem_preimage (w : σ → ℕ) (hw : ∀ i, 0 < w i) (γ : σ → F)
    (J : Finset (σ → F)) (x : σ → F) :
    x ∈ preimage w γ J ↔ powerMap w γ x ∈ J := by
  simp only [preimage, Finset.mem_biUnion, mem_fiber w hw]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨_, hx, rfl⟩

open Classical in
theorem filter_preimage (w : σ → ℕ) (hw : ∀ i, 0 < w i) (γ : σ → F)
    (J : Finset (σ → F)) (y : σ → F) (hy : y ∈ J) :
    (preimage w γ J).filter (fun x => powerMap w γ x = y) = fiber w γ y := by
  ext x
  simp only [Finset.mem_filter, mem_preimage w hw, mem_fiber w hw]
  exact ⟨And.right, fun h => ⟨h ▸ hy, h⟩⟩

open Classical in
theorem card_preimage [IsAlgClosed F] (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hchar : ∀ i, (w i : F) ≠ 0) (γ : σ → F) (J : Finset (σ → F))
    (avoid : ∀ y ∈ J, ∀ i, γ i ≠ y i) :
    (preimage w γ J).card = J.card * (∏ i, w i) := by
  have disj : (J : Set (σ → F)).PairwiseDisjoint (fiber w γ) := by
    intro y _ z _ hyz
    apply Finset.disjoint_left.mpr
    intro x hxy hxz
    exact hyz (((mem_fiber w hw γ y x).mp hxy).symm.trans
      ((mem_fiber w hw γ z x).mp hxz))
  rw [preimage, Finset.card_biUnion disj]
  calc
    ∑ y ∈ J, (fiber w γ y).card = ∑ _y ∈ J, ∏ i, w i := by
      apply Finset.sum_congr rfl
      intro y hy
      exact card_fiber w hw hchar γ y (avoid y hy)
    _ = J.card * (∏ i, w i) := by simp

omit [Fintype σ] in
open Classical in
/-- Finitely many forbidden values can be avoided independently in each coordinate. -/
theorem exists_avoiding_shifts [IsAlgClosed F] (J : Finset (σ → F)) :
    ∃ γ : σ → F, ∀ y ∈ J, ∀ i, γ i ≠ y i := by
  choose γ hγ using fun i => (J.image fun y => y i).exists_notMem
  refine ⟨γ, fun y hy i heq => ?_⟩
  exact hγ i (Finset.mem_image.mpr ⟨y, hy, heq.symm⟩)

open Classical in
/-- Uniform finite shifted lift, with its exact whole-preimage and fiber properties. -/
theorem exists_finite_lift [IsAlgClosed F]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (hchar : ∀ i, (w i : F) ≠ 0) (J : Finset (σ → F)) :
    ∃ (γ : σ → F) (U : Finset (σ → F)),
      (∀ y ∈ J, ∀ i, γ i ≠ y i) ∧
      U.card = J.card * (∏ i, w i) ∧
      (∀ x, x ∈ U ↔ powerMap w γ x ∈ J) ∧
      (∀ y ∈ J, (U.filter (fun x => powerMap w γ x = y)).card = ∏ i, w i) := by
  obtain ⟨γ, hγ⟩ := exists_avoiding_shifts J
  refine ⟨γ, preimage w γ J, hγ, card_preimage w hw hchar γ J hγ,
    mem_preimage w hw γ J, ?_⟩
  intro y hy
  rw [filter_preimage w hw γ J y hy]
  exact card_fiber w hw hchar γ y (hγ y hy)

end Finite

#print axioms powerMap_surjective
#print axioms eval_pullback
#print axioms pullback_injective
#print axioms totalDegree_pullback_monomial_le
#print axioms totalDegree_pullback_le
#print axioms mem_coordinateRoots
#print axioms coordinateRoots_zero
#print axioms card_coordinateRoots
#print axioms mem_fiber
#print axioms card_fiber
#print axioms card_fiber_with_branch
#print axioms fiber_coordinate_ne_zero
#print axioms fiber_derivative_factor_ne_zero
#print axioms mem_preimage
#print axioms filter_preimage
#print axioms card_preimage
#print axioms exists_avoiding_shifts
#print axioms exists_finite_lift

end
end ProximityGap.ShiftedPowerLift
