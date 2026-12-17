/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

/-!
# A stationary multiplier space for an actual agreement family

Unused message degree produces independent receiver directions modulo the
code. The dimension floor concerns one fixed receiver and actual distinct
polynomials. It survives common-locator division with the same degree room.
The production examples and the exact quotient-rank replay are described in
`family-multiplier-floor.md`.
-/
set_option autoImplicit false
namespace ProximityGap.FamilyMultiplierFloor
open Polynomial Finset
variable {F I A : Type*} [Field F] [Fintype I]

/-- Positive degree bounds also bound the natural degree of the zero polynomial. -/
theorem natDegree_lt_of_mem {r : ℕ} (hr : 0 < r) (p : degreeLT F r) :
    (p : F[X]).natDegree < r := by
  by_cases hp : (p : F[X]) = 0
  · simpa [hp] using hr
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)

omit [Fintype I] in
/-- Two distinct local messages prevent a nonzero low-degree multiplier of the
receiver from becoming one global codeword. -/
theorem multiplier_zero (e : I → F) (he : Function.Injective e) (w : I → F)
    (S T : Finset I) (f g q p : F[X]) (k s : ℕ)
    (hfg : f ≠ g) (hf : f.natDegree+s ≤ k) (hg : g.natDegree+s ≤ k)
    (hq : q.natDegree < s) (hp : p.natDegree < k)
    (hS : k ≤ S.card) (hT : k ≤ T.card)
    (hwf : ∀ i ∈ S, w i = f.eval (e i))
    (hwg : ∀ i ∈ T, w i = g.eval (e i))
    (heq : ∀ i, q.eval (e i) * w i = p.eval (e i)) : q = 0 := by
  have local_eq (U : Finset I) (u : F[X]) (hu : u.natDegree+s ≤ k)
      (hU : k ≤ U.card) (hwu : ∀ i ∈ U, w i = u.eval (e i)) : q*u = p := by
    apply eq_of_natDegree_lt_card_of_eval_eq (q*u) p
      (f := fun i : U => e i) (he.comp Subtype.val_injective)
    · intro i
      simpa only [eval_mul, ← hwu i i.property] using heq i
    · have hm : (q*u).natDegree ≤ q.natDegree + u.natDegree := natDegree_mul_le
      rw [Fintype.card_coe]
      omega
  have h₁ := local_eq S f hf hS hwf
  have h₂ := local_eq T g hg hT hwg
  by_contra hn
  exact hfg (mul_left_cancel₀ hn (h₁.trans h₂.symm))

omit [Fintype I] in
/-- The genuine agreement rule used by the core-propagation certificates:
b known zeros force the next site of the same local degree-below-b message. -/
theorem agreement_forces_zero (e : I → F) (he : Function.Injective e)
    (w : I → F) (U : Finset I) (y : I) (p : F[X]) (b : ℕ)
    (hp : p.natDegree < b) (hU : b ≤ U.card)
    (hz : ∀ i ∈ U, w i = 0) (hfit : ∀ i ∈ U, w i = p.eval (e i))
    (hy : w y = p.eval (e y)) : w y = 0 := by
  have hpoly : p = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
      (f := fun i : U => e i) (he.comp Subtype.val_injective)
    · intro i
      rw [← hfit i i.property, hz i i.property]
    · rw [Fintype.card_coe]
      omega
  simpa only [hpoly, eval_zero] using hy

/-- All receivers consistent with one marked support. -/
def localSpace (e : I → F) (k : ℕ) (S : Finset I) : Submodule F (I → F) where
  carrier := {w | ∃ p : degreeLT F k, ∀ i ∈ S, w i = (p : F[X]).eval (e i)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro w z ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q, fun i hi => by simp [hp i hi, hq i hi]⟩
  smul_mem' := by
    rintro a w ⟨p,hp⟩
    exact ⟨a • p, fun i hi => by simp [hp i hi]⟩

/-- Every support constrains the same receiver vector. -/
def familySpace (e : I → F) (k : ℕ) (S : A → Finset I) : Submodule F (I → F) :=
  ⨅ a, localSpace e k (S a)

/-- Global codewords plus low-degree polynomial multiples of the fixed receiver. -/
def mixedEvaluation (e : I → F) (w : I → F) (k s : ℕ) :
    (degreeLT F k × degreeLT F s) →ₗ[F] (I → F) where
  toFun u i := (u.1 : F[X]).eval (e i) + (u.2 : F[X]).eval (e i) * w i
  map_add' := by intro u v; ext i; simp [add_mul]; ring
  map_smul' := by intro a u; ext i; simp; ring

omit [Fintype I] in
/-- Actual degree room is sufficient for all the mixed directions to satisfy
all local restrictions, including any subfamily or repeated sampling. -/
theorem mixed_mem_family (e : I → F) (w : I → F) (S : A → Finset I)
    (f : A → F[X]) (k s : ℕ) (hs : 0 < s)
    (hd : ∀ a, (f a).natDegree+s ≤ k)
    (hw : ∀ a i, i ∈ S a → w i = (f a).eval (e i))
    (u : degreeLT F k × degreeLT F s) :
    mixedEvaluation e w k s u ∈ familySpace e k S := by
  refine (Submodule.mem_iInf _).mpr fun a => ?_
  have hk : 0 < k := lt_of_lt_of_le hs (by have := hd a; omega)
  have hp := natDegree_lt_of_mem hk u.1
  have hq := natDegree_lt_of_mem hs u.2
  have hm : ((u.2 : F[X]) * f a).natDegree ≤ (u.2 : F[X]).natDegree +
      (f a).natDegree := natDegree_mul_le
  have ha := hd a
  have hdeg : ((u.1 : F[X]) + (u.2 : F[X]) * f a).natDegree < k := by
    have := natDegree_add_le (u.1 : F[X]) ((u.2 : F[X]) * f a)
    omega
  refine ⟨⟨(u.1 : F[X]) + (u.2 : F[X])*f a,
    mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast hdeg))⟩, ?_⟩
  intro i hi
  simp [mixedEvaluation, eval_add, eval_mul, hw a i hi]

/-- The code and multiplier directions form a direct sum when two messages
are distinct and each has at least k agreements. -/
theorem mixed_injective (e : I → F) (he : Function.Injective e) (w : I → F)
    (S T : Finset I) (f g : F[X]) (k s : ℕ) (hs : 0 < s)
    (hfg : f ≠ g) (hf : f.natDegree+s ≤ k) (hg : g.natDegree+s ≤ k)
    (hS : k ≤ S.card) (hT : k ≤ T.card)
    (hwf : ∀ i ∈ S, w i = f.eval (e i))
    (hwg : ∀ i ∈ T, w i = g.eval (e i)) :
    Function.Injective (mixedEvaluation e w k s) := by
  apply (LinearMap.ker_eq_bot).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have hk : 0 < k := by omega
  have hp := natDegree_lt_of_mem hk u.1
  have hq := natDegree_lt_of_mem hs u.2
  have hv : ∀ i, (u.2 : F[X]).eval (e i) * w i = (-(u.1 : F[X])).eval (e i) := by
    intro i
    have hi := congrFun hu i
    change (u.1 : F[X]).eval (e i) + (u.2 : F[X]).eval (e i) * w i = 0 at hi
    rw [eval_neg]
    exact eq_neg_of_add_eq_zero_right hi
  have hz := multiplier_zero e he w S T f g (u.2 : F[X]) (-(u.1 : F[X])) k s
    hfg hf hg hq (by simpa using hp) hS hT hwf hwg hv
  have hz₁ : (u.1 : F[X]) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (u.1 : F[X])
      (f := fun i : S => e i) (he.comp Subtype.val_injective)
    · intro i
      have hi := congrFun hu i
      simpa [mixedEvaluation, hz] using hi
    · rw [Fintype.card_coe]
      omega
  exact Prod.ext (Subtype.ext hz₁) (Subtype.ext hz)

/-- A genuine message family with s unused degrees has at least s surviving
receiver dimensions modulo the k-dimensional code, regardless of population. -/
theorem family_finrank_floor (e : I → F) (he : Function.Injective e) (w : I → F)
    (S : A → Finset I) (f : A → F[X]) (k s : ℕ) (hs : 0 < s)
    (hd : ∀ a, (f a).natDegree+s ≤ k)
    (hw : ∀ a i, i ∈ S a → w i = (f a).eval (e i))
    (a b : A) (hab : f a ≠ f b) (ha : k ≤ (S a).card) (hb : k ≤ (S b).card) :
    k+s ≤ Module.finrank F (familySpace e k S) := by
  let L := (mixedEvaluation e w k s).codRestrict (familySpace e k S)
    (mixed_mem_family e w S f k s hs hd hw)
  have hL : Function.Injective L := by
    intro u v h
    exact mixed_injective e he w (S a) (S b) (f a) (f b) k s hs hab
      (hd a) (hd b) ha hb (hw a) (hw b) (congrArg Subtype.val h)
  have hh := LinearMap.finrank_le_finrank_of_injective hL
  have hk : Module.finrank F (degreeLT F k) = k := by
    rw [(degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  have ht : Module.finrank F (degreeLT F s) = s := by
    rw [(degreeLTEquiv F s).finrank_eq, Module.finrank_fin_fun]
  simpa only [Module.finrank_prod, hk, ht] using hh

/-- A common nonvanishing twist can hide the degree room from the actual
messages. Dividing the receiver restores the same compatibility-space floor. -/
theorem twisted_family_floor (e : I → F) (he : Function.Injective e)
    (w v : I → F) (hv : ∀ i, v i ≠ 0) (S : A → Finset I)
    (f : A → F[X]) (k s : ℕ) (hs : 0 < s)
    (hd : ∀ a, (f a).natDegree+s ≤ k)
    (hw : ∀ a i, i ∈ S a → w i = v i * (f a).eval (e i))
    (a b : A) (hab : f a ≠ f b) (ha : k ≤ (S a).card) (hb : k ≤ (S b).card) :
    k+s ≤ Module.finrank F (familySpace e k S) := by
  apply family_finrank_floor e he (fun i => w i / v i) S f k s hs hd
    (fun a i hi => ?_) a b hab ha hb
  rw [hw a i hi, mul_div_cancel_left₀ _ (hv i)]

/-- Common leading coefficients are removable by subtracting a codeword;
the floor depends on affine degree room, not a chosen polynomial origin. -/
theorem affine_family_floor (e : I → F) (he : Function.Injective e) (w : I → F)
    (S : A → Finset I) (f : A → F[X]) (f₀ : F[X]) (k s : ℕ) (hs : 0 < s)
    (hd : ∀ a, (f a-f₀).natDegree+s ≤ k)
    (hw : ∀ a i, i ∈ S a → w i = (f a).eval (e i))
    (a b : A) (hab : f a ≠ f b) (ha : k ≤ (S a).card) (hb : k ≤ (S b).card) :
    k+s ≤ Module.finrank F (familySpace e k S) := by
  apply family_finrank_floor e he (fun i => w i-f₀.eval (e i)) S
    (fun a => f a-f₀) k s hs hd (fun a i hi => ?_) a b
    (fun h => hab (sub_left_injective h)) ha hb
  simp only [eval_sub, hw a i hi]

/-- Common-locator division preserves the unused degree parameter. The guard
on the locator degree follows from any surviving pair of distinct messages. -/
theorem conditioned_room (f f₀ L g : F[X]) (k s : ℕ) (hL : L ≠ 0)
    (hfactor : f-f₀ = L*g) (hf : f.natDegree+s ≤ k)
    (hf₀ : f₀.natDegree+s ≤ k) (hroom : L.natDegree+s ≤ k) :
    g.natDegree+s ≤ k-L.natDegree := by
  by_cases hg : g = 0
  · simp only [hg, natDegree_zero, zero_add]
    omega
  · have hdeg := natDegree_sub_le f f₀
    rw [hfactor, natDegree_mul hL hg] at hdeg
    omega

/-- An invariant positive excess cannot obey a strict multiplicative decay. -/
theorem no_strict_decay (d c : ℚ) (hd : 0 < d) (hc : c < 1) : ¬ d ≤ c*d := by
  nlinarith

/-- Exact class-count arithmetic for the four production constructions. -/
theorem production_populations :
    256 * 2^128 < Nat.choose 256 129 ∧
    256 * 2^128 < Nat.choose 256 65 ∧
    256 * 2^128 < Nat.choose 256 33 ∧
    512 * 2^128 < Nat.choose 512 33 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

#print axioms natDegree_lt_of_mem
#print axioms multiplier_zero
#print axioms agreement_forces_zero
#print axioms mixed_mem_family
#print axioms mixed_injective
#print axioms family_finrank_floor
#print axioms twisted_family_floor
#print axioms affine_family_floor
#print axioms conditioned_room
#print axioms no_strict_decay
#print axioms production_populations
end ProximityGap.FamilyMultiplierFloor
