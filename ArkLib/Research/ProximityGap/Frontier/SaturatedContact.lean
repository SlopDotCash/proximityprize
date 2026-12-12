/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Saturated separant contact and polynomial variations

The local inputs are the forward chain congruences for the specialized
partials `A i` at the chosen sites. The last partial `A r` is the separant.
We use actual polynomial divisibility, Hasse derivatives and root multiplicities.
-/

noncomputable section

namespace ProximityGap.SaturatedContact
open Polynomial Finset Module

variable {F : Type*} [Field F] {r g k : ℕ} {a : F} {A : ℕ → F[X]}

/-- Chain rule after specialization, with local parameter X − a. -/
structure Chain (A : ℕ → F[X]) (r : ℕ) (a : F) (g : ℕ) : Prop where
  step : ∀ i < r, (X - C a) ^ g ∣ (X - C a) * A i + A (i + 1)
  last : (X - C a) ^ g ∣ (X - C a) * A r

/-- Multiplying by the missing power transports a divisibility test to the separant. -/
theorem Chain.transfer (h : Chain A r a g) (u : F[X]) {i : ℕ} (hi : i ≤ r) :
    (X - C a) ^ g ∣ (X - C a) ^ (r - i) * A i * u ↔
      (X - C a) ^ g ∣ A r * u := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i lt ih =>
    rw [← ih, show r - i = r - (i + 1) + 1 by omega, pow_succ, mul_assoc _ _ (A i)]
    have d := dvd_mul_of_dvd_right (h.step i lt) ((X - C a) ^ (r - (i + 1)))
    have e := dvd_mul_of_dvd_left d u
    rw [mul_add, add_mul] at e
    exact ⟨fun p => (dvd_add_right p).mp e, fun p => (dvd_add_left p).mp e⟩

theorem Chain.bound (h : Chain A r a g) (nz : A r ≠ 0) :
    g ≤ (A r).rootMultiplicity a + 1 := by
  have p := (le_rootMultiplicity_iff (mul_ne_zero (X_sub_C_ne_zero a) nz)).mpr h.last
  rw [rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero a) nz),
    rootMultiplicity_X_sub_C_self] at p
  omega

/-- At a saturated site every partial is nonzero and its order is g − 1 − (r − i). -/
theorem Chain.orders (h : Chain A r a g) (nz : A r ≠ 0)
    (sat : g = (A r).rootMultiplicity a + 1) {i : ℕ} (hi : i ≤ r) :
    A i ≠ 0 ∧ (A i).rootMultiplicity a + (r - i) + 1 = g := by
  let B := (X - C a) ^ (r - i) * A i
  have nd : ¬ (X - C a) ^ g ∣ B := by
    intro d
    have e := (h.transfer 1 hi).mp (by simpa only [mul_one] using d)
    rw [mul_one, ← le_rootMultiplicity_iff nz] at e
    omega
  have bn : B ≠ 0 := fun z => nd (z.symm ▸ dvd_zero _)
  have an : A i ≠ 0 := fun z => bn (by simp [B, z])
  have d : (X - C a) ^ g ∣ B * (X - C a) := (h.transfer _ hi).mpr (by rw [mul_comm]; exact h.last)
  have lo := (le_rootMultiplicity_iff (mul_ne_zero bn (X_sub_C_ne_zero a))).mpr d
  rw [rootMultiplicity_mul (mul_ne_zero bn (X_sub_C_ne_zero a)),
    rootMultiplicity_X_sub_C_self] at lo
  rw [← le_rootMultiplicity_iff bn] at nd
  have eq : B.rootMultiplicity a = (r - i) + (A i).rootMultiplicity a := by
    unfold B
    rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) an),
      rootMultiplicity_X_sub_C_pow]
  exact ⟨an, by omega⟩

/-- The linearized Hasse differential operator restricted to degree below k. -/
def variation (A : ℕ → F[X]) (r k : ℕ) : degreeLT F k →ₗ[F] F[X] :=
  (∑ i ∈ range (r + 1), (LinearMap.mulLeft F (A i)).comp (hasseDeriv i)).comp
    (degreeLT F k).subtype

theorem variation_apply (v : degreeLT F k) :
    variation A r k v = ∑ i ∈ range (r + 1), A i * hasseDeriv i v.val := by
  simp [variation]

/-- A polynomial variation in the kernel must vanish at each saturated site. -/
theorem Chain.vanish (h : Chain A r a g) (nz : A r ≠ 0)
    (sat : g = (A r).rootMultiplicity a + 1) {v : degreeLT F k}
    (hv : v ∈ LinearMap.ker (variation A r k)) : v.val.eval a = 0 := by
  let T := X - C a
  have high (i : ℕ) (hi : i ∈ range r) :
      T ^ g ∣ T ^ r * (A (i + 1) * hasseDeriv (i + 1) v.val) := by
    have le : i + 1 ≤ r := mem_range.mp hi
    have d := dvd_mul_of_dvd_left h.last (T ^ i * hasseDeriv (i + 1) v.val)
    have e := (h.transfer (T ^ (i + 1) * hasseDeriv (i + 1) v.val) le).mpr (by
      rw [pow_succ']; unfold T at d ⊢; simpa only [mul_assoc, mul_comm, mul_left_comm] using d)
    change T ^ g ∣ T ^ (r - (i + 1)) * A (i + 1) *
      (T ^ (i + 1) * hasseDeriv (i + 1) v.val) at e
    rw [mul_mul_mul_comm, ← pow_add, Nat.sub_add_cancel le] at e
    exact e
  have sum := LinearMap.mem_ker.mp hv
  rw [variation_apply, sum_range_succ', hasseDeriv_zero'] at sum
  have z := congrArg (fun w => T ^ r * w) sum
  simp only [mul_add, mul_sum, mul_zero] at z
  have d : T ^ g ∣ T ^ r * (A 0 * v.val) :=
    (dvd_add_right (dvd_sum high)).mp (by rw [z]; exact dvd_zero _)
  have ds := (h.transfer v.val (Nat.zero_le r)).mp (by simpa only [Nat.sub_zero, mul_assoc] using d)
  by_contra ne
  have vn : v.val ≠ 0 := fun e => ne (by simp [e])
  have b := (le_rootMultiplicity_iff (mul_ne_zero nz vn)).mpr ds
  rw [rootMultiplicity_mul (mul_ne_zero nz vn), rootMultiplicity_eq_zero
    (show ¬ v.val.IsRoot a from ne)] at b
  omega

private theorem size (m : ℕ) : finrank F (degreeLT F m) = m := by
  rw [(degreeLTEquiv F m).finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem independent {U W : Type*} [AddCommMonoid U] [Module F U]
    [Module.Finite F U] [AddCommMonoid W] [Module F W]
    (V : Submodule F U) (L : W →ₗ[F] U) (inj : Function.Injective L)
    (dis : ∀ p, L p ∈ V → p = 0) : finrank F W + finrank F V ≤ finrank F U := by
  let _ : AddCommGroup U := Module.addCommMonoidToAddCommGroup F
  have hd : Disjoint (LinearMap.range L) V := by
    refine Submodule.disjoint_def.mpr ?_
    rintro _ ⟨p, rfl⟩ hp
    rw [dis p hp, map_zero]
  have b := Submodule.finrank_add_finrank_le_of_disjoint hd
  rw [LinearMap.finrank_range_of_inj inj] at b
  exact b

private theorem low_zero (B : Finset F) {v : degreeLT F k} (h : k ≤ B.card)
    (hv : ∀ x ∈ B, v.val.eval x = 0) : v = 0 := by
  apply Submodule.coe_eq_zero.mp
  by_contra ne
  exact ne (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' v.val B hv
    (lt_of_lt_of_le ((natDegree_lt_iff_degree_lt ne).mpr (mem_degreeLT.mp v.property)) h))

private theorem site_bound (V : Submodule F (degreeLT F k)) (hne : V ≠ ⊥) (B : Finset F)
    (vanish : ∀ v ∈ V, ∀ a ∈ B, v.val.eval a = 0) : B.card ≤ k := by
  by_contra h
  apply hne
  exact (Submodule.eq_bot_iff V).mpr fun v hv => low_zero B (by omega) (vanish v hv)

private theorem low_disjoint (V : Submodule F (degreeLT F k)) (B : Finset F)
    (vanish : ∀ v ∈ V, ∀ a ∈ B, v.val.eval a = 0) (bound : B.card ≤ k)
    (p : degreeLT F B.card)
    (hp : Submodule.inclusion (degreeLT_mono bound) p ∈ V) : p = 0 := by
  apply low_zero B le_rfl
  intro x hx
  have he := vanish _ hp x hx
  rw [Submodule.coe_inclusion] at he
  exact he

/-- Polynomials of degree below the number of common zeros form a subspace
disjoint from V. This gives the full dimension saving. -/
theorem common_zeros (V : Submodule F (degreeLT F k)) (hne : V ≠ ⊥) (B : Finset F)
    (vanish : ∀ v ∈ V, ∀ a ∈ B, v.val.eval a = 0) :
    B.card + finrank F V ≤ k := by
  have : Module.Finite F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  have h := site_bound V hne B vanish
  have b := independent V (Submodule.inclusion (degreeLT_mono h))
    (Submodule.inclusion_injective _) (low_disjoint V B vanish h)
  rw [size, size] at b
  exact b

variable {E : Finset F} {contact : F → ℕ} {Δ : ℕ}

/-- Sites where the ordinary separant bound is attained. -/
def saturated (E : Finset F) (contact : F → ℕ) (S : F[X]) : Finset F :=
  E.filter fun x => contact x = S.rootMultiplicity x + 1

/-- The separant pays for all contact except one unit per saturated site. -/
theorem contact_sum (chain : ∀ x ∈ E, Chain A r x (contact x)) (nz : A r ≠ 0) :
    ∑ x ∈ E, contact x ≤ (A r).natDegree + (saturated E contact (A r)).card := by
  have h := sum_le_sum (s := E) fun x hx => show contact x ≤ (A r).rootMultiplicity x +
      (if contact x = (A r).rootMultiplicity x + 1 then 1 else 0) by
    have := (chain x hx).bound nz
    split <;> omega
  rw [sum_add_distrib, sum_boole, Nat.cast_id] at h
  exact h.trans (Nat.add_le_add_right (sum_rootMultiplicity_le_natDegree E) _)

/-- Sharp contact bound in arbitrary order r. The degree input is the weighted
separant bound written additively with message degree at most k − 1. -/
theorem sharp (chain : ∀ x ∈ E, Chain A r x (contact x)) (nz : A r ≠ 0)
    (degree : (A r).natDegree + k ≤ Δ + r + 1)
    (nonzero : LinearMap.ker (variation A r k) ≠ ⊥) :
    (saturated E contact (A r)).card + finrank F (LinearMap.ker (variation A r k)) ≤ k ∧
      (∑ x ∈ E, contact x) + finrank F (LinearMap.ker (variation A r k)) ≤ Δ + r + 1 := by
  have b := common_zeros _ nonzero (saturated E contact (A r)) (by
    intro v hv x hx
    obtain ⟨he, hs⟩ := mem_filter.mp hx
    exact (chain x he).vanish nz hs hv)
  have s := contact_sum chain nz
  exact ⟨b, by omega⟩

/-- Above the order-r allowance, the polynomial linearization has zero kernel. -/
theorem ker_eq_bot (chain : ∀ x ∈ E, Chain A r x (contact x)) (nz : A r ≠ 0)
    (degree : (A r).natDegree + k ≤ Δ + r + 1)
    (excess : Δ + r < ∑ x ∈ E, contact x) :
    LinearMap.ker (variation A r k) = ⊥ := by
  by_contra ne
  have : Module.Finite F (degreeLT F k) := Module.Finite.equiv (degreeLTEquiv F k).symm
  have pos : 0 < finrank F (LinearMap.ker (variation A r k)) :=
    finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr ne)
  have := (sharp chain nz degree ne).2
  omega

/-- In order four, the allowance is four regardless of the number of hits. -/
theorem fourth_order (chain : ∀ x ∈ E, Chain A 4 x (contact x)) (nz : A 4 ≠ 0)
    (degree : (A 4).natDegree + k ≤ Δ + 5)
    (excess : Δ + 4 < ∑ x ∈ E, contact x) :
    LinearMap.ker (variation A 4 k) = ⊥ :=
  ker_eq_bot chain nz degree excess

#print axioms Chain.orders
#print axioms Chain.vanish
#print axioms sharp
#print axioms fourth_order

end ProximityGap.SaturatedContact
