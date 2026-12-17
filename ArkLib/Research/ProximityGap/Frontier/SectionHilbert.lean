/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.MvPolynomial.WeightedDegree.Products
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Data.Set.Card

/-! # Two proper equations in the filtered section estimate

The initial pair in filtered-incidence.md consists of a prime equation
and a proper section. Their respective spaces of bounded multiples
intersect in exactly the bounded multiples of the product. This yields
an upper bound on the Hilbert function in every filtration level,
including levels where the shifted exponent sets are empty.
-/
set_option autoImplicit false

open MvPolynomial Module
noncomputable section
namespace ProximityGap.SectionHilbert

variable {σ K : Type*} [Field K]

/-- Simultaneous total degree and derivative weight limits. Use additive
shifts to retain the empty set if a cap is smaller than its shift. -/
def indices (w : σ → ℕ) (a b d z : ℕ) : Set (σ →₀ ℕ) :=
  {e | d + Finsupp.weight (fun _ => (1 : ℕ)) e ≤ a ∧ z + Finsupp.weight w e ≤ b}

def slice (K : Type*) [Field K] (w : σ → ℕ) (a b d z : ℕ) :
    Submodule K (MvPolynomial σ K) :=
  restrictSupport K (indices w a b d z)

def deg (P : MvPolynomial σ K) : ℕ := weightedTotalDegree (fun _ => (1 : ℕ)) P

variable (w : σ → ℕ) (a b : ℕ)

/-- Image of the shifted source under multiplication by P. -/
def multiples (P : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) :=
  (slice K w a b (deg P) (weightedTotalDegree w P)).map (LinearMap.mulLeft K P)

private theorem mem_slice {P : MvPolynomial σ K} (hp : P ≠ 0) {d z : ℕ} :
    P ∈ slice K w a b d z ↔ d + deg P ≤ a ∧ z + weightedTotalDegree w P ≤ b := by
  constructor
  · intro h
    obtain ⟨i,hi,hei⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hp) (Finsupp.weight (fun _ => (1:ℕ)))
    obtain ⟨j,hj,hej⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hp) (Finsupp.weight w)
    have ha : i ∈ indices w a b d z := h hi
    have hb : j ∈ indices w a b d z := h hj
    change deg P = _ at hei
    change weightedTotalDegree w P = _ at hej
    rw [hei,hej]
    exact ⟨ha.1,hb.2⟩
  · intro h
    change (↑P.support : Set _) ⊆ indices w a b d z
    intro i hi
    exact ⟨(Nat.add_le_add_left (le_weightedTotalDegree (fun _ => (1 : ℕ)) hi) d).trans h.1,
      (Nat.add_le_add_left (le_weightedTotalDegree w hi) z).trans h.2⟩

theorem mem_multiples {P Q : MvPolynomial σ K} (hp : P ≠ 0) :
    Q ∈ multiples w a b P ↔ P ∣ Q ∧ Q ∈ slice K w a b 0 0 := by
  by_cases hq : Q = 0
  · subst Q
    simp
  have product (R : MvPolynomial σ K) (h : P * R = Q) :
      R ∈ slice K w a b (deg P) (weightedTotalDegree w P) ↔ Q ∈ slice K w a b 0 0 := by
    have hr : R ≠ 0 := by
      intro hz
      exact hq (by rw [← h,hz,mul_zero])
    rw [mem_slice w a b hr, mem_slice w a b hq, ← h, Nat.zero_add, Nat.zero_add]
    unfold deg
    rw [weightedTotalDegree_mul _ _ _ hp hr, weightedTotalDegree_mul w _ _ hp hr]
  constructor
  · rintro ⟨R,hR,he⟩
    exact ⟨⟨R,he.symm⟩,(product R he).mp hR⟩
  · rintro ⟨⟨R,he⟩,hR⟩
    exact ⟨R,(product R he.symm).mpr hR,he.symm⟩

/-- A prime first equation suffices, with no condition on the other
equation except properness. -/
theorem intersection {H B : MvPolynomial σ K} (hp : Prime H) (proper : ¬ H ∣ B) :
    multiples w a b H ⊓ multiples w a b B = multiples w a b (H*B) := by
  have hb : B ≠ 0 := by
    intro h
    exact proper (by rw [h]; exact dvd_zero _)
  ext P
  rw [Submodule.mem_inf, mem_multiples w a b hp.ne_zero, mem_multiples w a b hb,
    mem_multiples w a b (mul_ne_zero hp.ne_zero hb)]
  constructor
  · rintro ⟨⟨hh,hm⟩,⟨⟨Q,rfl⟩,_⟩⟩
    obtain ⟨R,hr⟩ := (hp.dvd_or_dvd hh).resolve_left proper
    exact ⟨⟨R, by rw [hr, ← mul_assoc, mul_comm B H]⟩,hm⟩
  · rintro ⟨h,hm⟩
    exact ⟨⟨(dvd_mul_right H B).trans h,hm⟩,⟨(dvd_mul_left B H).trans h,hm⟩⟩

theorem slice_rank (K : Type*) [Field K] (d z : ℕ) :
    finrank K (slice K w a b d z) = (indices w a b d z).ncard :=
  (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem multiples_rank {P : MvPolynomial σ K} (hp : P ≠ 0) :
    finrank K (multiples w a b P) =
      (indices w a b (deg P) (weightedTotalDegree w P)).ncard := by
  have inj : Function.Injective (LinearMap.mulLeft K P) := fun _ _ h => mul_left_cancel₀ hp h
  exact (Submodule.equivMapOfInjective (LinearMap.mulLeft K P) inj
    (slice K w a b (deg P) (weightedTotalDegree w P))).symm.finrank_eq.trans
      (slice_rank w a b K _ _)

variable [Finite σ]

private theorem finite_slice (K : Type*) [Field K] (d z : ℕ) :
    FiniteDimensional K (slice K w a b d z) := by
  have hf : (indices w a b d z).Finite := by
    apply (Finsupp.finite_of_degree_le a).subset
    intro e he
    change e.degree ≤ a
    rw [Finsupp.degree_eq_weight_one]
    exact (Nat.le_add_left _ d).trans he.1
  let : Finite (indices w a b d z) := hf.to_subtype
  exact Module.Finite.of_basis (basisRestrictSupport K (indices w a b d z))

variable {A : Type*} [CommRing A] [Algebra K A]

/-- A coordinate-ring image or simultaneous evaluation map imposing H
and B has dimension bounded by two backward differences in their actual
degree pairs. Extra cancellations can make the inequality strict. -/
theorem twoCuts {H B : MvPolynomial σ K} (hp : Prime H) (proper : ¬ H ∣ B)
    (φ : MvPolynomial σ K →ₐ[K] A) (hH : φ H = 0) (hB : φ B = 0) :
    finrank K ((slice K w a b 0 0).map φ.toLinearMap) +
        (indices w a b (deg H) (weightedTotalDegree w H)).ncard +
        (indices w a b (deg B) (weightedTotalDegree w B)).ncard ≤
      (indices w a b 0 0).ncard +
        (indices w a b (deg H + deg B) (weightedTotalDegree w H + weightedTotalDegree w B)).ncard := by
  have hb : B ≠ 0 := by
    intro h
    exact proper (by rw [h]; exact dvd_zero _)
  let S := slice K w a b 0 0
  let f := φ.toLinearMap.domRestrict S
  have sf : FiniteDimensional K S := finite_slice w a b K 0 0
  have mf (P : MvPolynomial σ K) : FiniteDimensional K (multiples w a b P) := by
    have hf := finite_slice w a b K (deg P) (weightedTotalDegree w P)
    unfold multiples
    infer_instance
  have mh := mf H
  have mb := mf B
  have vanishes (P : MvPolynomial σ K) (hP : P ≠ 0) (hz : φ P = 0) :
      multiples w a b P ≤ (LinearMap.ker f).map S.subtype := by
    intro Q hQ
    obtain ⟨⟨R,hr⟩,hS⟩ := (mem_multiples w a b hP).mp hQ
    refine ⟨⟨Q,hS⟩,?_,rfl⟩
    change φ Q = 0
    rw [hr,map_mul,hz,zero_mul]
  have bound := Submodule.finrank_mono
    (sup_le (vanishes H hp.ne_zero hH) (vanishes B hb hB))
  rw [Submodule.finrank_map_subtype_eq] at bound
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (multiples w a b H) (multiples w a b B)
  rw [intersection w a b hp proper, multiples_rank w a b (mul_ne_zero hp.ne_zero hb),
    multiples_rank w a b hp.ne_zero, multiples_rank w a b hb] at dim
  have hd : deg (H*B) = deg H + deg B := weightedTotalDegree_mul _ H B hp.ne_zero hb
  rw [hd, weightedTotalDegree_mul w H B hp.ne_zero hb] at dim
  have rank := f.finrank_range_add_finrank_ker
  have hr : LinearMap.range f = S.map φ.toLinearMap := LinearMap.range_domRestrict S φ.toLinearMap
  rw [hr] at rank
  have hsize : finrank K S = (indices w a b 0 0).ncard := slice_rank w a b K 0 0
  change finrank K (S.map φ.toLinearMap) + _ + _ ≤ _
  omega

#print axioms intersection
#print axioms twoCuts

end ProximityGap.SectionHilbert
