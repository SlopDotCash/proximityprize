/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.Module

/-! # Bounding interpolation dimension by ranks of successive weight bands

A column is a scalar and jet monomial, carrying a polynomial coefficient
in the site variable. Its shift can be any natural weight, in particular
the jet degree times the message degree bound. The coefficient vectors in a
single weight layer detect independence over the rational function field.
-/

set_option autoImplicit false
namespace ProximityGap.McaRankBands

open Polynomial Finset Module
noncomputable section

variable {ι F : Type*} [Field F]

/-- Read the coefficient of weight n after shifting each column by w. -/
def layer (w : ι → ℕ) (n : ℕ) : (ι → F[X]) →ₗ[F] (ι → F) where
  toFun p j := (p j * X ^ w j).coeff n
  map_add' p q := by ext; simp [add_mul]
  map_smul' a p := by ext; simp

/-- Pick the highest nonzero polynomial multiplier in any proposed
relation. Its leading coefficients would give a scalar relation. -/
theorem independent_polynomial {τ : Type*} [Finite τ] (w : ι → ℕ) (n : ℕ)
    (p : τ → ι → F[X]) (hw : ∀ i j, (p i j * X ^ w j).natDegree ≤ n)
    (hli : LinearIndependent F (fun i => layer w n (p i))) :
    LinearIndependent F[X] p := by
  classical
  let _ := Fintype.ofFinite τ
  by_contra h
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image
    (univ.filter fun t => g t ≠ 0) (fun t => (g t).natDegree)
    ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let m := (g k).natDegree
  have hm (t : τ) : (g t).natDegree ≤ m := by
    by_cases ht : g t = 0
    · simp [ht]
    exact hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  have rel : ∑ t, (g t).coeff m • layer w n (p t) = 0 := by
    funext j
    have hx := congrArg (fun v : ι → F[X] => (v j * X ^ w j).coeff (m + n)) hg
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc,
      finsetSum_coeff, Pi.zero_apply, zero_mul, coeff_zero] at hx
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    convert hx using 1
    exact sum_congr rfl fun t _ => (coeff_mul_add_eq_of_natDegree_le (hm t) (hw t j)).symm
  have hz := Fintype.linearIndependent_iff.mp hli _ rel k
  exact (mem_filter.mp hk).2 (leadingCoeff_eq_zero.mp hz)

variable (K : Type*) [Field K] [Algebra F[X] K]

/-- Coordinatewise inclusion in any fraction field of the site polynomial ring. -/
def extend : (ι → F[X]) →ₗ[F[X]] (ι → K) where
  toFun p j := algebraMap F[X] K (p j)
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp [Algebra.smul_def]

theorem independent_fraction [IsFractionRing F[X] K]
    {τ : Type*} [Finite τ] (w : ι → ℕ) (n : ℕ)
    (p : τ → ι → F[X]) (hw : ∀ i j, (p i j * X ^ w j).natDegree ≤ n)
    (hli : LinearIndependent F (fun i => layer w n (p i))) :
    LinearIndependent K (fun i => extend K (p i)) := by
  apply (LinearIndependent.iff_fractionRing F[X] K).mp
  apply (independent_polynomial w n p hw hli).map' (extend K)
  rw [LinearMap.ker_eq_bot]
  intro p q h
  exact funext fun i => IsFractionRing.injective F[X] K (congrFun h i)

variable (V : Submodule F (ι → F[X])) (w : ι → ℕ)

/-- Strict weight cutoff inside the original interpolation space. -/
def cut (N : ℕ) : Submodule F V where
  carrier := {p | ∀ n, N ≤ n → layer w n p.val = 0}
  zero_mem' := by intro n _; simp
  add_mem' := by
    intro p q hp hq n hn
    rw [Submodule.coe_add, map_add, hp n hn, hq n hn, zero_add]
  smul_mem' := by
    intro a p hp n hn
    rw [Submodule.coe_smul_of_tower, map_smul, hp n hn, smul_zero]

theorem cut_mono {m n : ℕ} (h : m ≤ n) : cut V w m ≤ cut V w n :=
  fun _ hp d hd => hp d (h.trans hd)

theorem cut_zero : cut V w 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  change p = 0
  apply Subtype.ext
  funext j
  change p.val j = 0
  have hx : p.val j * X ^ w j = 0 := by
    ext n
    rw [coeff_zero]
    exact congrFun (hp n (Nat.zero_le _)) j
  exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ X_ne_zero)

/-- K-rank of the columns still available below the cutoff. -/
def rankAt (N : ℕ) :=
  finrank K (Submodule.span K (Set.range fun v : cut V w N => extend K v.val.val))

def readLayer (n : ℕ) : cut V w (n+1) →ₗ[F] (ι → F) :=
  (layer w n).comp (V.subtype.comp (cut V w (n+1)).subtype)

variable [Module.Finite F V] [Finite ι] [IsFractionRing F[X] K]

theorem layer_bound (n N : ℕ) (hn : n < N) :
    finrank F (LinearMap.range (readLayer V w n)) ≤ rankAt K V w N := by
  classical
  let f := readLayer V w n
  let b := Module.finBasis F (LinearMap.range f)
  choose v hv using fun i => f.surjective_rangeRestrict (b i)
  let p := fun i => (v i).val.val
  have hw : ∀ i j, (p i j * X ^ w j).natDegree ≤ n := by
    intro i j
    rw [natDegree_le_iff_coeff_eq_zero]
    intro d hd
    exact congrFun ((v i).property d hd) j
  have hi : LinearIndependent F (fun i => layer w n (p i)) := by
    have h := b.linearIndependent.map' (LinearMap.range f).subtype
      (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
    convert h using 1
    funext i
    exact congrArg Subtype.val (hv i)
  have hK := independent_fraction K w n p hw hi
  have hle : Submodule.span K (Set.range fun i => extend K (p i)) ≤
      Submodule.span K (Set.range fun v : cut V w N => extend K v.val.val) := by
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨(v i).val, cut_mono V w hn (v i).property⟩, rfl⟩
  have hb := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hK, Fintype.card_fin] at hb
  exact hb

omit [Module.Finite F V] [Finite ι] in
/-- The kernel of the top coefficient drops the strict cutoff by one. -/
private theorem kernel_eq (n : ℕ) :
    (LinearMap.ker (readLayer V w n)).map (cut V w (n+1)).subtype = cut V w n := by
  ext p
  constructor
  · rintro ⟨v, hv, rfl⟩ d hd
    rcases hd.eq_or_lt with h | h
    · subst d
      exact LinearMap.mem_ker.mp hv
    exact v.property d h
  · intro hp
    refine ⟨⟨p, cut_mono V w (Nat.le_succ _) hp⟩, ?_, rfl⟩
    exact LinearMap.mem_ker.mpr (hp n le_rfl)

theorem one_step (n N : ℕ) (hn : n < N) :
    finrank F (cut V w (n+1)) ≤ rankAt K V w N + finrank F (cut V w n) := by
  have hr := LinearMap.finrank_range_add_finrank_ker (K := F) (V := ↥(cut V w (n+1)))
    (V₂ := ι → F) (readLayer V w n)
  have hk := Submodule.finrank_map_subtype_eq (cut V w (n+1))
    (LinearMap.ker (readLayer V w n))
  rw [kernel_eq] at hk
  have hu := layer_bound K V w n N hn
  omega

/-- A band of γ weights costs at most γ times the rank at its upper cutoff. -/
theorem band (N γ : ℕ) :
    finrank F (cut V w N) ≤ γ * rankAt K V w N + finrank F (cut V w (N - γ)) := by
  induction γ with
  | zero => simp
  | succ γ ih =>
    rw [Nat.succ_mul]
    by_cases h : γ < N
    · have ht := one_step K V w (N - (γ+1)) N (by omega)
      rw [show N - (γ+1) + 1 = N - γ by omega] at ht
      omega
    · rw [show N - (γ+1) = N - γ by omega]
      omega

/-- After b bands the uncounted remainder is the space at the lower cutoff. -/
theorem partial_sum (N γ b : ℕ) :
    finrank F (cut V w N) ≤
      γ * ∑ l ∈ range b, rankAt K V w (N - l * γ) + finrank F (cut V w (N - b * γ)) := by
  induction b with
  | zero =>
    rw [sum_range_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.sub_zero]
  | succ b ih =>
    rw [sum_range_succ, Nat.mul_add, Nat.succ_mul, ← Nat.sub_sub]
    have h := band K V w (N - b * γ) γ
    omega

/-- The rank-band inequality for a finite-dimensional system of polynomial
columns. Use N = m A and γ = A − D. Summand l uses level L = l + 1. -/
theorem net_le_bands (N γ b net : ℕ) (hcover : N ≤ b * γ)
    (hcap : ∀ p ∈ V, ∀ j, p j ≠ 0 → (p j).natDegree + w j < N)
    (hnet : net ≤ finrank F V) :
    net ≤ γ * ∑ l ∈ range b, rankAt K V w (N - l * γ) := by
  have htop : cut V w N = ⊤ := by
    apply eq_top_iff.mpr
    intro p _ n hn
    funext j
    change (p.val j * X ^ w j).coeff n = 0
    by_cases hp : p.val j = 0
    · simp [hp]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_mul_X_pow _ hp]
    exact lt_of_lt_of_le (hcap p.val p.property j hp) hn
  have h := partial_sum K V w N γ b
  rw [htop, finrank_top, Nat.sub_eq_zero_of_le hcover, cut_zero, finrank_bot, add_zero] at h
  exact hnet.trans h

#print axioms independent_polynomial
#print axioms independent_fraction
#print axioms layer_bound
#print axioms band
#print axioms net_le_bands

end
end ProximityGap.McaRankBands
