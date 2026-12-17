/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib

/-!
# S16 lane 11: no better than square-root cancellation on any short progression of dilates

Swarm 2026-12-16, lane 11.  This is the finite-field transfer of the mechanism of
arXiv:2508.18394 (Bazin, *Exponential sums over primes are unbounded*, Theorem 8): there the
large sieve is used as a *lower* bound for the mean square of an exponential sum over short
intervals.  For subgroup periods the corresponding statement needs no arithmetic input at
all: a positive kernel on the frequency side has a diagonal that cannot cancel.

## Statement

Let `F` be a finite commutative ring, `ψ` an additive character of `F` into `ℂ`, `D` a finite
subset of `F` with `n = |D|` elements, and `eta ψ D b = ∑_{x ∈ D} ψ (b x)`.

* `kernel_identity` :
  `∑_{x,y ∈ D} |∑_{i<K} ψ (i b (x - y))|² = ∑_{i,j<K} |eta ψ D ((i - j) b)|²`
  (the Fejér-kernel form of the mean square of the period over the progression `{k b}`).
* `exists_large_period_in_progression` : for every `b` and every `K ≥ 2` there is `0 < k < K`
  with `n (K - n) ≤ (K - 1) |eta ψ D (k b)|²`.
* `exists_period_sq_ge_half` : in particular, if `K ≥ 2 n` and `n ≥ 1`, some `0 < k < K` has
  `|eta ψ D (k b)|² ≥ n / 2`.

So among the first `2n` nonzero multiples of *any* frequency `b` there is one whose period has
modulus at least `√(n/2)`: the square-root scale is attained on every arithmetic progression
of dilates of length `2n`, with no hypothesis on `D`, `b` or the field.

## Scope

This is a lower bound (an Omega result) at the square-root scale *without* the logarithm.  It
does not bound any period from above and does not touch the production targets.  It shows
that the local mean square of the period family along dilate progressions is already at the
global Parseval level as soon as the progression is longer than `|D|`; the matching upper
bound for the off-diagonal part of the kernel is the small-difference pair count of the
dilate (`_G80QSmallDifferencePairForm`), which is the open object.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArkLib.ProximityGap.Frontier.S16L11DilateProgressionOmega

open Finset ComplexConjugate

variable {F : Type*} [CommRing F] [Fintype F]

/-- The period of the finite set `D` at frequency `b`. -/
noncomputable def eta (ψ : AddChar F ℂ) (D : Finset F) (b : F) : ℂ := ∑ x ∈ D, ψ (b * x)

theorem eta_zero (ψ : AddChar F ℂ) (D : Finset F) : eta ψ D 0 = (D.card : ℂ) := by
  unfold eta
  simp

theorem eta_neg (ψ : AddChar F ℂ) (D : Finset F) (c : F) :
    eta ψ D (-c) = conj (eta ψ D c) := by
  unfold eta
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_mul, AddChar.map_neg_eq_conj]

theorem normSq_eta_neg (ψ : AddChar F ℂ) (D : Finset F) (c : F) :
    Complex.normSq (eta ψ D (-c)) = Complex.normSq (eta ψ D c) := by
  rw [eta_neg, Complex.normSq_conj]

private theorem sum4_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → α → β → β → ℂ) :
    ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ t, ∑ j ∈ t, f x y i j
      = ∑ i ∈ t, ∑ j ∈ t, ∑ x ∈ s, ∑ y ∈ s, f x y i j := by
  calc ∑ x ∈ s, ∑ y ∈ s, ∑ i ∈ t, ∑ j ∈ t, f x y i j
      = ∑ x ∈ s, ∑ i ∈ t, ∑ y ∈ s, ∑ j ∈ t, f x y i j :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ t, ∑ x ∈ s, ∑ y ∈ s, ∑ j ∈ t, f x y i j := Finset.sum_comm
    _ = ∑ i ∈ t, ∑ x ∈ s, ∑ j ∈ t, ∑ y ∈ s, f x y i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ i ∈ t, ∑ j ∈ t, ∑ x ∈ s, ∑ y ∈ s, f x y i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- **Kernel identity.** The mean square of the period over the differences of the
progression `{i b : i < K}` is the sum of a positive kernel over pairs of `D`. -/
theorem kernel_identity (ψ : AddChar F ℂ) (D : Finset F) (b : F) (K : ℕ) :
    ∑ x ∈ D, ∑ y ∈ D, Complex.normSq (∑ i ∈ range K, ψ ((i : F) * b * (x - y)))
      = ∑ i ∈ range K, ∑ j ∈ range K,
          Complex.normSq (eta ψ D (((i : F) - (j : F)) * b)) := by
  have hC : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * conj z :=
    fun z => (Complex.mul_conj z).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, hC]
  have hL : ∀ x y : F,
      (∑ i ∈ range K, ψ ((i : F) * b * (x - y)))
          * conj (∑ i ∈ range K, ψ ((i : F) * b * (x - y)))
        = ∑ i ∈ range K, ∑ j ∈ range K,
            ψ (((i : F) - (j : F)) * b * x) * conj (ψ (((i : F) - (j : F)) * b * y)) := by
    intro x y
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hR : ∀ c : F,
      eta ψ D c * conj (eta ψ D c) = ∑ x ∈ D, ∑ y ∈ D, ψ (c * x) * conj (ψ (c * y)) := by
    intro c
    unfold eta
    rw [map_sum, Finset.sum_mul_sum]
  simp only [hL, hR]
  exact sum4_comm D (range K) _

/-- **Large period in every progression of dilates.** -/
theorem exists_large_period_in_progression (ψ : AddChar F ℂ) (D : Finset F) (b : F)
    {K : ℕ} (hK : 2 ≤ K) :
    ∃ k : ℕ, 0 < k ∧ k < K ∧
      (D.card : ℝ) * ((K : ℝ) - D.card)
        ≤ ((K : ℝ) - 1) * Complex.normSq (eta ψ D ((k : F) * b)) := by
  by_contra! h
  set n : ℝ := (D.card : ℝ) with hn
  have hK1 : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  -- lower bound: the diagonal of the kernel
  have hlow : n * ((K : ℝ) * K)
      ≤ ∑ x ∈ D, ∑ y ∈ D, Complex.normSq (∑ i ∈ range K, ψ ((i : F) * b * (x - y))) := by
    have hdiag : ∀ x ∈ D, (K : ℝ) * K
        ≤ ∑ y ∈ D, Complex.normSq (∑ i ∈ range K, ψ ((i : F) * b * (x - y))) := by
      intro x hx
      have h1 : Complex.normSq (∑ i ∈ range K, ψ ((i : F) * b * (x - x))) = (K : ℝ) * K := by
        simp [Complex.normSq_natCast]
      rw [← h1]
      exact Finset.single_le_sum
        (f := fun y => Complex.normSq (∑ i ∈ range K, ψ ((i : F) * b * (x - y))))
        (fun y _ => Complex.normSq_nonneg _) hx
    calc n * ((K : ℝ) * K) = ∑ _x ∈ D, (K : ℝ) * K := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hdiag
  rw [kernel_identity] at hlow
  -- upper bound: every off-diagonal term is small by `h`
  have hoff : ∀ i ∈ range K, ∀ j ∈ (range K).erase i,
      ((K : ℝ) - 1) * Complex.normSq (eta ψ D (((i : F) - (j : F)) * b))
        < n * ((K : ℝ) - n) := by
    intro i hi j hj
    rw [Finset.mem_erase] at hj
    have hiK := Finset.mem_range.mp hi
    have hjK := Finset.mem_range.mp hj.2
    rcases Nat.lt_or_gt_of_ne hj.1 with hlt | hgt
    · -- j < i
      have hc : ((i : F) - (j : F)) = ((i - j : ℕ) : F) := by
        rw [Nat.cast_sub (le_of_lt hlt)]
      rw [hc]
      exact h (i - j) (Nat.sub_pos_of_lt hlt) (lt_of_le_of_lt (Nat.sub_le i j) hiK)
    · -- i < j
      have hc : ((i : F) - (j : F)) * b = -(((j - i : ℕ) : F) * b) := by
        rw [Nat.cast_sub (le_of_lt hgt)]
        ring
      rw [hc, normSq_eta_neg]
      exact h (j - i) (Nat.sub_pos_of_lt hgt) (lt_of_le_of_lt (Nat.sub_le j i) hjK)
  have hrow : ∀ i ∈ range K,
      ((K : ℝ) - 1) * ∑ j ∈ range K, Complex.normSq (eta ψ D (((i : F) - (j : F)) * b))
        < ((K : ℝ) - 1) * (n * n) + ((K : ℝ) - 1) * (n * ((K : ℝ) - n)) := by
    intro i hi
    have hne : ((range K).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi, Finset.card_range]
      omega
    have hsplit := Finset.add_sum_erase (range K)
      (fun j => Complex.normSq (eta ψ D (((i : F) - (j : F)) * b))) hi
    have hii : Complex.normSq (eta ψ D (((i : F) - (i : F)) * b)) = n * n := by
      rw [sub_self, zero_mul, eta_zero, Complex.normSq_natCast]
    have hsum : ∑ j ∈ (range K).erase i,
        ((K : ℝ) - 1) * Complex.normSq (eta ψ D (((i : F) - (j : F)) * b))
          < ∑ _j ∈ (range K).erase i, n * ((K : ℝ) - n) :=
      Finset.sum_lt_sum_of_nonempty hne (hoff i hi)
    have hcard : (((range K).erase i).card : ℝ) = (K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hi, Finset.card_range, Nat.cast_sub (by omega)]
      simp
    rw [Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum] at hsum
    rw [← hsplit, hii, mul_add]
    linarith
  have hneK : (range K).Nonempty := by
    rw [Finset.nonempty_range_iff]
    omega
  have htot := Finset.sum_lt_sum_of_nonempty hneK hrow
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htot
  have hlow' := mul_le_mul_of_nonneg_left hlow hK1
  nlinarith

/-- Among the first `2n` nonzero multiples of any frequency there is a period of squared
modulus at least `n / 2`. -/
theorem exists_period_sq_ge_half (ψ : AddChar F ℂ) (D : Finset F) (b : F)
    {K : ℕ} (hD : 1 ≤ D.card) (hK : 2 * D.card ≤ K) :
    ∃ k : ℕ, 0 < k ∧ k < K ∧
      (D.card : ℝ) / 2 ≤ Complex.normSq (eta ψ D ((k : F) * b)) := by
  obtain ⟨k, hk0, hkK, hk⟩ :=
    exists_large_period_in_progression ψ D b (K := K) (by omega)
  refine ⟨k, hk0, hkK, ?_⟩
  have hn1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD
  have hKn : 2 * (D.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hpos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hN := Complex.normSq_nonneg (eta ψ D ((k : F) * b))
  -- n (K - n) ≥ n K / 2 ≥ (K - 1) n / 2
  rw [← not_lt]
  intro hlt
  have h1 : ((K : ℝ) - 1) * Complex.normSq (eta ψ D ((k : F) * b))
      < ((K : ℝ) - 1) * ((D.card : ℝ) / 2) := mul_lt_mul_of_pos_left hlt hpos
  nlinarith

#print axioms kernel_identity
#print axioms exists_large_period_in_progression
#print axioms exists_period_sq_ge_half

end ArkLib.ProximityGap.Frontier.S16L11DilateProgressionOmega
