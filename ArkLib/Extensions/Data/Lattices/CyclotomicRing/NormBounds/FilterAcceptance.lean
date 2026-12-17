/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (7e83bf8da0bafca1c870d11c4a80c3d463337ddb).
-/
module

public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.OperatorFilter

/-!
# Lower bounds on the number of accepted challenges

A challenge rejected by the fixed-point filter must reach the reduced threshold at
some representative frequency. A union bound therefore suffices even when the
frequencies are dependent. A polynomial majorant and matching moments give one
way to certify each tail count. A nonnegative Bernstein expansion on each
subinterval suffices to check the polynomial bounds.

## References

* [Dao, Q. et al., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26], Appendix H.2, equations (293)–(295) and the cardinality
  claim of Theorem H.2. See the [paper page](../../../../../../docs/kb/papers/DBKVBGLZT26.md).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.OperatorFilter

open ArkLib.Lattices.CyclotomicModulus.NegacyclicSpectrum

variable {d p q s : ℕ} {C : Finset (Fin d → ℤ)} {a : Table d} {ζ : ℂ} {τ : ℝ}

/-- If at most a fraction `bound` of the family reaches the positive reduced threshold
at each representative frequency, at least a fraction $1 - ⌈d/2⌉ \,\mathrm{bound}$
passes the filter. The same margin `s` must cover every challenge's rounding error. -/
theorem card_accepts_ge_of_tail (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (hq : 0 < q) (hs : ∀ c ∈ C, 8 * radius a c ^ 2 < (s : ℤ) ^ 2)
    (hτ : τ = (p : ℝ) / q - s / (a.scale : ℝ)) (hpos : 0 < τ) {bound : ℝ}
    (htail : ∀ k ∈ Finset.range ((d + 1) / 2),
      ((C.filter fun c ↦ τ ^ 2 ≤ ‖spectrum ζ c k‖ ^ 2).card : ℝ) ≤ C.card * bound) :
    (C.card : ℝ) * (1 - (((d + 1) / 2 : ℕ) : ℝ) * bound) ≤
      (C.filter fun c ↦ accepts a c p q).card := by
  let K := Finset.range ((d + 1) / 2)
  let tail := fun k ↦ C.filter fun c ↦ τ ^ 2 ≤ ‖spectrum ζ c k‖ ^ 2
  let good := C.filter fun c ↦ accepts a c p q
  have cover : C ⊆ good ∪ K.biUnion tail := by
    intro c hc
    apply Finset.mem_union.mpr
    refine or_iff_not_imp_left.mpr fun h ↦ ?_
    by_contra hbad
    have small (k : ℕ) (hk : k < (d + 1) / 2) : ‖spectrum ζ c k‖ < τ := by
      apply (sq_lt_sq₀ (norm_nonneg _) hpos.le).mp
      exact lt_of_not_ge fun hge ↦ hbad (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hc, hge⟩⟩)
    apply h
    refine Finset.mem_filter.mpr ⟨hc, accepts_of_norm_spectrum_lt ha hζ hq (hs c hc) ?_⟩
    intro k hk
    rw [← hτ]
    by_cases hk' : k < (d + 1) / 2
    · exact small k hk'
    rw [← norm_spectrum_reflect hζ c k hk]
    exact small _ (by omega)
  have count : C.card ≤ good.card + ∑ k ∈ K, (tail k).card :=
    (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have total : (C.card : ℝ) ≤ good.card + ∑ k ∈ K, ((tail k).card : ℝ) := by
    exact_mod_cast count
  have hsum := total.trans (add_le_add_right (Finset.sum_le_sum htail) _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  change _ ≤ (good.card : ℝ)
  linarith only [hsum]

/-- At a point on the unit circle, the squared magnitude of every spectral value
is bounded by the square of the sum of absolute coefficients. -/
theorem norm_spectrum_sq_le_sum_abs_sq (hζ : ‖ζ‖ = 1) (c : Fin d → ℤ) (k : ℕ) :
    ‖spectrum ζ c k‖ ^ 2 ≤ (∑ j, |(c j : ℝ)|) ^ 2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold NegacyclicSpectrum.spectrum
  exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, hζ])

open Polynomial in
/-- A nonnegative Bernstein expansion of the polynomial minus `lower` certifies a
lower bound on a closed interval. The weights include the binomial coefficients
and the scaling by the interval width. -/
theorem le_sum_of_bernstein {I : Finset ℕ} {coeff : ℕ → ℝ} {lo hi lower : ℝ}
    (n : ℕ) (weight : ℕ → ℝ)
    (hw : ∀ i ∈ Finset.range (n + 1), 0 ≤ weight i)
    (heq : (∑ i ∈ I, Polynomial.C (coeff i) * X ^ i) - Polynomial.C lower =
      ∑ i ∈ Finset.range (n + 1),
        Polynomial.C (weight i) * (X - Polynomial.C lo) ^ i * (Polynomial.C hi - X) ^ (n - i)) :
    ∀ x ∈ Set.Icc lo hi, lower ≤ ∑ i ∈ I, coeff i * x ^ i := by
  rintro x ⟨hlo, hhi⟩
  have h := congrArg (eval x) heq
  simp only [eval_sub, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X] at h
  rw [← sub_nonneg, h]
  exact Finset.sum_nonneg fun i hmem ↦ mul_nonneg
    (mul_nonneg (hw i hmem) (pow_nonneg (sub_nonneg.mpr hlo) _))
    (pow_nonneg (sub_nonneg.mpr hhi) _)

/-- A polynomial that is nonnegative on the support interval and at least one above
the cutoff bounds the tail count by its moment expansion. The moment identities
use sums, so the family may be empty and the coefficients may have either sign. -/
theorem card_tail_le_of_moments {α : Type*} {S : Finset α} {X : α → ℝ} {B t : ℝ}
    {I : Finset ℕ} {coeff M : ℕ → ℝ}
    (hsupp : ∀ c ∈ S, X c ∈ Set.Icc 0 B)
    (hmom : ∀ i ∈ I, ∑ c ∈ S, X c ^ i = S.card * M i)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) B, 0 ≤ ∑ i ∈ I, coeff i * x ^ i)
    (hmajor : ∀ x ∈ Set.Icc t B, 1 ≤ ∑ i ∈ I, coeff i * x ^ i) :
    ((S.filter fun c ↦ t ≤ X c).card : ℝ) ≤ S.card * ∑ i ∈ I, coeff i * M i := by
  calc
    _ = ∑ c ∈ S, if t ≤ X c then (1 : ℝ) else 0 := by rw [← Finset.sum_filter]; simp
    _ ≤ ∑ c ∈ S, ∑ i ∈ I, coeff i * X c ^ i := by
      refine Finset.sum_le_sum fun c hc ↦ ?_
      split
      · exact hmajor _ ⟨by assumption, (hsupp c hc).2⟩
      · exact hnonneg _ (hsupp c hc)
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.mul_sum, hmom i hi, mul_left_comm]

/-- Matching moments of the squared magnitudes at each representative frequency
turn a single polynomial majorant into a lower bound on the accepted cardinality.
The caller supplies the support bound, moment identities and interval inequalities. -/
theorem card_accepts_ge_of_moments (ha : a.Accurate ζ) (hζ : ζ ^ (2 * d) = 1)
    (hq : 0 < q) (hs : ∀ c ∈ C, 8 * radius a c ^ 2 < (s : ℤ) ^ 2)
    (hτ : τ = (p : ℝ) / q - s / (a.scale : ℝ)) (hpos : 0 < τ)
    {I : Finset ℕ} {coeff M : ℕ → ℝ} {B : ℝ}
    (hsupp : ∀ k ∈ Finset.range ((d + 1) / 2), ∀ c ∈ C, ‖spectrum ζ c k‖ ^ 2 ≤ B)
    (hmom : ∀ k ∈ Finset.range ((d + 1) / 2), ∀ i ∈ I,
      ∑ c ∈ C, (‖spectrum ζ c k‖ ^ 2) ^ i = C.card * M i)
    (hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) B, 0 ≤ ∑ i ∈ I, coeff i * x ^ i)
    (hmajor : ∀ x ∈ Set.Icc (τ ^ 2) B, 1 ≤ ∑ i ∈ I, coeff i * x ^ i) :
    (C.card : ℝ) * (1 - (((d + 1) / 2 : ℕ) : ℝ) * ∑ i ∈ I, coeff i * M i) ≤
      (C.filter fun c ↦ accepts a c p q).card := by
  refine card_accepts_ge_of_tail ha hζ hq hs hτ hpos fun k hk ↦ ?_
  exact card_tail_le_of_moments (X := fun c ↦ ‖spectrum ζ c k‖ ^ 2)
    (fun c hc ↦ ⟨sq_nonneg _, hsupp k hk c hc⟩) (hmom k hk) hnonneg hmajor

end ArkLib.Lattices.CyclotomicModulus.OperatorFilter
