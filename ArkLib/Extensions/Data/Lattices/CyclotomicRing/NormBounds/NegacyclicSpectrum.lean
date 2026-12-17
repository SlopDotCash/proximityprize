/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectral bound for negacyclic multiplication

A uniform bound on the values of a multiplier at the odd powers of a primitive
$2d$-th root gives a Euclidean norm bound for multiplication modulo $X^d + 1$.
This proves the upper bound in [DBKVBGLZT26], equation (287), for integer inputs.
The mathematical views use Mathlib's noncomputable polynomial and complex arithmetic.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

open Polynomial
open scoped ComplexConjugate

namespace ArkLib.Lattices.CyclotomicModulus.NegacyclicSpectrum

variable {d : ℕ} {ζ : ℂ}

/-- The degree-below-$d$ representative with coefficients in ascending order. -/
noncomputable def reprPoly (c : Fin d → ℤ) : ℤ[X] :=
  ∑ j, C (c j) * X ^ j.val

/-- Evaluation at the $k$-th odd power of $ζ$, starting with $ζ$ itself. -/
noncomputable def spectrum (ζ : ℂ) (c : Fin d → ℤ) (k : ℕ) : ℂ :=
  ∑ j, (c j : ℂ) * (ζ ^ (2 * k + 1)) ^ j.val

private theorem odd_orthogonality (hd : 0 < d) (hζ : IsPrimitiveRoot ζ (2 * d))
    (i j : Fin d) :
    ∑ k ∈ Finset.range d, (ζ ^ (2 * k + 1)) ^ i.val * conj ((ζ ^ (2 * k + 1)) ^ j.val) =
      if i = j then (d : ℂ) else 0 := by
  have hζ₁ := hζ.norm'_eq_one (by positivity)
  by_cases hij : i = j
  · subst j
    simp [-map_pow, Complex.mul_conj', norm_pow, hζ₁]
  rw [ite_eq_right hij]
  let r := ζ ^ i.val * conj (ζ ^ j.val)
  have hr : r ^ 2 ≠ 1 := by
    intro heq
    have hs : IsPrimitiveRoot (ζ ^ 2) d := hζ.pow (by positivity) rfl
    apply hij
    apply Fin.ext
    apply hs.pow_inj i.isLt j.isLt
    have hj : (ζ ^ j.val) * conj (ζ ^ j.val) = 1 := by
      simp [-map_pow, Complex.mul_conj', norm_pow, hζ₁]
    rw [pow_right_comm ζ 2, pow_right_comm ζ 2]
    apply mul_right_cancel₀ (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one hj))
    rw [← mul_pow, ← mul_pow, hj, one_pow]
    exact heq
  have hpow : (r ^ 2) ^ d = 1 := by
    unfold r
    rw [← pow_mul, mul_pow, ← map_pow, pow_right_comm ζ i.val,
      pow_right_comm ζ j.val, hζ.pow_eq_one]
    simp
  have hsum : ∑ k ∈ Finset.range d, (r ^ 2) ^ k = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hr)
    rw [geom_sum_mul, hpow, sub_self]
  calc
    _ = ∑ k ∈ Finset.range d, (r ^ 2) ^ k * r := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul r, ← pow_succ]
      unfold r
      rw [mul_pow, ← map_pow, pow_right_comm ζ i.val, pow_right_comm ζ j.val]
    _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

/-- The sum of squared magnitudes over the odd powers of a primitive $2d$-th root
is $d$ times the sum of squared coefficients. -/
theorem parseval (hd : 0 < d) (hζ : IsPrimitiveRoot ζ (2 * d)) (x : Fin d → ℤ) :
    ∑ k ∈ Finset.range d, ‖spectrum ζ x k‖ ^ 2 = d * ∑ j, (x j : ℝ) ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.mul_conj',
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast]
  simp only [spectrum, map_sum, map_mul, map_intCast, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [mul_mul_mul_comm _ _ (x i : ℂ), ← Finset.mul_sum,
    odd_orthogonality hd hζ]
  simp [sq, mul_comm]

private theorem spectrum_eq_aeval (c : Fin d → ℤ) (k : ℕ) :
    spectrum ζ c k = aeval (ζ ^ (2 * k + 1)) (reprPoly c) := by
  simp [spectrum, reprPoly]

private theorem spectrum_mul {c x y : Fin d → ℤ}
    (hζ : IsPrimitiveRoot ζ (2 * d)) (hd : 0 < d)
    (hprod : X ^ d + 1 ∣ reprPoly c * reprPoly x - reprPoly y) (k : ℕ) :
    spectrum ζ y k = spectrum ζ c k * spectrum ζ x k := by
  have hneg : ζ ^ d = -1 :=
    (hζ.pow (by positivity) (Nat.mul_comm 2 d)).eq_neg_one_of_two_right
  have hroot : (ζ ^ (2 * k + 1)) ^ d = -1 := by
    rw [pow_right_comm, hneg, pow_succ, pow_mul]
    simp
  obtain ⟨p, hp⟩ := hprod
  have heval := congrArg (aeval (ζ ^ (2 * k + 1))) hp
  simp only [map_sub, map_mul, map_add, map_pow, aeval_X, map_one, hroot,
    neg_add_cancel, zero_mul, sub_eq_zero] at heval
  simpa only [spectrum_eq_aeval] using heval.symm

/-- If every odd frequency of the multiplier has magnitude at most $T$,
negacyclic multiplication increases the squared Euclidean norm by at most a factor $T^2$. -/
theorem sum_sq_le_of_spectrum_le (hd : 0 < d) (hζ : IsPrimitiveRoot ζ (2 * d))
    {c x y : Fin d → ℤ} {T : ℝ}
    (hprod : X ^ d + 1 ∣ reprPoly c * reprPoly x - reprPoly y)
    (h : ∀ k : ℕ, k < d → ‖spectrum ζ c k‖ ≤ T) :
    ∑ j, (y j : ℝ) ^ 2 ≤ T ^ 2 * ∑ j, (x j : ℝ) ^ 2 := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0 : ℝ) < d)
  rw [mul_left_comm (d : ℝ), ← parseval hd hζ, ← parseval hd hζ, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [spectrum_mul hζ hd hprod, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h k (Finset.mem_range.mp hk)) 2) (sq_nonneg _)

end ArkLib.Lattices.CyclotomicModulus.NegacyclicSpectrum
