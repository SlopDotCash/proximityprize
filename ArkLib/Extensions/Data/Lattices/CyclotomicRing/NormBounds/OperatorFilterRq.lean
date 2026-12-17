/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (851245c6dfdeb4f8983103f7cb1393b75b82e0f5).
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.NormBounds.OperatorFilter

/-!
# Accepted multipliers in the power-of-two cyclotomic ring

The filter bounds the centered squared norm of a product in `Rq`. We lift the input
to centered integers and compute the remainder modulo $X^{2^α}+1$ over the integers.
Reducing its coefficients modulo the prime and centering can only decrease their
absolute values.

## References

* [Dao, Q. et al., *Akita: A High-Performance Lattice-Based Polynomial Commitment
  Scheme*][DBKVBGLZT26], Appendix H.1, equations (287)–(290).
  See [the paper page](../../../../../../docs/kb/papers/DBKVBGLZT26.md).

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.OperatorFilter

open Polynomial NegacyclicSpectrum

variable {m α : ℕ} [Fact (Nat.Prime m)] [BEq (ZMod m)] [LawfulBEq (ZMod m)]

private theorem map_reprPoly {a : Rq (powTwoCyclotomic (R := ZMod m) α)}
    {c : Fin (2 ^ α) → ℤ} (hc : ∀ j, (c j : ZMod m) = a.1.coeff j.val) :
    (reprPoly c).map (Int.castRingHom (ZMod m)) = a.1.toPoly := by
  have hd := Rq.natDegree_val_toPoly_lt α a
  rw [powTwoCyclotomic_natDegree] at hd
  refine Eq.trans ?_ (a.1.toPoly.as_sum_range_C_mul_X_pow' hd).symm
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [reprPoly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
    map_X, Int.coe_castRingHom, hc, CompPoly.CPolynomial.coeff_toPoly]

private theorem l2NormSq_eq_sum_sq (x : Rq (powTwoCyclotomic (R := ZMod m) α)) :
    (Rq.l2NormSq _ x : ℝ) =
      ∑ j : Fin (2 ^ α), ((x.1.coeff j.val).valMinAbs : ℝ) ^ 2 := by
  rw [Rq.l2NormSq, powTwoCyclotomic_natDegree, ← Fin.sum_univ_eq_sum_range]
  simp

/-- If an integer lift of `a` passes the filter at threshold $p/q$ with an accurate
table for a primitive root, multiplication by `a` increases the centered squared
norm by at most a factor of $(p/q)^2$. The lift need not be centered. -/
theorem l2NormSq_mul_le_of_accepts {a : Rq (powTwoCyclotomic (R := ZMod m) α)}
    {c : Fin (2 ^ α) → ℤ} {t : Table (2 ^ α)} {ζ : ℂ} {p q : ℕ}
    (hc : ∀ j, (c j : ZMod m) = a.1.coeff j.val) (hζ : IsPrimitiveRoot ζ (2 * 2 ^ α))
    (ht : t.Accurate ζ) (h : accepts t c p q = true)
    (x : Rq (powTwoCyclotomic (R := ZMod m) α)) :
    (Rq.l2NormSq _ (a * x) : ℝ) ≤ ((p : ℝ) / q) ^ 2 * (Rq.l2NormSq _ x : ℝ) := by
  let u : Fin (2 ^ α) → ℤ := fun j ↦ (x.1.coeff j.val).valMinAbs
  let r := (reprPoly c * reprPoly u) %ₘ (X ^ (2 ^ α) + 1)
  let y : Fin (2 ^ α) → ℤ := fun j ↦ r.coeff j.val
  have hd : 0 < 2 ^ α := by positivity
  have hm : Monic ((X : ℤ[X]) ^ (2 ^ α) + 1) := by
    simpa using monic_X_pow_add_C (1 : ℤ) hd.ne'
  have hr : r.natDegree < 2 ^ α := by
    have hne : (X : ℤ[X]) ^ (2 ^ α) + 1 ≠ 1 := by
      simp
    have hlt := natDegree_modByMonic_lt (reprPoly c * reprPoly u) hm hne
    rwa [← C_1, natDegree_X_pow_add_C, C_1] at hlt
  have hprod : X ^ (2 ^ α) + 1 ∣ reprPoly c * reprPoly u - reprPoly y := by
    have hy : r = reprPoly y := by
      simpa only [← Fin.sum_univ_eq_sum_range, reprPoly, y] using
        r.as_sum_range_C_mul_X_pow' hr
    rw [← hy, show r = _ from modByMonic_eq_sub_mul_div _ _, sub_sub_cancel]
    exact dvd_mul_right _ _
  have hu : ∀ j, (u j : ZMod m) = x.1.coeff j.val := fun j ↦ ZMod.coe_valMinAbs _
  have hmap : r.map (Int.castRingHom (ZMod m)) = (a * x).1.toPoly := by
    have hmul : (a * x).1 = (powTwoCyclotomic α).reduce (a.1 * x.1) := rfl
    rw [hmul, reduce_toPoly, CompPoly.CPolynomial.toPoly_mul, powTwoCyclotomic_toPoly]
    simp [r, map_modByMonic _ hm, map_reprPoly hc, map_reprPoly hu]
  rw [l2NormSq_eq_sum_sq, l2NormSq_eq_sum_sq]
  refine le_trans ?_ (sum_sq_le_of_accepts hd hζ ht h hprod)
  refine Finset.sum_le_sum fun j _ ↦ sq_le_sq.mpr ?_
  have hy : (y j : ZMod m) = (a * x).1.coeff j.val := by
    rw [CompPoly.CPolynomial.coeff_toPoly, ← hmap, coeff_map]
    rfl
  simpa only [Nat.cast_natAbs, Int.cast_abs] using
    (Nat.cast_le (α := ℝ)).mpr (valMinAbs_natAbs_le _ hy)

end ArkLib.Lattices.CyclotomicModulus.OperatorFilter
