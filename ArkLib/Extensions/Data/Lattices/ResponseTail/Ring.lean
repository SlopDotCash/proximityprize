/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/
module

public import ArkLib.Extensions.Data.Lattices.ResponseTail
public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic

/-!
# Signed responses in a power-of-two cyclotomic ring

The coefficient expansion in [DBKVBGLZT26, Lemma K.3] lifts each response coefficient to
an integer signed sum. Centering modulo the prime can only decrease its absolute value.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices

open CyclotomicModulus

variable {α : ℕ}

section Field

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R]

/-- Multiplication by $X^v$ shifts the coefficient vector and negates the wrapped entries. -/
theorem coeff_mul_Xpow_eq_negacyclicShift (x : Rq (powTwoCyclotomic (R := R) α))
    (v u : Fin (2 ^ α)) :
    (x * Xpow (powTwoCyclotomic α) v.val).1.coeff u.val =
      negacyclicShift (Rq.powTwoCoeffEquiv α x) v u := by
  rw [Xpow_mul_coeff α _ v.isLt x u.isLt]
  change _ = if v ≤ u then x.1.coeff (u - v).val else -x.1.coeff (u - v).val
  by_cases h : v ≤ u
  · rw [ite_eq_left h, ite_eq_left (show v.val ≤ u.val from h), Fin.sub_val_of_le h]
  · rw [ite_eq_right h, ite_eq_right (show ¬ v.val ≤ u.val from h), Fin.val_sub]
    congr 2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Each coefficient of a product is a negacyclic convolution of the two coefficient vectors. -/
theorem coeff_mul_eq_sum_negacyclicShift (c x : Rq (powTwoCyclotomic (R := R) α))
    (u : Fin (2 ^ α)) :
    (c * x).1.coeff u.val = ∑ v : Fin (2 ^ α),
      c.1.coeff v.val * negacyclicShift (Rq.powTwoCoeffEquiv α x) v u := by
  have hexp : c = ∑ v : Fin (2 ^ α), Rq.constRq (powTwoCyclotomic α)
      (c.1.coeff v.val) * Xpow (powTwoCyclotomic α) v.val := by
    conv_lhs => rw [← galoisAut_one_eq α c, galoisAut_eq_sum]
    simp only [mul_one, powTwoCyclotomic_natDegree, mk_monomial_eq, Finset.sum_range,
      Rq.constRq]
  conv_lhs => rw [hexp, Finset.sum_mul, ← Rq.coeffHom_apply, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Rq.coeffHom_apply, mul_assoc, mul_comm (Xpow _ _), Rq.constRq_mul_coeff,
    coeff_mul_Xpow_eq_negacyclicShift]
  rw [powTwoCyclotomic_natDegree]
  exact Nat.one_le_two_pow

end Field

variable (m : ℕ) [Fact m.Prime] {B : Type*} [Fintype B]

/-- Sum the products of the signed challenges and sources after reduction modulo `m`.
A true bit preserves the challenge coefficient and a false bit negates it. -/
def signedResponse (c x : B → Fin (2 ^ α) → ℤ) (s : B × Fin (2 ^ α) → Bool) :
    Rq (powTwoCyclotomic (R := ZMod m) α) :=
  ∑ b,
    (Rq.powTwoCoeffEquiv (R := ZMod m) α).symm (fun v ↦ ↑(if s (b, v) then c b v else -c b v)) *
    (Rq.powTwoCoeffEquiv (R := ZMod m) α).symm (fun i ↦ ↑(x b i))

/-- The signed sum over integer lifts reduces to the response coefficient modulo `m`. -/
theorem coeff_signedResponse (c x : B → Fin (2 ^ α) → ℤ) (s : B × Fin (2 ^ α) → Bool)
    (u : Fin (2 ^ α)) :
    (signedResponse m c x s).1.coeff u.val =
      (signedSum (fun p : B × Fin (2 ^ α) ↦ c p.1 p.2 * negacyclicShift (x p.1) p.2 u) s :
        ℤ) := by
  rw [signedResponse, ← Rq.coeffHom_apply, map_sum, signedSum, Fintype.sum_prod_type,
    Int.cast_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Rq.coeffHom_apply, coeff_mul_eq_sum_negacyclicShift, Equiv.apply_symm_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hv (a : Fin (2 ^ α) → ZMod m) :
      ((Rq.powTwoCoeffEquiv α).symm a).1.coeff v.val = a v :=
    congrFun ((Rq.powTwoCoeffEquiv α).apply_symm_apply a) v
  rw [hv]
  unfold negacyclicShift
  split_ifs <;> simp

/-- Centering the modular coefficient preserves the signed-sum bound even when the integer
convolution leaves the centered interval. -/
theorem abs_valMinAbs_signedResponse_le (c x : B → Fin (2 ^ α) → ℤ)
    (s : B × Fin (2 ^ α) → Bool) (u : Fin (2 ^ α)) :
    |(((signedResponse m c x s).1.coeff u.val).valMinAbs : ℝ)| ≤
      |signedSum (fun p : B × Fin (2 ^ α) ↦
        (c p.1 p.2 : ℝ) * negacyclicShift (fun i ↦ (x p.1 i : ℝ)) p.2 u) s| := by
  have h := valMinAbs_natAbs_le _ (coeff_signedResponse m c x s u).symm
  have h' := Int.ofNat_le.mpr h
  rw [Int.natCast_natAbs, Int.natCast_natAbs] at h'
  have hreal := (Int.cast_le (R := ℝ)).mpr h'
  simpa [signedSum, negacyclicShift, Int.cast_sum, apply_ite Int.cast] using hreal

end ArkLib.Lattices
