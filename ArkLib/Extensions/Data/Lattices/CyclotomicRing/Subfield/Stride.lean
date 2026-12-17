/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (f57a70caabdce892a2cfde24e63b6472ee5e40ec).
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.NormBounds.Basic
public import Mathlib.Algebra.Polynomial.Expand

/-!
# Substitution between power-of-two cyclotomic rings

Substituting $Y = X^{2^κ}$ places the source coefficients at multiples of $2^κ$.
The resulting ring embedding preserves units and centered coefficient norms.
The embedding computes directly on coefficient arrays. Its ring laws use a noncomputable
map between ideal quotients because the quotient has no executable polynomial representation.
See [DBKVBGLZT26], §4.4, equation (38) and Lemma 4.2(1–2).

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
  Polynomial Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.Stride

open Polynomial CompPoly.CPolynomial

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R]

private noncomputable def quotientEmbed (α κ : ℕ) :
    (powTwoCyclotomic (R := R) α).CyclotomicRing →+*
      (powTwoCyclotomic (R := R) (α + κ)).CyclotomicRing :=
  Ideal.Quotient.lift _
    ((Ideal.Quotient.mk _).comp (expand R (2 ^ κ)).toRingHom) (by
      intro p hp
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      rw [modIdeal, Ideal.mem_span_singleton, powTwoCyclotomic_toPoly] at hp ⊢
      simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        map_add, map_one, map_pow, expand_X, ← pow_mul, pow_add,
        Nat.mul_comm (2 ^ κ)] using map_dvd (expand R (2 ^ κ)) hp)

variable [DecidableEq R]

/-- Insert zero coefficients between consecutive coefficients of the canonical representative. -/
def insertZeros (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α)) :
    Rq (powTwoCyclotomic (R := R) (α + κ)) :=
  Rq.ofFinCoeff _ (2 ^ (α + κ)) fun n =>
    if 2 ^ κ ∣ n then c.1.coeff (n / 2 ^ κ) else 0

private theorem coeff_insertZeros (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α)) (n : ℕ) :
    (insertZeros α κ c).1.coeff n =
      if 2 ^ κ ∣ n then c.1.coeff (n / 2 ^ κ) else 0 := by
  have hd := Rq.phi_natDegree_le_degree (powTwoCyclotomic (R := R) (α + κ))
  rw [powTwoCyclotomic_natDegree] at hd
  rw [insertZeros, Rq.ofFinCoeff_coeff _ _ hd]
  split
  · rfl
  next hn =>
    rw [Rq.coeff_eq_zero_of_natDegree_le _ c (k := n / 2 ^ κ) (by
      rw [powTwoCyclotomic_natDegree, Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      exact Nat.le_of_not_lt hn), ite_self]

private theorem toQuotient_insertZeros (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α)) :
    Rq.toQuotientHom _ (insertZeros α κ c) =
      quotientEmbed α κ (Rq.toQuotientHom _ c) := by
  have h : (insertZeros α κ c).1.toPoly = expand R (2 ^ κ) c.1.toPoly := by
    ext n
    rw [← coeff_toPoly, coeff_insertZeros, Polynomial.coeff_expand (by positivity),
      ← coeff_toPoly]
  change Rq.toQuotient _ _ = quotientEmbed α κ (Rq.toQuotient _ _)
  rw [Rq.toQuotient, Rq.toQuotient, quotientHom_apply, quotientHom_apply, h]
  rfl

/-- The unital substitution $Y ↦ X^{2^κ}$ from degree $2^α$ to degree $2^{α+κ}$. -/
def embed (α κ : ℕ) : Rq (powTwoCyclotomic (R := R) α) →+*
    Rq (powTwoCyclotomic (R := R) (α + κ)) where
  toFun := insertZeros α κ
  map_zero' := by
    apply Rq.toQuotient_injective _
    change Rq.toQuotientHom _ _ = Rq.toQuotientHom _ _
    rw [toQuotient_insertZeros, map_zero, map_zero, map_zero]
  map_one' := by
    apply Rq.toQuotient_injective _
    change Rq.toQuotientHom _ _ = Rq.toQuotientHom _ _
    rw [toQuotient_insertZeros, map_one, map_one, map_one]
  map_mul' a b := by
    apply Rq.toQuotient_injective _
    change Rq.toQuotientHom _ _ = Rq.toQuotientHom _ _
    simp only [toQuotient_insertZeros, map_mul]
  map_add' a b := by
    apply Rq.toQuotient_injective _
    change Rq.toQuotientHom _ _ = Rq.toQuotientHom _ _
    simp only [toQuotient_insertZeros, map_add]

/-- The coefficient at a multiple of the stride comes from the source. All others vanish. -/
theorem coeff_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α)) (n : ℕ) :
    (embed α κ c).1.coeff n = if 2 ^ κ ∣ n then c.1.coeff (n / 2 ^ κ) else 0 :=
  coeff_insertZeros α κ c n

/-- Reading the coefficient at index `n * 2 ^ κ` recovers source coefficient `n`. -/
theorem coeff_embed_mul (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α)) (n : ℕ) :
    (embed α κ c).1.coeff (n * 2 ^ κ) = c.1.coeff n := by
  rw [coeff_embed, ite_eq_left (dvd_mul_left _ _), Nat.mul_div_cancel _ (by positivity)]

/-- Substitution is injective for every stride, including one. -/
theorem embed_injective (α κ : ℕ) : Function.Injective (embed (R := R) α κ) := by
  intro a b h
  apply Subtype.ext
  apply eq_iff_coeff.mpr
  intro n
  rw [← coeff_embed_mul α κ a, h, coeff_embed_mul]

/-- A unit difference in the source remains a unit difference in the target. -/
theorem isUnit_embed_sub (α κ : ℕ) {a b : Rq (powTwoCyclotomic (R := R) α)}
    (h : IsUnit (a - b)) : IsUnit (embed α κ a - embed α κ b) := by
  rw [← map_sub]
  exact h.map _

private theorem sum_coeff_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α))
    (f : R → ℕ) (hf : f 0 = 0) :
    ∑ i ∈ Finset.range (2 ^ (α + κ)), f ((embed α κ c).1.coeff i) =
      ∑ i ∈ Finset.range (2 ^ α), f (c.1.coeff i) := by
  rw [pow_add]
  have hk : 0 < 2 ^ κ := by positivity
  symm
  refine Finset.sum_of_injOn (· * 2 ^ κ) (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hk h)
    (fun _ hi => Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hk))
    ?_ (fun i _ => by rw [coeff_embed_mul])
  intro i hi h
  have hnd : ¬ 2 ^ κ ∣ i := by
    intro hd
    refine h ⟨i / 2 ^ κ, Finset.mem_range.mpr ?_, Nat.div_mul_cancel hd⟩
    exact (Nat.div_lt_iff_lt_mul hk).mpr (Finset.mem_range.mp hi)
  rw [coeff_embed, ite_eq_right hnd, hf]

variable {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]

/-- Inserting zeros preserves the sum of absolute centered coefficients. -/
theorem l1Norm_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    Rq.l1Norm _ (embed α κ c) = Rq.l1Norm _ c := by
  rw [Rq.l1Norm, Rq.l1Norm, powTwoCyclotomic_natDegree, powTwoCyclotomic_natDegree]
  exact sum_coeff_embed α κ c (fun x => x.valMinAbs.natAbs) (by simp)

/-- Inserting zeros preserves the squared Euclidean norm of the centered coefficients. -/
theorem l2NormSq_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    Rq.l2NormSq _ (embed α κ c) = Rq.l2NormSq _ c := by
  rw [Rq.l2NormSq, Rq.l2NormSq, powTwoCyclotomic_natDegree, powTwoCyclotomic_natDegree]
  exact sum_coeff_embed α κ c (fun x => x.valMinAbs.natAbs ^ 2) (by simp)

/-- Inserting zeros preserves the largest absolute centered coefficient. -/
theorem lInftyNorm_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    Rq.lInftyNorm _ (embed α κ c) = Rq.lInftyNorm _ c := by
  rw [Rq.lInftyNorm, Rq.lInftyNorm, powTwoCyclotomic_natDegree, powTwoCyclotomic_natDegree,
    pow_add]
  have hk : 0 < 2 ^ κ := by positivity
  apply le_antisymm <;> refine Finset.sup_le fun i hi => ?_
  · rw [coeff_embed]
    split
    · exact Finset.le_sup (f := fun j => (c.1.coeff j).valMinAbs.natAbs)
        (Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (Finset.mem_range.mp hi)))
    · simp
  · rw [← coeff_embed_mul α κ c i]
    exact Finset.le_sup (f := fun j => ((embed α κ c).1.coeff j).valMinAbs.natAbs)
      (Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right (Finset.mem_range.mp hi) hk))

end ArkLib.Lattices.CyclotomicModulus.Stride
