/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (f57a70caabdce892a2cfde24e63b6472ee5e40ec).
-/
module

public import ArkLib.Data.Lattices.CyclotomicRing.Subfield.Basis
public import ArkLib.Extensions.Data.Lattices.CyclotomicRing.Subfield.Stride
public import Mathlib.Basic.Real.Basic

/-!
# Direct coefficient packing in a power-of-two cyclotomic ring

Plane $a$ collects the coefficients at indices $a + 2^κ j$. A challenge embedded by
$Y ↦ X^{2^κ}$ multiplies each plane separately. Weighted sums of the planes therefore
commute with folding, even after a ring homomorphism transports them to another carrier.
This gives the direct sum and contraction identities of [DBKVBGLZT26], §§4.4 and 5.3,
(39), (56)–(57), (61)–(63). The real coefficient lifts have the same Euclidean
multiplication bounds in both rings, as in Lemma 4.2(3). The same plane decomposition
also preserves bounds on centered coefficients after modular multiplication.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
  Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial
  Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices.CyclotomicModulus.Stride

variable {R : Type*} [Field R] [BEq R] [LawfulBEq R] [DecidableEq R]

/-- Combine a plane number and a coefficient number into one large-ring index. -/
def planeIndex (α κ : ℕ) :
    Fin (2 ^ κ) × Fin (2 ^ α) ≃ Fin (2 ^ (α + κ)) :=
  (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (pow_add 2 α κ).symm))

/-- Reindex coefficient vectors and reconstruct the reduced representative of each plane. -/
def splitCoeffs (α κ : ℕ) :
    Rq (powTwoCyclotomic (R := R) (α + κ)) ≃
      (Fin (2 ^ κ) → Rq (powTwoCyclotomic (R := R) α)) :=
  (Rq.powTwoCoeffEquiv (α + κ)).trans <|
    ((planeIndex α κ).symm.arrowCongr (Equiv.refl R)).trans <|
      (Equiv.curry _ _ _).trans <|
        Equiv.piCongrRight fun _ ↦ (Rq.powTwoCoeffEquiv α).symm

variable {α κ : ℕ}

private theorem coeff_splitCoeffs (x : Rq (powTwoCyclotomic (R := R) (α + κ)))
    (a : Fin (2 ^ κ)) (j : Fin (2 ^ α)) :
    (splitCoeffs α κ x a).1.coeff j = x.1.coeff (a.val + 2 ^ κ * j.val) :=
  congrFun ((Rq.powTwoCoeffEquiv α).apply_symm_apply
    (fun i ↦ x.1.coeff (a.val + 2 ^ κ * i.val))) j

/-- Split the large ring into additive coordinates indexed by residues modulo the stride. -/
def planes (α κ : ℕ) :
    Rq (powTwoCyclotomic (R := R) (α + κ)) ≃+
      (Fin (2 ^ κ) → Rq (powTwoCyclotomic (R := R) α)) where
  toEquiv := splitCoeffs α κ
  map_add' x y := by
    funext a
    apply (Rq.powTwoCoeffEquiv α).injective
    funext j
    change (splitCoeffs α κ (x + y) a).1.coeff j =
      (splitCoeffs α κ x a + splitCoeffs α κ y a).1.coeff j
    rw [coeff_splitCoeffs, ← Rq.coeffHom_apply, map_add, ← Rq.coeffHom_apply _ j,
      map_add]
    simp only [Rq.coeffHom_apply, coeff_splitCoeffs]

/-- Coefficient $j$ of plane $a$ comes from position $a + 2^κ j$. -/
theorem coeff_planes (x : Rq (powTwoCyclotomic (R := R) (α + κ)))
    (a : Fin (2 ^ κ)) (j : Fin (2 ^ α)) :
    (planes α κ x a).1.coeff j = x.1.coeff (a.val + 2 ^ κ * j.val) :=
  coeff_splitCoeffs x a j

private theorem coeff_shift_other (v : Rq (powTwoCyclotomic (R := R) α))
    (a b : Fin (2 ^ κ)) (j : Fin (2 ^ α)) (hne : b ≠ a) :
    (embed α κ v * Xpow (powTwoCyclotomic (α + κ)) b).1.coeff (a.val + 2 ^ κ * j.val) = 0 := by
  have hb : b.val < 2 ^ (α + κ) := b.isLt.trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_add_left κ α))
  have hp : a.val + 2 ^ κ * j.val < 2 ^ (α + κ) := (planeIndex α κ (a, j)).isLt
  have hmod (n : ℕ) (hn : b.val ≤ n) (hm : n % 2 ^ κ = a.val) : ¬2 ^ κ ∣ n - b.val := by
    intro hd
    have h := (Nat.modEq_iff_dvd' hn).mpr hd
    exact hne (Fin.ext ((Nat.mod_eq_of_lt b.isLt).symm.trans (Eq.trans h hm)))
  rw [Xpow_mul_coeff _ _ hb _ hp]
  split
  · rename_i h
    rw [coeff_embed, ite_eq_right (hmod _ h (by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]))]
  · rw [coeff_embed, ite_eq_right (hmod _ (by omega) (by
      rw [pow_add, Nat.mul_comm (2 ^ α), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt])), neg_zero]

/-- Interleave the planes by shifting each embedded polynomial by its plane number. -/
theorem planes_symm (α κ : ℕ) (v : Fin (2 ^ κ) → Rq (powTwoCyclotomic (R := R) α)) :
    (planes α κ).symm v =
      ∑ a : Fin (2 ^ κ), Xpow (powTwoCyclotomic (α + κ)) a * embed α κ (v a) := by
  apply (planes α κ).injective
  rw [AddEquiv.apply_symm_apply]
  funext a
  apply (Rq.powTwoCoeffEquiv α).injective
  funext j
  change (v a).1.coeff j = (planes α κ _ a).1.coeff j
  rw [coeff_planes, ← Rq.coeffHom_apply _ _ (∑ _, _), map_sum, Finset.sum_eq_single a]
  · have ha : a.val < 2 ^ (α + κ) := a.isLt.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left κ α))
    have hp : a.val + 2 ^ κ * j.val < 2 ^ (α + κ) := (planeIndex α κ (a, j)).isLt
    rw [Rq.coeffHom_apply, mul_comm, Xpow_mul_coeff _ _ ha _ hp,
      ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, coeff_embed,
      ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
  · intro b _ hne
    rw [Rq.coeffHom_apply, mul_comm]
    exact coeff_shift_other (v b) a b j hne
  · simp

/-- An embedded challenge acts by the same smaller-ring multiplication on every plane. -/
theorem planes_mul (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := R) α))
    (x : Rq (powTwoCyclotomic (R := R) (α + κ))) (a : Fin (2 ^ κ)) :
    planes α κ (embed α κ c * x) a = c * planes α κ x a := by
  suffices h : embed α κ c * x = (planes α κ).symm (fun b ↦ c * planes α κ x b) by
    rw [h, AddEquiv.apply_symm_apply]
  have hx := planes_symm α κ (planes α κ x)
  rw [AddEquiv.symm_apply_apply] at hx
  rw [planes_symm α κ]
  conv_lhs => rw [hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [map_mul, mul_left_comm]

/-- Squared Euclidean length of the real coefficient vector, before modular reduction. -/
noncomputable def coeffNormSq (α : ℕ) (x : Rq (powTwoCyclotomic (R := ℝ) α)) : ℝ :=
  ∑ j : Fin (2 ^ α), (x.1.coeff j) ^ 2

/-- The coefficient split is an isometry for the direct sum of the plane norms. -/
theorem coeffNormSq_planes (α κ : ℕ) (x : Rq (powTwoCyclotomic (R := ℝ) (α + κ))) :
    coeffNormSq (α + κ) x = ∑ a, coeffNormSq α (planes α κ x a) := by
  unfold coeffNormSq
  rw [← (planeIndex α κ).sum_comp, Fintype.sum_prod_type]
  simp only [coeff_planes]
  rfl

/-- Multiplication in the large ring and multiplication on a single plane have exactly
the same Euclidean bounds. -/
theorem mul_bound_iff (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ℝ) α)) (B : ℝ) :
    (∀ x, coeffNormSq (α + κ) (embed α κ c * x) ≤ B ^ 2 * coeffNormSq (α + κ) x) ↔
    ∀ y, coeffNormSq α (c * y) ≤ B ^ 2 * coeffNormSq α y := by
  constructor
  · intro hb y
    have hg := hb ((planes α κ).symm fun _ ↦ y)
    rw [coeffNormSq_planes, coeffNormSq_planes, Finset.mul_sum] at hg
    simp only [planes_mul, AddEquiv.apply_symm_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hg
    exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < ↑(2 ^ κ : ℕ))).mp hg
  · intro hb x
    rw [coeffNormSq_planes, coeffNormSq_planes, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [planes_mul]
    exact hb _

variable {q : ℕ} [Fact (Nat.Prime q)]

section

variable [BEq (ZMod q)] [LawfulBEq (ZMod q)]

/-- The squared norm of the centered coefficients is the sum of the squared plane norms. -/
theorem l2NormSq_planes (α κ : ℕ) (x : Rq (powTwoCyclotomic (R := ZMod q) (α + κ))) :
    Rq.l2NormSq _ x = ∑ a, Rq.l2NormSq _ (planes α κ x a) := by
  simp only [Rq.l2NormSq, powTwoCyclotomic_natDegree, ← Fin.sum_univ_eq_sum_range]
  rw [← (planeIndex α κ).sum_comp, Fintype.sum_prod_type]
  simp only [coeff_planes]
  rfl

/-- After modular reduction, an embedded multiplier has exactly the same centered
Euclidean bounds on all large-ring inputs as the original multiplier has on one plane. -/
theorem l2NormSq_mul_bound_iff (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) (B : ℝ) :
    (∀ x, (Rq.l2NormSq _ (embed α κ c * x) : ℝ) ≤ B ^ 2 * (Rq.l2NormSq _ x : ℝ)) ↔
    ∀ y, (Rq.l2NormSq _ (c * y) : ℝ) ≤ B ^ 2 * (Rq.l2NormSq _ y : ℝ) := by
  constructor
  · intro hb y
    simpa only [← map_mul, l2NormSq_embed] using hb (embed α κ y)
  · intro hb x
    rw [l2NormSq_planes α κ, l2NormSq_planes α κ x, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [planes_mul]
    exact hb _

end

/-- Lift each residue to its centered integer representative in the real coefficient ring. -/
noncomputable def centeredLift (α : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    Rq (powTwoCyclotomic (R := ℝ) α) :=
  (Rq.powTwoCoeffEquiv α).symm fun j ↦ ((c.1.coeff j).valMinAbs : ℝ)

private theorem centeredLift_coeff (α : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α))
    (n : ℕ) (hn : n < 2 ^ α) :
    (centeredLift α c).1.coeff n = ((c.1.coeff n).valMinAbs : ℝ) :=
  congrFun ((Rq.powTwoCoeffEquiv (R := ℝ) α).apply_symm_apply
    (fun j ↦ ((c.1.coeff j).valMinAbs : ℝ))) ⟨n, hn⟩

/-- Centering commutes with inserting the zero coefficients of the stride embedding. -/
theorem centeredLift_embed (α κ : ℕ) (c : Rq (powTwoCyclotomic (R := ZMod q) α)) :
    centeredLift (α + κ) (embed α κ c) = embed α κ (centeredLift α c) := by
  apply (Rq.powTwoCoeffEquiv (α + κ)).injective
  funext j
  change (centeredLift _ _).1.coeff j = (embed _ _ _).1.coeff j
  rw [centeredLift_coeff _ _ j j.isLt, coeff_embed, coeff_embed]
  split
  · exact (centeredLift_coeff _ _ _ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rw [← pow_add]; exact j.isLt))).symm
  · simp

variable {T ι : Type*} [CommRing T] [Fintype ι]
  (φ : Rq (powTwoCyclotomic (R := R) α) →+* T) (w : ι → Fin (2 ^ κ) → T)

/-- Contract the position and plane axes with weights in the target ring.
The map `φ` transports the smaller ring into that ring before weighting. -/
def contract :
    (ι → Rq (powTwoCyclotomic (R := R) (α + κ))) →+ T where
  toFun x := ∑ i, ∑ a, w i a * φ (planes α κ (x i) a)
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

/-- Multiplying every input by one embedded challenge multiplies the contraction by
the image of that challenge in the target ring. -/
theorem contract_mul (c : Rq (powTwoCyclotomic (R := R) α))
    (x : ι → Rq (powTwoCyclotomic (R := R) (α + κ))) :
    contract φ w (fun i ↦ embed α κ c * x i) = φ c * contract φ w x := by
  simp only [contract, AddMonoidHom.coe_mk, ZeroHom.coe_mk, planes_mul, map_mul,
    Finset.mul_sum, mul_left_comm (φ c)]

/-- Contracting a fold of source blocks gives the fold of their contractions with the
same challenges transported to the target ring. -/
theorem contract_fold {B : Type*} [Fintype B]
    (c : B → Rq (powTwoCyclotomic (R := R) α))
    (x : B → ι → Rq (powTwoCyclotomic (R := R) (α + κ))) :
    contract φ w (fun i ↦ ∑ b, embed α κ (c b) * x b i) = ∑ b, φ (c b) * contract φ w (x b) := by
  have h : (fun i ↦ ∑ b, embed α κ (c b) * x b i) = ∑ b, (fun i ↦ embed α κ (c b) * x b i) := by
    funext i
    rw [Finset.sum_apply]
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun b _ ↦ contract_mul φ w (c b) (x b)

end ArkLib.Lattices.CyclotomicModulus.Stride
