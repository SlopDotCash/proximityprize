/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorStripKernel
import ArkLib.Research.ProximityGap.Frontier.TaylorParentBlocks

/-! # A forced difference parent for every second-order Taylor kernel

The involution `(u,v,w) ↦ (v+w,v,u-v)` exchanges the top jet and the
difference direction. Its output involution preserves weighted contact.
The triangular filtration therefore forces `(u-v)^(m-2e)` whenever the
top-jet degree is at most `e` and the Taylor contact is at least `m`.
This is independent of derivative-strip width and of characteristic.
-/
set_option autoImplicit false
namespace ProximityGap.TaylorDifferenceFiltration
open MvPolynomial Finset
open QuadraticTaylorParent QuadraticParentFinite TaylorStripKernel TaylorStripFiltration
noncomputable section
variable {K : Type*} [Field K]

/-- Source involution interchanging the top jet with the difference direction. -/
def turn : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  bind₁ ![X 1 + X 2, X 1, X 0 - X 1]

/-- The corresponding triangular output involution. -/
def outputTurn : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  bind₁ ![X 0, X 2 - X 1, X 2]

/-- The change of coordinates is reversible over every field, including characteristic two. -/
theorem turn_involutive (P : MvPolynomial (Fin 3) K) : turn (turn P) = P := by
  have h : (turn (K := K)).comp turn = AlgHom.id K (MvPolynomial (Fin 3) K) := by
    ext i
    fin_cases i <;> simp [turn]
  exact AlgHom.congr_fun h P

/-- The source and output involutions commute with the actual Taylor substitution. -/
theorem turn_commute (P : MvPolynomial (Fin 3) K) :
    taylor (turn P) = outputTurn (taylor P) := by
  have h : (taylor (K := K)).comp turn = outputTurn.comp taylor := by
    ext i
    fin_cases i <;> simp [turn,outputTurn,taylor] <;> ring
  exact AlgHom.congr_fun h P

/-- Triangular output changes preserve the contact filtration. -/
theorem outputTurn_order (P : MvPolynomial (Fin 3) K) (m : ℕ)
    (hP : P ∈ restrictWeightedOrder outputWeight m) :
    outputTurn P ∈ restrictWeightedOrder outputWeight m := by
  apply bind₁_mem_restrictWeightedOrder (w := outputWeight) (v := outputWeight) _ hP
  intro i
  fin_cases i
  · exact X_mem_restrictWeightedOrder outputWeight (0 : Fin 3) (by decide)
  · exact Submodule.sub_mem _
      (X_mem_restrictWeightedOrder outputWeight (2 : Fin 3) (by decide : 1 ≤ outputWeight 2))
      (X_mem_restrictWeightedOrder outputWeight (1 : Fin 3) (by decide : 1 ≤ outputWeight 1))
  · exact X_mem_restrictWeightedOrder outputWeight (2 : Fin 3) (by decide)

private theorem turn_monomial_degree (d : Fin 3 →₀ ℕ) (a : K) :
    (turn (monomial d a)).degreeOf 0 ≤ d 2 := by
  have hm : monomial d a = C a * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) := by
    rw [MvPolynomial.monomial_eq]
    simp [Finsupp.prod_fintype, Fin.prod_univ_succ]
    ring_nf
    simp
  rw [hm]
  simp only [map_mul, map_pow]
  simp [turn]
  have h0 : ((X 1 + X 2 : MvPolynomial (Fin 3) K) ^ d 0).degreeOf 0 ≤ 0 := by
    apply (degreeOf_pow_le _ _ _).trans
    have h := degreeOf_add_le (0 : Fin 3) (X 1 : MvPolynomial (Fin 3) K) (X 2)
    simp [degreeOf_X] at h
    rw [h]
    simp
  have h1 : ((X 1 : MvPolynomial (Fin 3) K) ^ d 1).degreeOf 0 = 0 :=
    degreeOf_X_pow_of_ne _ (by decide)
  have h2 : ((X 0 - X 1 : MvPolynomial (Fin 3) K) ^ d 2).degreeOf 0 ≤ d 2 := by
    have h := degreeOf_pow_le (0 : Fin 3) (X 0 - X 1 : MvPolynomial (Fin 3) K) (d 2)
    have h' := degreeOf_sub_le (0 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) (X 1)
    simp [degreeOf_X] at h'
    nlinarith
  have h := degreeOf_mul_le (0 : Fin 3)
    ((X 1 + X 2) ^ d 0 * X 1 ^ d 1 : MvPolynomial (Fin 3) K) ((X 0 - X 1) ^ d 2)
  have h' := degreeOf_mul_le (0 : Fin 3)
    ((X 1 + X 2) ^ d 0 : MvPolynomial (Fin 3) K) (X 1 ^ d 1)
  have hC := degreeOf_C_mul_le
    ((X 1 + X 2) ^ d 0 * X 1 ^ d 1 * (X 0 - X 1) ^ d 2 : MvPolynomial (Fin 3) K) 0 a
  omega

/-- A top-jet degree bound becomes a value-jet degree bound after the involution. -/
theorem turn_degree (P : MvPolynomial (Fin 3) K) (e : ℕ)
    (he : ∀ d ∈ P.support, d 2 ≤ e) :
    ∀ d ∈ (turn P).support, d 0 ≤ e := by
  apply degreeOf_le_iff.mp
  conv_lhs => rw [P.as_sum, map_sum]
  apply (degreeOf_sum_le _ _ _).trans
  exact Finset.sup_le fun d hd => (turn_monomial_degree d (P.coeff d)).trans (he d hd)

/-- Homogeneity survives the source involution. -/
theorem turn_homogeneous (P : MvPolynomial (Fin 3) K) (t : ℕ)
    (ht : ∀ d ∈ P.support, d 0 + d 1 + d 2 = t) :
    ∀ d ∈ (turn P).support, d 0 + d 1 + d 2 = t := by
  have hP : P.IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
    intro d hd
    simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Nat.add_assoc] using
      ht d (mem_support_iff.mpr hd)
  have hh : (turn P).IsWeightedHomogeneous (fun _ => (1 : ℕ)) t := by
    apply hP.bind₁
    intro i
    fin_cases i
    · exact (isWeightedHomogeneous_X K _ (1 : Fin 3)).add
        (isWeightedHomogeneous_X K _ (2 : Fin 3))
    · exact isWeightedHomogeneous_X K _ (1 : Fin 3)
    · exact (isWeightedHomogeneous_X K _ (0 : Fin 3)).sub
        (isWeightedHomogeneous_X K _ (1 : Fin 3))
  intro d hd
  simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Nat.add_assoc] using
    hh (mem_support_iff.mp hd)

/-- The cap version of the triangular filtration, with no source-strip assumption. -/
theorem cap_kernel_support (P : MvPolynomial (Fin 3) K) (t e m : ℕ)
    (ht : ∀ d ∈ P.support, d 0 + d 1 + d 2 = t)
    (he : ∀ d ∈ P.support, d 0 ≤ e)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight m) :
    ∀ d ∈ P.support, m - 2 * e ≤ d 2 := by
  have hdiv := kernel_divisibility (source P) m (m - 2 * e) (fun _ => e) (by
      intro i _ hn
      have hc : (((source P).coeff i).coeff ((source P).coeff i).natDegree) ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hn
      obtain ⟨d,hd,_,heq⟩ := source_coeff_witness P i _ hc
      have hb := he d hd
      omega)
    (fun i hi => by omega) (by
      intro i j hij
      rw [commute]
      exact target_vanish _ m horder i j hij)
  intro d hd
  by_contra h
  have hz := Polynomial.X_pow_dvd_iff.mp hdiv (d 2) (by omega)
  have hc := source_coeff_homogeneous P t ht d hd
  rw [hz, Polynomial.coeff_zero] at hc
  exact (MvPolynomial.mem_support_iff.mp hd) hc.symm

/-- Every kernel with bounded top-jet degree has a forced difference-direction factor. -/
theorem difference_kernel_support (P : MvPolynomial (Fin 3) K) (t e m : ℕ)
    (ht : ∀ d ∈ P.support, d 0 + d 1 + d 2 = t)
    (he : ∀ d ∈ P.support, d 2 ≤ e)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight m) :
    ∀ d ∈ (turn P).support, m - 2 * e ≤ d 2 := by
  apply cap_kernel_support (turn P) t e m (turn_homogeneous P t ht) (turn_degree P e he)
  rw [turn_commute]
  exact outputTurn_order _ m horder

private theorem variable_power_dvd (P : MvPolynomial (Fin 3) K) (s : ℕ)
    (hs : ∀ d ∈ P.support, s ≤ d 2) : X 2 ^ s ∣ P := by
  classical
  rw [P.as_sum]
  apply Finset.dvd_sum
  intro d hd
  have hle : Finsupp.single 2 s ≤ d := Finsupp.single_le_iff.mpr (hs d hd)
  refine ⟨monomial (d - Finsupp.single 2 s) (P.coeff d), ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
    add_tsub_cancel_of_le hle]

/-- The forced parent as an actual polynomial divisibility theorem. -/
theorem difference_power_dvd (P : MvPolynomial (Fin 3) K) (t e m : ℕ)
    (ht : ∀ d ∈ P.support, d 0 + d 1 + d 2 = t)
    (he : ∀ d ∈ P.support, d 2 ≤ e)
    (horder : taylor P ∈ restrictWeightedOrder outputWeight m) :
    (X 0 - X 1) ^ (m - 2 * e) ∣ P := by
  have h := variable_power_dvd (turn P) (m - 2 * e)
    (difference_kernel_support P t e m ht he horder)
  obtain ⟨Q,hQ⟩ := h
  refine ⟨turn Q, ?_⟩
  have hh := congrArg (turn (K := K)) hQ
  rw [turn_involutive, map_mul, map_pow] at hh
  simpa [turn] using hh

/-- A complete higher-degree family attaining the cap/contact tradeoff. -/
def sharpParent (s e : ℕ) : MvPolynomial (Fin 3) K :=
  (X 0 - X 1) ^ s * (X 0 - X 1 + X 2) ^ e

theorem sharpParent_image (s e : ℕ) :
    taylor (sharpParent (K := K) s e) = (X 2 - X 1) ^ s * X 2 ^ e := by
  simp [sharpParent,taylor]
  ring

theorem sharpParent_order (s e : ℕ) :
    taylor (sharpParent (K := K) s e) ∈ restrictWeightedOrder outputWeight (s + 2 * e) := by
  rw [sharpParent_image]
  apply mul_mem_restrictWeightedOrder
  · simpa using pow_mem_restrictWeightedOrder
      (Submodule.sub_mem _
        (X_mem_restrictWeightedOrder (R := K) outputWeight (2 : Fin 3)
          (by decide : 1 ≤ outputWeight 2))
        (X_mem_restrictWeightedOrder (R := K) outputWeight (1 : Fin 3)
          (by decide : 1 ≤ outputWeight 1))) s
  · simpa [Nat.mul_comm] using pow_mem_restrictWeightedOrder
      (X_mem_restrictWeightedOrder (R := K) outputWeight (2 : Fin 3)
        (by decide : 2 ≤ outputWeight 2)) e

/-- The forced exponent cannot be raised even by one in this family. -/
theorem sharpParent_not_difference_succ (s e : ℕ) :
    ¬ (X 0 - X 1) ^ (s + 1) ∣ sharpParent (K := K) s e := by
  let f : MvPolynomial (Fin 3) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 1]
  rintro ⟨Q,hQ⟩
  have hh := congrArg f hQ
  have he : Polynomial.X ^ s * (Polynomial.X + 1 : Polynomial K) ^ e =
      Polynomial.X ^ (s + 1) * f Q := by
    simpa [f, sharpParent] using hh
  have hc := congrArg (fun p : Polynomial K => p.coeff s) he
  simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero] at hc

private theorem sharpParent_homogeneous (s e : ℕ) :
    (sharpParent (K := K) s e).IsWeightedHomogeneous (fun _ => (1 : ℕ)) (s + e) := by
  have hd : (X 0 - X 1 : MvPolynomial (Fin 3) K).IsWeightedHomogeneous
      (fun _ => (1 : ℕ)) 1 :=
    (isWeightedHomogeneous_X K _ (0 : Fin 3)).sub (isWeightedHomogeneous_X K _ (1 : Fin 3))
  have hE := hd.add (isWeightedHomogeneous_X K (fun _ => (1 : ℕ)) (2 : Fin 3))
  simpa [sharpParent] using (hd.pow s).mul (hE.pow e)

private theorem sharpParent_degree (s e : ℕ) :
    (sharpParent (K := K) s e).degreeOf 2 ≤ e := by
  have hd := degreeOf_sub_le (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) (X 1)
  simp [degreeOf_X] at hd
  have hE := degreeOf_add_le (2 : Fin 3) (X 0 - X 1 : MvPolynomial (Fin 3) K) (X 2)
  simp [hd,degreeOf_X] at hE
  have hs := degreeOf_pow_le (2 : Fin 3) (X 0 - X 1 : MvPolynomial (Fin 3) K) s
  rw [hd] at hs
  have he := degreeOf_pow_le (2 : Fin 3) (X 0 - X 1 + X 2 : MvPolynomial (Fin 3) K) e
  have hm := degreeOf_mul_le (2 : Fin 3)
    ((X 0 - X 1 : MvPolynomial (Fin 3) K) ^ s) ((X 0 - X 1 + X 2) ^ e)
  change _ ≤ e
  unfold sharpParent
  nlinarith

/-- Sharpness of contact itself, without any exceptional characteristic. -/
theorem sharpParent_not_next_order (s e : ℕ) :
    taylor (sharpParent (K := K) s e) ∉ restrictWeightedOrder outputWeight (s + 2 * e + 1) := by
  intro h
  have hh := difference_power_dvd (sharpParent (K := K) s e) (s + e) e (s + 2 * e + 1)
    (by
      intro d hd
      simpa [Finsupp.weight_eq_sum, Fin.sum_univ_succ, Nat.add_assoc] using
        sharpParent_homogeneous s e (mem_support_iff.mp hd))
    (degreeOf_le_iff.mp (sharpParent_degree s e)) h
  rw [show s + 2 * e + 1 - 2 * e = s + 1 by omega] at hh
  exact sharpParent_not_difference_succ s e hh

#print axioms turn_involutive
#print axioms turn_commute
#print axioms turn_degree
#print axioms cap_kernel_support
#print axioms difference_kernel_support
#print axioms difference_power_dvd
#print axioms sharpParent_order
#print axioms sharpParent_not_difference_succ
#print axioms sharpParent_not_next_order
end
end ProximityGap.TaylorDifferenceFiltration
