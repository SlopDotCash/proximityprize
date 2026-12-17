/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointInitialRank
import ArkLib.Research.ProximityGap.Frontier.ThirdJointContactGain
import Mathlib.Algebra.Order.Monoid.Prod

/-! # Supported products realizing the joint-cap contact optimum

The seven integral replacement identities from `mca-third-flags.md` now
realize every `ThirdJointContactGain.Attains` certificate by actual polynomials.
The initial term, homogeneous strip, joint cap and contact order are retained.
This supplies local kernels; it does not assert an MCA or list endpoint.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointProductWitness
open MvPolynomial Finset ThirdTaylorParent ThirdJointKernelRank ThirdJointInitialRank
noncomputable section
variable {F : Type*} [Field F]

/-- Derivative index followed by the two high-jet exponents. -/
def key : Exp →+ (ℕ ×ₗ (ℕ ×ₗ ℕ)) where
  toFun e := toLex (e 1 + 2 * e 2 + 3 * e 3, toLex (e 2, e 3))
  map_zero' := rfl
  map_add' a b := by
    change (a 1 + b 1 + 2 * (a 2 + b 2) + 3 * (a 3 + b 3),
      (a 2 + b 2, a 3 + b 3)) =
      (a 1 + 2 * a 2 + 3 * a 3 + (b 1 + 2 * b 2 + 3 * b 3),
      (a 2 + b 2, a 3 + b 3))
    congr 1; omega

@[simp] theorem key_apply (e : Exp) :
    key e = toLex (e 1 + 2 * e 2 + 3 * e 3, toLex (e 2, e 3)) := rfl

/-- Actual support and contact certificates for one replacement product. -/
structure Witness (P : MvPolynomial (Fin 4) F) (e : Exp) (b q g : ℕ) : Prop where
  initial : Initial key P e
  support : ∀ a ∈ P.support,
    a 0 + a 1 + a 2 + a 3 = e 0 + e 1 + e 2 + e 3 ∧
    e 1 + 2 * e 2 + 3 * e 3 ≤ a 1 + 2 * a 2 + 3 * a 3 ∧
    a 1 + 2 * a 2 + 3 * a 3 ≤ e 1 + 2 * e 2 + 3 * e 3 + b ∧
    a 2 + a 3 ≤ e 2 + e 3 + q
  contact : taylor P ∈ restrictWeightedOrder outputWeight (e 2 + 2 * e 3 + g)

/-- All four support budgets and the strict unit initial term multiply. -/
theorem Witness.mul {P Q : MvPolynomial (Fin 4) F} {e f : Exp}
    {b q g b' q' g' : ℕ} (hP : Witness P e b q g) (hQ : Witness Q f b' q' g') :
    Witness (P * Q) (e + f) (b + b') (q + q') (g + g') := by
  refine ⟨initial_mul key hP.initial hQ.initial, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp (support_mul _ _ ha)
    have hp := hP.support u hu
    have hq := hQ.support v hv
    simp only [Finsupp.add_apply]
    omega
  · rw [map_mul]
    have h := mul_mem_restrictWeightedOrder hP.contact hQ.contact
    convert h using 1
    simp only [Finsupp.add_apply]
    congr 1
    omega

private theorem x_contact (i : Fin 4) : taylor (X i : MvPolynomial (Fin 4) F) ∈
    restrictWeightedOrder outputWeight (![0, 0, 1, 2] i) := by
  fin_cases i
  · change _ ∈ restrictWeightedOrder outputWeight 0
    rw [restrictWeightedOrder_zero]; trivial
  all_goals simp only [taylor, bind₁_X_right, Matrix.cons_val, Fin.isValue,
    Nat.succ_eq_add_one, Nat.reduceAdd, Fin.reduceFinMk]
  all_goals exact X_mem_restrictWeightedOrder outputWeight _ (by decide)

/-- Unused resources remain available at the monomial leaf. -/
theorem monomial_witness (s i j l b q : ℕ) :
    Witness (monomial (exponent s i j l) (1 : F)) (exponent s i j l) b q 0 := by
  constructor
  · constructor
    · simp
    · intro a ha hne
      exact (hne (mem_singleton.mp (support_monomial_subset ha))).elim
  · intro a ha
    have he := mem_singleton.mp (support_monomial_subset ha)
    subst a
    simp
  · have hm : monomial (exponent s i j l) (1 : F) =
        X 0 ^ s * X 1 ^ i * X 2 ^ j * X 3 ^ l := by
      simp [monomial_eq, Finsupp.prod_fintype, exponent, Fin.prod_univ_succ, mul_assoc]
    rw [hm, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    have h := mul_mem_restrictWeightedOrder
      (mul_mem_restrictWeightedOrder
        (mul_mem_restrictWeightedOrder (pow_mem_restrictWeightedOrder (x_contact (F := F) 0) s)
          (pow_mem_restrictWeightedOrder (x_contact (F := F) 1) i))
        (pow_mem_restrictWeightedOrder (x_contact (F := F) 2) j))
      (pow_mem_restrictWeightedOrder (x_contact (F := F) 3) l)
    simpa [exponent, Nat.mul_comm] using h

private theorem decode_order (data : Data) (g : ℕ)
    (h : ∀ p ∈ data, g ≤ p.1.2.1 + 2 * p.1.2.2.1 + 3 * p.1.2.2.2) :
    decode (F := F) data ∈ restrictWeightedOrder outputWeight g := by
  induction data with
  | nil => simp [decode]
  | cons a data ih =>
    simp only [decode, List.map_cons, List.sum_cons]
    apply Submodule.add_mem
    · apply (monomial_mem_restrictWeightedOrder _ _ _ _).mpr
      left
      simpa [encode, exponent, Finsupp.weight_eq_sum, Fin.sum_univ_succ,
        outputWeight, Nat.mul_comm, Nat.add_assoc] using h a (by simp)
    · exact ih (fun p hp => h p (by simp [hp]))

private theorem decode_term (data : Data) {a : Exp}
    (h : a ∈ (decode (F := F) data).support) : ∃ p ∈ data, a = encode p.1 := by
  induction data with
  | nil => simp [decode] at h
  | cons p data ih =>
    simp only [decode, List.map_cons, List.sum_cons] at h
    rcases mem_union.mp (support_add h) with h | h
    · exact ⟨p, by simp, mem_singleton.mp (support_monomial_subset h)⟩
    · obtain ⟨q, hq, he⟩ := ih h
      exact ⟨q, by simp [hq], he⟩

private theorem table_witness (data image : Data) (e : Key) (b q g : ℕ)
    (hc : read data e = 1)
    (hi : ∀ p ∈ data, p.1 ≠ e → key (encode e) < key (encode p.1))
    (hs : ∀ p ∈ data,
      p.1.1 + p.1.2.1 + p.1.2.2.1 + p.1.2.2.2 = e.1 + e.2.1 + e.2.2.1 + e.2.2.2 ∧
      e.2.1 + 2 * e.2.2.1 + 3 * e.2.2.2 ≤ p.1.2.1 + 2 * p.1.2.2.1 + 3 * p.1.2.2.2 ∧
      p.1.2.1 + 2 * p.1.2.2.1 + 3 * p.1.2.2.2 ≤ e.2.1 + 2 * e.2.2.1 + 3 * e.2.2.2 + b ∧
      p.1.2.2.1 + p.1.2.2.2 ≤ e.2.2.1 + e.2.2.2 + q)
    (he : taylor (decode (F := F) data) = decode image)
    (ho : ∀ p ∈ image, e.2.2.1 + 2 * e.2.2.2 + g ≤
      p.1.2.1 + 2 * p.1.2.2.1 + 3 * p.1.2.2.2) :
    Witness (decode data : MvPolynomial (Fin 4) F) (encode e) b q g := by
  constructor
  · refine ⟨?_, ?_⟩
    · rw [decode_coeff, hc, Int.cast_one]
    · intro a ha hne
      obtain ⟨p, hp, rfl⟩ := decode_term data ha
      exact hi p hp (fun h => hne (congrArg encode h))
  · intro a ha
    obtain ⟨p, hp, rfl⟩ := decode_term data ha
    exact hs p hp
  · rw [he]
    exact decode_order image _ ho

/-- Normalized integral replacement `d`. -/
def parentd : Data := [((1, 0, 0, 0), 1), ((0, 1, 0, 0), -1)]

private theorem parentd_witness :
    Witness (decode parentd : MvPolynomial (Fin 4) F)
      (encode (1, 0, 0, 0)) 1 0 1 := by
  apply table_witness parentd [((0, 1, 0, 0), -1), ((0, 0, 1, 0), 1),
    ((0, 0, 0, 1), -1)] (1, 0, 0, 0) 1 0 1
  · decide
  · intro p hp hn
    simp only [parentd, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentd, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `e`. -/
def parente : Data := [((1, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 1, 0), 1)]

private theorem parente_witness :
    Witness (decode parente : MvPolynomial (Fin 4) F)
      (encode (1, 0, 0, 0)) 2 1 2 := by
  apply table_witness parente [((0, 0, 1, 0), 1), ((0, 0, 0, 1), -1)] (1, 0, 0, 0) 2 1 2
  · decide
  · intro p hp hn
    simp only [parente, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parente, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `f`. -/
def parentf : Data := [((1, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 1, 0), 1), ((0, 0, 0, 1), -1)]

private theorem parentf_witness :
    Witness (decode parentf : MvPolynomial (Fin 4) F)
      (encode (1, 0, 0, 0)) 3 1 3 := by
  apply table_witness parentf [((0, 0, 0, 1), -1)] (1, 0, 0, 0) 3 1 3
  · decide
  · intro p hp hn
    simp only [parentf, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentf, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `P`. -/
def parentP : Data := [((1, 1, 0, 0), 1), ((1, 0, 1, 0), 1), ((0, 2, 0, 0), -1)]

private theorem parentP_witness :
    Witness (decode parentP : MvPolynomial (Fin 4) F)
      (encode (1, 1, 0, 0)) 1 1 2 := by
  apply table_witness parentP [((1, 0, 1, 0), 1), ((1, 0, 0, 1), -1), ((0, 2, 0, 0), -1),
    ((0, 1, 1, 0), 1), ((0, 1, 0, 1), -1)] (1, 1, 0, 0) 1 1 2
  · decide
  · intro p hp hn
    simp only [parentP, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentP, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `Q`. -/
def parentQ : Data := [((1, 0, 0, 1), -1), ((1, 1, 0, 0), 1), ((0, 1, 1, 0), 1), ((0, 2, 0, 0), -1)]

private theorem parentQ_witness :
    Witness (decode parentQ : MvPolynomial (Fin 4) F)
      (encode (1, 1, 0, 0)) 2 1 3 := by
  apply table_witness parentQ [((0, 1, 1, 0), 1), ((0, 0, 2, 0), -1), ((0, 0, 1, 1), 1),
    ((1, 0, 0, 1), -1)] (1, 1, 0, 0) 2 1 3
  · decide
  · intro p hp hn
    simp only [parentQ, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentQ, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `R`. -/
def parentR : Data := [((0, 1, 1, 0), -1), ((0, 1, 0, 1), -1), ((1, 0, 1, 0), 1),
    ((1, 0, 0, 1), 1), ((0, 0, 2, 0), 1)]

private theorem parentR_witness :
    Witness (decode parentR : MvPolynomial (Fin 4) F)
      (encode (1, 0, 1, 0)) 2 1 3 := by
  apply table_witness parentR [((0, 1, 0, 1), -1), ((0, 0, 2, 0), 1),
    ((0, 0, 1, 1), -1)] (1, 0, 1, 0) 2 1 3
  · decide
  · intro p hp hn
    simp only [parentR, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentR, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor]
    ; ring
  · decide

/-- Normalized integral replacement `T`. -/
def parentT : Data := [((2, 0, 0, 1), -1), ((2, 0, 1, 0), -1), ((1, 1, 1, 0), 2),
    ((1, 2, 0, 0), 1), ((0, 3, 0, 0), -1)]

private theorem parentT_witness :
    Witness (decode parentT : MvPolynomial (Fin 4) F)
      (encode (1, 2, 0, 0)) 1 1 3 := by
  apply table_witness parentT [((1, 1, 1, 0), 2), ((1, 0, 2, 0), -2), ((1, 0, 1, 1), 2),
    ((0, 2, 1, 0), 1), ((0, 1, 2, 0), 1), ((0, 0, 3, 0), -1), ((0, 0, 2, 1), 2),
    ((0, 0, 1, 2), -1), ((0, 3, 0, 0), -1), ((0, 2, 0, 1), -2), ((0, 1, 0, 2), -1),
    ((2, 0, 0, 1), -1)] (1, 2, 0, 0) 1 1 3
  · decide
  · intro p hp hn
    simp only [parentT, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact (hn rfl).elim | norm_num [key_apply, encode, exponent, Prod.Lex.lt_iff]
  · decide
  · simp [parentT, decode, encode, monomial_eq, Finsupp.prod_fintype,
      exponent, Fin.prod_univ_succ, taylor, map_ofNat]
    ; ring
  · decide


private theorem exponent_add (s i j l a b c d : ℕ) :
    exponent s i j l + exponent a b c d = exponent (s+a) (i+b) (j+c) (l+d) := by
  ext x
  fin_cases x <;> simp [exponent]

/-- Every resource derivation has a concrete polynomial witness over every field. -/
theorem realize {s i j b q g : ℕ} (h : ThirdJointContactGain.Attains s i j b q g)
    (l : ℕ) : ∃ P : MvPolynomial (Fin 4) F,
      Witness P (exponent s i j l) b q g := by
  induction h with
  | zero s i j b q => exact ⟨_, monomial_witness s i j l b q⟩
  | d h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentd, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentd_witness
  | e h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parente, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parente_witness
  | f h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentf, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentf_witness
  | conic h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentP, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentP_witness
  | second h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentQ, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentQ_witness
  | mixed h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentR, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentR_witness
  | cubic h ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨P * decode parentT, ?_⟩
    simpa only [encode, exponent_add, Nat.add_zero] using hP.mul parentT_witness

/-- The closed seven-term optimum is realized without a search or rank oracle. -/
theorem optimal_witness (s i j l b q : ℕ) : ∃ P : MvPolynomial (Fin 4) F,
    Witness P (exponent s i j l) b q (ThirdJointContactGain.gain s i j b q) :=
  realize (ThirdJointContactGain.attain s i j b q) l

#print axioms Witness.mul
#print axioms monomial_witness
#print axioms realize
#print axioms optimal_witness
end
end ProximityGap.ThirdJointProductWitness
