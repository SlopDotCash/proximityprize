/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/ExactPeelRankD2.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelSlice

/-!
# The six-factor kernel construction for order-two contact
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
open scoped BigOperators

noncomputable section

/-! ### 3. Exact Order-`D = 2` Region-III & Global Contact Rank Equality -/

/-- Additive monomial order `(e_0, -e_1, e_2)` on `Fin 3 →₀ ℕ` (via `Prod.Lex`). -/
def domKey2 (e : Fin 3 →₀ ℕ) : ℕ ×ₗ ℤ ×ₗ ℕ :=
  toLex (e 0, toLex (-(e 1 : ℤ), e 2))

private theorem domKey2_lt_iff (a b : Fin 3 →₀ ℕ) :
    domKey2 a < domKey2 b ↔
      a 0 < b 0 ∨ (a 0 = b 0 ∧ b 1 < a 1) ∨ (a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 < b 2) := by
  simp only [domKey2, Prod.Lex.lt_iff, ofLex_toLex, neg_lt_neg_iff, neg_inj, Nat.cast_lt,
    Nat.cast_inj]
  tauto

private theorem domKey2_add_lt_add_left (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (c + a) < domKey2 (c + b) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

private theorem domKey2_add_lt_add_right (a b c : Fin 3 →₀ ℕ) (h : domKey2 a < domKey2 b) :
    domKey2 (a + c) < domKey2 (b + c) := by
  rw [domKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]; omega

/-- The 6 explicit primal `Z`-polynomial factors for `D = 2` Region III (all with lead coeff `+1`
under `domKey2`). -/
def d2FacL0 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0
def d2FacL1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 0 - MvPolynomial.X 1
def d2FacL2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2
def d2FacY1 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 1
def d2FacY2 (K : Type*) [CommRing K] : ScalarPoly 2 K := MvPolynomial.X 2
def d2FacQ2 (K : Type*) [CommRing K] : ScalarPoly 2 K :=
  MvPolynomial.X 0 * (MvPolynomial.X 2 - MvPolynomial.X 1) + MvPolynomial.X 1 ^ 2

private def IsMonicDom2 {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (e : Fin 3 →₀ ℕ) : Prop :=
  P.coeff e = 1 ∧ ∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 → w = e ∨ domKey2 w < domKey2 e

private theorem isMonicDom2_one (K : Type*) [CommRing K] :
    IsMonicDom2 (1 : ScalarPoly 2 K) 0 := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · exact Or.inl h.symm
  · exact absurd rfl hw

private theorem isMonicDom2_mul {K : Type*} [CommRing K]
    {P Q : ScalarPoly 2 K} {e1 e2 : Fin 3 →₀ ℕ}
    (hP : IsMonicDom2 P e1) (hQ : IsMonicDom2 Q e2) :
    IsMonicDom2 (P * Q) (e1 + e2) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (e1, e2)]
    · rw [hP.1, hQ.1, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = e1 + e2 := Finset.mem_antidiagonal.mp hx
      by_cases h1 : P.coeff x.1 = 0
      · rw [h1, zero_mul]
      · by_cases h2 : Q.coeff x.2 = 0
        · rw [h2, mul_zero]
        · exfalso
          rcases hP.2 x.1 h1 with hx1 | hx1
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · exact hne (Prod.ext hx1 hx2)
            · have hlt := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have h1' : e1 + x.2 = e1 + e2 := calc
                e1 + x.2 = x.1 + x.2 := by rw [hx1]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · have hlt := domKey2_add_lt_add_right x.1 e1 e2 hx1
              have h1' : x.1 + e2 = e1 + e2 := calc
                x.1 + e2 = x.1 + x.2 := by rw [hx2]
                _ = e1 + e2 := hsum
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
            · have hlt1 := domKey2_add_lt_add_right x.1 e1 x.2 hx1
              have hlt2 := domKey2_add_lt_add_left x.2 e2 e1 hx2
              have hlt := hlt1.trans hlt2
              rw [hsum] at hlt
              exact lt_irrefl _ hlt
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : (e1, e2).1 + (e1, e2).2 = e1 + e2)) h
  · intro w hw
    rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    rcases hP.2 x.1 (left_ne_zero_of_mul hxne) with hx1 | hx1
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inl (by rw [← hsum, hx1, hx2])
      · exact Or.inr (by rw [← hsum, hx1]; exact domKey2_add_lt_add_left x.2 e2 e1 hx2)
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inr (by rw [← hsum, hx2]; exact domKey2_add_lt_add_right x.1 e1 e2 hx1)
      · exact Or.inr (by
          rw [← hsum]
          exact (domKey2_add_lt_add_right x.1 e1 x.2 hx1).trans
            (domKey2_add_lt_add_left x.2 e2 e1 hx2))

private theorem isMonicDom2_pow {K : Type*} [CommRing K]
    {P : ScalarPoly 2 K} {e : Fin 3 →₀ ℕ} (hP : IsMonicDom2 P e) (n : ℕ) :
    IsMonicDom2 (P ^ n) (n • e) := by
  induction n with
  | zero => simpa using isMonicDom2_one K
  | succ n ih =>
    rw [pow_succ, add_smul, one_smul]
    exact isMonicDom2_mul ih hP

/-- Multiplicative invariant for primal `D = 2` polynomials:
homogeneous of grade `g`, `jetIdx ∈ [jmin, jmax]`, and `phiPlain 2 K P` has every monomial
with `tord = 3*w_0 + jetIdx w ≥ tmin`. -/
private def D2Inv {K : Type*} [CommRing K] (P : ScalarPoly 2 K) (g jmin jmax tmin : ℕ) : Prop :=
  (∀ w : Fin 3 →₀ ℕ, P.coeff w ≠ 0 →
    grade w = g ∧ jmin ≤ jetIdx w ∧ jetIdx w ≤ jmax) ∧
  (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K P).coeff w ≠ 0 → tmin ≤ 3 * w 0 + jetIdx w)

private theorem d2Inv_one (K : Type*) [CommRing K] :
    D2Inv (1 : ScalarPoly 2 K) 0 0 0 0 := by
  refine ⟨fun w hw => ?_, fun _ _ => Nat.zero_le _⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp [grade_zero, jetIdx_zero]
  · exact absurd rfl hw

private theorem d2Inv_mul {K : Type*} [CommRing K] {P Q : ScalarPoly 2 K}
    {g1 j1 J1 t1 g2 j2 J2 t2 : ℕ}
    (hP : D2Inv P g1 j1 J1 t1) (hQ : D2Inv Q g2 j2 J2 t2) :
    D2Inv (P * Q) (g1 + g2) (j1 + j2) (J1 + J2) (t1 + t2) := by
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal w, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.1 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.1 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, grade_add, jetIdx_add]; omega
  · rw [map_mul, MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ :
        ∃ x ∈ Finset.antidiagonal w,
          (phiPlain 2 K P).coeff x.1 * (phiPlain 2 K Q).coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.2 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.2 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum, jetIdx_add, Finsupp.add_apply]; omega

private theorem d2Inv_pow {K : Type*} [CommRing K] {P : ScalarPoly 2 K}
    {g j J t : ℕ} (hP : D2Inv P g j J t) (n : ℕ) :
    D2Inv (P ^ n) (n * g) (n * j) (n * J) (n * t) := by
  induction n with
  | zero => simpa using d2Inv_one K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact d2Inv_mul ih hP

private def d2e0 : Fin 3 →₀ ℕ := Finsupp.single 0 1
private def d2e1 : Fin 3 →₀ ℕ := Finsupp.single 1 1
private def d2e2 : Fin 3 →₀ ℕ := Finsupp.single 2 1

private theorem phiPlain2_X0 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 := by
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_zero, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  ring

private theorem phiPlain2_X1 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  change phiPlain 2 K (MvPolynomial.X (0 : Fin 2).succ) = MvPolynomial.X (0 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem phiPlain2_X2 (K : Type*) [CommRing K] :
    phiPlain 2 K (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  change phiPlain 2 K (MvPolynomial.X (1 : Fin 2).succ) = MvPolynomial.X (1 : Fin 2).succ
  simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem coeff_X3_eq {K : Type*} [CommRing K] (i : Fin 3) (w : Fin 3 →₀ ℕ) :
    (MvPolynomial.X i : ScalarPoly 2 K).coeff w = if Finsupp.single i 1 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]

private theorem grade_single3 (i : Fin 3) : grade (Finsupp.single i 1) = 1 := by
  fin_cases i <;> simp [grade]

private theorem jetIdx_single3 (i : Fin 3) : jetIdx (Finsupp.single i 1) = i.val := by
  fin_cases i <;> simp [jetIdx, Fin.sum_univ_three]

private theorem d2FacL0_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL0 K) d2e0 ∧ D2Inv (d2FacL0 K) 1 0 0 1 := by
  refine ⟨⟨by simp [d2FacL0, d2e0], fun w hw => ?_⟩, ?_, ?_⟩
  · unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · intro w hw; unfold d2FacL0 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · intro w hw
    unfold d2FacL0 at hw
    rw [phiPlain2_X0, mv_coeff_add, mv_coeff_add,
      coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [jetIdx_single3]
        · simp [h0, h1, h2] at hw

private theorem d2FacL1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL1 K) d2e0 ∧ D2Inv (d2FacL1 K) 1 0 1 2 := by
  have hphi : phiPlain 2 K (d2FacL1 K) = MvPolynomial.X 0 + MvPolynomial.X 2 := by
    simp only [d2FacL1, map_sub, phiPlain2_X0, phiPlain2_X1]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL1 d2e0
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp at this),
      sub_zero]
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · simp [h0, h1] at hw
  · unfold d2FacL1 at hw
    rw [MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · simp [h0, h1] at hw
  · rw [hphi, mv_coeff_add, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [jetIdx_single3]
    · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
      · subst h2; simp [jetIdx_single3]
      · simp [h0, h2] at hw

private theorem d2FacL2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacL2 K) d2e0 ∧ D2Inv (d2FacL2 K) 1 0 2 3 := by
  have hphi : phiPlain 2 K (d2FacL2 K) = MvPolynomial.X 0 := by
    simp only [d2FacL2, map_sub, phiPlain2_X0, phiPlain2_X1, phiPlain2_X2]; ring
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacL2 d2e0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq]
    have h01 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    have h02 : Finsupp.single (2 : Fin 3) 1 ≠ Finsupp.single (0 : Fin 3) 1 := fun h => by
      have := congrFun (congrArg DFunLike.coe h) 0; simp at this
    rw [ite_eq_left rfl, ite_eq_right h01, ite_eq_right h02]
    ring
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · right; subst h1; rw [domKey2_lt_iff]; simp [d2e0]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0]
        · simp [h0, h1, h2] at hw
  · unfold d2FacL2 at hw
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_X3_eq, coeff_X3_eq, coeff_X3_eq] at hw
    by_cases h0 : Finsupp.single (0 : Fin 3) 1 = w
    · subst h0; simp [grade_single3, jetIdx_single3]
    · by_cases h1 : Finsupp.single (1 : Fin 3) 1 = w
      · subst h1; simp [grade_single3, jetIdx_single3]
      · by_cases h2 : Finsupp.single (2 : Fin 3) 1 = w
        · subst h2; simp [grade_single3, jetIdx_single3]
        · simp [h0, h1, h2] at hw
  · rw [hphi, coeff_X3_eq] at hw
    split_ifs at hw with h0
    · subst h0; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY1_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY1 K) d2e1 ∧ D2Inv (d2FacY1 K) 1 1 1 1 := by
  refine ⟨⟨by simp [d2FacY1, d2e1], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY1 at hw; rw [phiPlain2_X1, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacY2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacY2 K) d2e2 ∧ D2Inv (d2FacY2 K) 1 2 2 2 := by
  refine ⟨⟨by simp [d2FacY2, d2e2], fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · exact Or.inl h.symm
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [grade_single3, jetIdx_single3]
    · exact absurd rfl hw
  · unfold d2FacY2 at hw; rw [phiPlain2_X2, coeff_X3_eq] at hw
    split_ifs at hw with h
    · subst h; simp [jetIdx_single3]
    · exact absurd rfl hw

private theorem d2FacQ2_spec (K : Type*) [CommRing K] :
    IsMonicDom2 (d2FacQ2 K) (d2e0 + d2e2) ∧ D2Inv (d2FacQ2 K) 2 1 2 4 := by
  have hQ : d2FacQ2 K =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e1 + d2e1) 1 := by
    unfold d2FacQ2
    rw [mul_sub, sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  have hphi : phiPlain 2 K (d2FacQ2 K) =
      MvPolynomial.monomial (d2e0 + d2e2) 1 -
      MvPolynomial.monomial (d2e0 + d2e1) 1 +
      MvPolynomial.monomial (d2e2 + d2e2) 1 := by
    have h1 : phiPlain 2 K (d2FacQ2 K) =
        MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 2 * MvPolynomial.X 2 := by
      simp only [d2FacQ2, map_add, map_sub, map_mul, map_pow, phiPlain2_X0, phiPlain2_X1,
        phiPlain2_X2]; ring
    rw [h1, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X]
    simp only [d2e0, d2e1, d2e2, MvPolynomial.monomial_mul_monomial, one_mul]
  refine ⟨⟨?_, fun w hw => ?_⟩, fun w hw => ?_, fun w hw => ?_⟩
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
      ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 2; simp [d2e0, d2e1, d2e2] at this),
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [d2e0, d2e1, d2e2] at this)]
    ring
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · exact Or.inl h1.symm
    · by_cases h2 : d2e0 + d2e1 = w
      · right; subst h2; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
      · by_cases h3 : d2e1 + d2e1 = w
        · right; subst h3; rw [domKey2_lt_iff]; simp [d2e0, d2e1, d2e2]
        · simp [h1, h2, h3] at hw
  · rw [hQ, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
      · by_cases h3 : d2e1 + d2e1 = w
        · subst h3; simp [d2e1, grade_add, jetIdx_add, grade_single3, jetIdx_single3]
        · simp [h1, h2, h3] at hw
  · rw [hphi, mv_coeff_add, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial] at hw
    by_cases h1 : d2e0 + d2e2 = w
    · subst h1; simp [d2e0, d2e2, jetIdx_add, jetIdx_single3]
    · by_cases h2 : d2e0 + d2e1 = w
      · subst h2; simp [d2e0, d2e1, jetIdx_add, jetIdx_single3]
      · by_cases h3 : d2e2 + d2e2 = w
        · subst h3; simp [d2e2, jetIdx_add, jetIdx_single3]
        · simp [h1, h2, h3] at hw

/-- Exact closed-form `phiPlain 2` minimum `tord` achieved by the 6-factor primal polynomial at
`e ∈ blockDomExp 2 J s k`. -/
def valD2 (J k : ℕ) (e : Fin 3 →₀ ℕ) : ℕ :=
  let ji := jetIdx e
  min (ji + 3 * e 0)
    (min ((J + ji + 4 * e 0) / 2)
      (min (J + e 0 + e 2) (ji + e 0 + k)))

/-- Leading-monomial set of the 6-factor unitriangular kernel for `phiBlockMat 1 m J s k K`. -/
def leadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => m + J - k ≤ valD2 J k e

/-- Complement of `leadSetD2` inside `blockDomExp 2 J s k`. -/
def nonLeadSetD2 (m J s k : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (blockDomExp 2 J s k).filter fun e => valD2 J k e < m + J - k

/-- Unitriangular rank upper bound for `D = 2` Region III (`phiBlockMat 1 m J s k K`):
`rank_K(phiBlockMat 1 m J s k K) ≤ (nonLeadSetD2 m J s k).card` over EVERY field `K`. -/
theorem regionIII_D2_rank_le_nonLead (m J s k : ℕ) (K : Type*) [Field K] (hk : k ≤ J) :
    (phiBlockMat 1 m J s k K).rank ≤ (nonLeadSetD2 m J s k).card := by
  classical
  let S : Finset (blockDomExp 2 J s k) :=
    Finset.univ.filter fun e : blockDomExp 2 J s k => m + J - k ≤ valD2 J k e.1
  have hcard_sum : S.card + (nonLeadSetD2 m J s k).card = (blockDomExp 2 J s k).card := by
    have hS_eq : S.card = (leadSetD2 m J s k).card := by
      unfold leadSetD2
      refine Finset.card_bij (fun (e : blockDomExp 2 J s k) _ => e.1)
        (fun e he => Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun e he => ?_)
      have he' := Finset.mem_filter.mp he
      exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩
    rw [hS_eq]
    unfold leadSetD2 nonLeadSetD2
    have h := Finset.card_filter_add_card_filter_not (s := blockDomExp 2 J s k)
      (p := fun e => m + J - k ≤ valD2 J k e)
    simpa only [not_le] using h
  -- For each `e ∈ blockDomExp 2 J s k`, pick optimal `a` for `Q2` and greedy `(n2, n1, n0)` for `L2, L1, L0`.
  let polyOf (e : blockDomExp 2 J s k) : ScalarPoly 2 K :=
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    d2FacQ2 K ^ a * d2FacL2 K ^ n2 * d2FacL1 K ^ n1 * d2FacL0 K ^ n0 *
      d2FacY1 K ^ e1 * d2FacY2 K ^ (e2 - a)
  have hpoly_spec (e : blockDomExp 2 J s k) :
      IsMonicDom2 (polyOf e) e.1 ∧
      (∀ w : Fin 3 →₀ ℕ, (polyOf e).coeff w ≠ 0 → w ∈ blockDomExp 2 J s k) ∧
      (∀ w : Fin 3 →₀ ℕ, (phiPlain 2 K (polyOf e)).coeff w ≠ 0 →
        valD2 J k e.1 ≤ 3 * w 0 + jetIdx w) := by
    obtain ⟨hgs, hlo, hhi⟩ := mem_blockDomExp.mp e.2
    have hji_eq : jetIdx e.1 = e.1 1 + 2 * e.1 2 := by
      simp [jetIdx, Fin.sum_univ_three]
    have hgr_eq : grade e.1 = e.1 0 + e.1 1 + e.1 2 := by
      simp [grade, Fin.sum_univ_three]
    let e0 := e.1 0
    let e1 := e.1 1
    let e2 := e.1 2
    let ji := jetIdx e.1
    let dlo := ji - (J - k)
    let dhi := J - ji
    let Amax := min e0 (min e2 dlo)
    let a := if dhi ≤ 2 * e0 then min Amax ((2 * e0 - dhi) / 2) else 0
    let rem0 := e0 - a
    let rise := min (2 * rem0) dhi
    let n2 := rise / 2
    let n1 := rise % 2
    let n0 := rem0 - n2 - n1
    have ha_le : a ≤ e0 ∧ a ≤ e2 ∧ a ≤ dlo := by
      dsimp only [a, Amax]; split_ifs <;> omega
    have hrem : n2 + n1 + n0 = rem0 := by
      dsimp only [n0, n1, n2, rise]; omega
    have hlead_raw : IsMonicDom2 (polyOf e)
        (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) :=
      isMonicDom2_mul
        (isMonicDom2_mul
          (isMonicDom2_mul
            (isMonicDom2_mul
              (isMonicDom2_mul (isMonicDom2_pow (d2FacQ2_spec K).1 a)
                (isMonicDom2_pow (d2FacL2_spec K).1 n2))
              (isMonicDom2_pow (d2FacL1_spec K).1 n1))
            (isMonicDom2_pow (d2FacL0_spec K).1 n0))
          (isMonicDom2_pow (d2FacY1_spec K).1 e1))
        (isMonicDom2_pow (d2FacY2_spec K).1 (e2 - a))
    have he_eq :
        a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2 =
          e.1 := by
      ext i; fin_cases i
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 0 = e.1 0
        simp [d2e0, d2e1, d2e2]
        dsimp only [e0, rem0] at hrem ha_le ⊢; omega
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 1 = e.1 1
        simp [d2e0, d2e1, d2e2, e1]
      · change (a • (d2e0 + d2e2) + n2 • d2e0 + n1 • d2e0 + n0 • d2e0 + e1 • d2e1 + (e2 - a) • d2e2) 2 = e.1 2
        simp [d2e0, d2e1, d2e2]
        dsimp only [e2] at ha_le ⊢; omega
    rw [he_eq] at hlead_raw
    have hinv_raw :=
      d2Inv_mul
        (d2Inv_mul
          (d2Inv_mul
            (d2Inv_mul
              (d2Inv_mul (d2Inv_pow (d2FacQ2_spec K).2 a)
                (d2Inv_pow (d2FacL2_spec K).2 n2))
              (d2Inv_pow (d2FacL1_spec K).2 n1))
            (d2Inv_pow (d2FacL0_spec K).2 n0))
          (d2Inv_pow (d2FacY1_spec K).2 e1))
        (d2Inv_pow (d2FacY2_spec K).2 (e2 - a))
    have hval_bound :
        valD2 J k e.1 ≤ a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 := by
      have hlin : a * 4 + n2 * 3 + n1 * 2 + n0 * 1 + e1 * 1 + (e2 - a) * 2 =
          ji + e0 + a + rise := by
        have : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
        dsimp only [e0, e1, e2, ji, rem0] at hji_eq ha_le hrem this ⊢; omega
      rw [hlin]
      have hmin_ge :
          min (ji + 3 * e0) (min ((J + ji + 4 * e0) / 2) (min (J + e0 + e2) (ji + e0 + k))) ≤
            ji + e0 + a + rise := by
        dsimp only [a, Amax, rem0, rise, dlo, dhi, ji, e0, e2] at hlo hhi ⊢
        by_cases hcase : J - jetIdx e.1 ≤ 2 * e.1 0
        · rw [ite_eq_left hcase]
          by_cases hmin : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) ≤
              (2 * e.1 0 - (J - jetIdx e.1)) / 2
          · rw [min_eq_left hmin]
            have hrise : min (2 * (e.1 0 - min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k)))))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise]
            have h1 : min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 0 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = e.1 2 ∨
                min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))) = jetIdx e.1 - (J - k) := by omega
            rcases h1 with hm | hm | hm <;> rw [hm]
            · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (by omega)))
            · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by omega)))
          · have hmin_eq : min (min (e.1 0) (min (e.1 2) (jetIdx e.1 - (J - k))))
                ((2 * e.1 0 - (J - jetIdx e.1)) / 2) = (2 * e.1 0 - (J - jetIdx e.1)) / 2 :=
              min_eq_right (by omega)
            rw [hmin_eq]
            have hrise2 : min (2 * (e.1 0 - (2 * e.1 0 - (J - jetIdx e.1)) / 2))
                (J - jetIdx e.1) = J - jetIdx e.1 := by omega
            rw [hrise2]
            exact (min_le_right _ _).trans ((min_le_left _ _).trans (by omega))
        · rw [ite_eq_right hcase]
          exact (min_le_left _ _).trans (by omega)
      exact hmin_ge
    refine ⟨hlead_raw, fun w hw => ?_, fun w hw => ?_⟩
    · obtain ⟨hgw, hjl, hjh⟩ := hinv_raw.1 w hw
      rw [mem_blockDomExp]
      have h2n : 2 * n2 + n1 = rise := by dsimp only [n2, n1]; omega
      dsimp only [e0, e1, e2, ji, dlo, dhi, rem0, rise] at hgs hlo hhi hji_eq hgr_eq ha_le hrem h2n hgw hjl hjh ⊢
      refine ⟨by omega, by omega, by omega⟩
    · exact hval_bound.trans (hinv_raw.2 w hw)
  let vec (e : S) : blockDomExp 2 J s k → K := fun w => (polyOf e.1).coeff w.1
  have hker : ∀ e : S, (phiBlockMat 1 m J s k K).mulVec (vec e) = 0 := by
    intro e
    funext w
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hphi_eq :
        ∑ x : blockDomExp 2 J s k, phiBlockMat 1 m J s k K w x * vec e x =
        (phiPlain 2 K (polyOf e.1)).coeff w.1 := by
      conv_rhs => rw [(polyOf e.1).as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hsub : (polyOf e.1).support ⊆ blockDomExp 2 J s k :=
        fun x hx => (hpoly_spec e.1).2.1 x (MvPolynomial.mem_support_iff.mp hx)
      rw [Finset.sum_subset hsub (fun x _ hx => by
        simp [MvPolynomial.notMem_support_iff.mp hx])]
      rw [← Finset.sum_coe_sort (blockDomExp 2 J s k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsm : MvPolynomial.monomial x.1 ((polyOf e.1).coeff x.1) =
          (polyOf e.1).coeff x.1 • MvPolynomial.monomial x.1 (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
      rfl
    rw [hphi_eq]
    by_contra hnz
    have hge := (hpoly_spec e.1).2.2 w.1 hnz
    have hval := (Finset.mem_filter.mp e.2).2
    obtain ⟨_, _, hm_lt⟩ := mem_blockTargExp.mp w.2
    omega
  have hdiag : ∀ e : S, vec e e.1 ≠ 0 := by
    intro e; dsimp only [vec]; rw [(hpoly_spec e.1).1.1]; exact one_ne_zero
  have hsupp_tri : ∀ (e : S) (w : blockDomExp 2 J s k), vec e w ≠ 0 →
      w = e.1 ∨ domKey2 w.1 < domKey2 e.1.1 := by
    intro e w hw
    rcases (hpoly_spec e.1).1.2 w.1 hw with heq | hlt
    · exact Or.inl (Subtype.ext heq)
    · exact Or.inr hlt
  have hmain := matrix_rank_le_card_sub_of_unitriangular_ker
    (phiBlockMat 1 m J s k K) S (fun w : blockDomExp 2 J s k => domKey2 w.1)
    vec hker hdiag hsupp_tri
  have hcardC : Fintype.card (blockDomExp (1 + 1) J s k) = (blockDomExp 2 J s k).card := by
    exact Fintype.card_coe (blockDomExp 2 J s k)
  rw [hcardC] at hmain
  omega

end

end ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2
