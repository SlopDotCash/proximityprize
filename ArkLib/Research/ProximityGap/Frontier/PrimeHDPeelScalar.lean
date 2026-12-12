/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/PeelRankLB.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDSymbolicEulerRank
import ArkLib.Research.ProximityGap.Frontier.PrimeHDPascalRankLB
import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelCore

/-!
# Scalar polynomial automorphisms and Euler block matrices

The scalar reduction evaluates the auxiliary variable at one and absorbs diagonal
signs. A cyclic change of coordinates and Jacobi nullity then identify the dual
blocks with Kronecker–Pascal matrices. This gives the lower bound peelLB.
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open scoped BigOperators

noncomputable section

/-! ### 1. Pure Scalar Polynomial Automorphisms (`phiSigned`, `phiPlain`, `A`, `B`, `A_cyc`, `flip0`) -/

/-- Scalar polynomial ring `K[Y_0, ..., Y_D]`. -/
abbrev ScalarPoly (D : ℕ) (K : Type*) [CommSemiring K] :=
  MvPolynomial (Fin (D + 1)) K

/-- Evaluation at `T = 1` mapping `JetPoly D K →ₐ[K] ScalarPoly D K`. -/
def evalT1 (D : ℕ) (K : Type*) [CommRing K] : JetPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.mapAlgHom (Polynomial.aeval (1 : K))

private theorem evalT1_coeff {D : ℕ} {K : Type*} [CommRing K]
    (P : JetPoly D K) (e : Fin (D + 1) →₀ ℕ) :
    (evalT1 D K P).coeff e = (P.coeff e).eval 1 := by
  have hmap : evalT1 D K P = MvPolynomial.map (Polynomial.aeval (1 : K)).toRingHom P := rfl
  rw [hmap, MvPolynomial.coeff_map]
  change (Polynomial.aeval (1 : K)) (P.coeff e) = _
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  simp

private theorem evalT1_jetMon {D : ℕ} {K : Type*} [Field K]
    (e : Fin (D + 1) →₀ ℕ) (u : ℕ) :
    evalT1 D K (jetMon K e u) = MvPolynomial.monomial e (1 : K) := by
  ext e'
  rw [evalT1_coeff, jetMon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs with h
  · simp [Polynomial.eval_monomial]
  · simp

/-- Signed scalar contact shift `Y_0 ↦ Y_0 + ∑ (-1)^j Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiSigned (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases
      (MvPolynomial.X 0 + ∑ j : Fin D, MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ)
      i

private theorem evalT1_comp_backShiftMap (D : ℕ) (K : Type*) [CommRing K] (P : JetPoly D K) :
    evalT1 D K (backShiftMap D K P) = phiSigned D K (evalT1 D K P) := by
  have hhom :
      (evalT1 D K).comp ((backShiftMap D K).restrictScalars K) =
        (phiSigned D K).comp (evalT1 D K) := by
    apply MvPolynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      change evalT1 D K (backShiftMap D K (MvPolynomial.C Polynomial.X)) =
        phiSigned D K (evalT1 D K (MvPolynomial.C Polynomial.X))
      simp [evalT1, backShiftMap, phiSigned]
    · intro i
      refine Fin.cases ?_ ?_ i
      · change evalT1 D K (backShiftMap D K (MvPolynomial.X 0)) =
          phiSigned D K (evalT1 D K (MvPolynomial.X 0))
        have hX0 : evalT1 D K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [evalT1]
        rw [hX0]
        simp only [backShiftMap, phiSigned, MvPolynomial.aeval_X, Fin.cases_zero, map_add, map_sum,
          map_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hC : evalT1 D K (MvPolynomial.C (backShiftCoeff (R := K) j.val)) =
            MvPolynomial.C ((-1 : K) ^ j.val) := by
          ext e'
          rw [evalT1_coeff, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
          split_ifs with h
          · simp [backShiftCoeff]
          · simp
        have hXj : evalT1 D K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
          simp [evalT1]
        rw [hC, hXj]
      · intro j
        change evalT1 D K (backShiftMap D K (MvPolynomial.X j.succ)) =
          phiSigned D K (evalT1 D K (MvPolynomial.X j.succ))
        simp [evalT1, backShiftMap, phiSigned]
  exact AlgHom.congr_fun hhom P

/-- Diagonal sign involution `Y_0 ↦ Y_0`, `Y_{j+1} ↦ (-1)^j Y_{j+1}`. -/
def signMap (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin D => MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ) i

/-- Diagonal sign scalar associated to an exponent `e`. -/
def expSign {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) : K :=
  ∏ j : Fin D, ((-1 : K) ^ j.val) ^ (e j.succ)

private theorem expSign_mul_self {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) :
    expSign K e * expSign K e = 1 := by
  unfold expSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← mul_pow, ← pow_add, ← two_mul, pow_mul]
  simp

private theorem signMap_monomial {D : ℕ} (K : Type*) [CommRing K] (e : Fin (D + 1) →₀ ℕ) :
    signMap D K (MvPolynomial.monomial e (1 : K)) = MvPolynomial.monomial e (expSign K e) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd]
  rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : signMap D K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [signMap]
  have hs (j : Fin D) : signMap D K (MvPolynomial.X j.succ) =
      MvPolynomial.C ((-1 : K) ^ j.val) * MvPolynomial.X j.succ := by simp [signMap]
  simp_rw [map_pow, h0, hs, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, ← mul_assoc, mul_comm (MvPolynomial.X 0 ^ e 0),
    mul_assoc]
  have hmon : MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, MvPolynomial.X j.succ ^ e j.succ =
      MvPolynomial.monomial e (1 : K) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_succ]
  rw [hmon, MvPolynomial.C_mul_monomial, mul_one]
  rfl

/-- Unsigned scalar contact shift `Phi_D : Y_0 ↦ Y_0 + ∑ Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiPlain (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0 + ∑ j : Fin D, MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ) i

/-- Inverse unsigned contact shift `Phi_D⁻¹ : Y_0 ↦ Y_0 - ∑ Y_{j+1}`, `Y_{j+1} ↦ Y_{j+1}`. -/
def phiPlainInv (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K →ₐ[K] ScalarPoly D K :=
  MvPolynomial.aeval fun i : Fin (D + 1) =>
    Fin.cases (MvPolynomial.X 0 - ∑ j : Fin D, MvPolynomial.X j.succ)
      (fun j : Fin D => MvPolynomial.X j.succ) i

def phiPlainEquiv (D : ℕ) (K : Type*) [CommRing K] : ScalarPoly D K ≃ₐ[K] ScalarPoly D K :=
  AlgEquiv.ofAlgHom (phiPlain D K) (phiPlainInv D K)
    (by
      apply MvPolynomial.algHom_ext; intro i
      refine Fin.cases ?_ ?_ i
      · simp [phiPlain, phiPlainInv]
      · intro j; simp [phiPlain, phiPlainInv])
    (by
      apply MvPolynomial.algHom_ext; intro i
      refine Fin.cases ?_ ?_ i
      · simp [phiPlain, phiPlainInv]
      · intro j; simp [phiPlain, phiPlainInv])

private theorem phiSigned_eq_conj_phiPlain (D : ℕ) (K : Type*) [CommRing K] (P : ScalarPoly D K) :
    phiSigned D K P = signMap D K (phiPlain D K (signMap D K P)) := by
  have hhom : phiSigned D K = (signMap D K).comp ((phiPlain D K).comp (signMap D K)) := by
    apply MvPolynomial.algHom_ext; intro i
    refine Fin.cases ?_ ?_ i
    · simp [phiSigned, signMap, phiPlain]
    · intro j
      simp only [AlgHom.comp_apply, phiSigned, signMap, phiPlain, MvPolynomial.aeval_X,
        Fin.cases_succ, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      rw [← mul_assoc, ← map_mul, ← pow_add, ← two_mul, pow_mul]
      simp
  exact AlgHom.congr_fun hhom P

private theorem phiSigned_coeff_eq {D : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (D + 1) →₀ ℕ) :
    (phiSigned D K (MvPolynomial.monomial e (1 : K))).coeff e' =
      expSign K e' * (phiPlain D K (MvPolynomial.monomial e (1 : K))).coeff e' * expSign K e := by
  rw [phiSigned_eq_conj_phiPlain, signMap_monomial]
  have hsm : MvPolynomial.monomial e (expSign K e) =
      expSign K e • MvPolynomial.monomial e (1 : K) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
  set Q := phiPlain D K (MvPolynomial.monomial e (1 : K))
  have hQ : (signMap D K Q).coeff e' = expSign K e' * Q.coeff e' := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    have hterm (d : Fin (D + 1) →₀ ℕ) :
        (signMap D K (MvPolynomial.monomial d (Q.coeff d))).coeff e' =
          if d = e' then expSign K e' * Q.coeff e' else 0 := by
      have hm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, signMap_monomial, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        smul_eq_mul]
      split_ifs with hd
      · subst hd; ring
      · simp
    simp_rw [hterm]
    by_cases hmem : e' ∈ Q.support
    · rw [Finset.sum_eq_single e']
      · simp
      · intro b _ hbe; simp [hbe]
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]
      · intro b hb; have hbe : b ≠ e' := fun h => hmem (h ▸ hb); simp [hbe]
  rw [hQ]; ring

/-! ### 2. Euler-Block Matrix & Exact Scalar Bridge -/

/-- Exact `(s, k)` Euler-block matrix of `originContact (d + 1) m K`. -/
def blockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    Matrix (blockTargExp (d + 1) m J s k) (blockDomExp (d + 1) J s k) K :=
  fun e' e =>
    jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
      e'.1 (jetIdx e'.1 + k - J)

/-- Pure scalar matrix of `phiPlain (d + 1) K` on `(blockTargExp, blockDomExp)`. -/
def phiBlockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    Matrix (blockTargExp (d + 1) m J s k) (blockDomExp (d + 1) J s k) K :=
  fun e' e => (phiPlain (d + 1) K (MvPolynomial.monomial e.1 (1 : K))).coeff e'.1

private theorem blockMat_entry_eq {d m J s k : ℕ} (K : Type*) [Field K]
    (e' : blockTargExp (d + 1) m J s k) (e : blockDomExp (d + 1) J s k) :
    blockMat d m J s k K e' e = expSign K e'.1 * phiBlockMat d m J s k K e' e * expSign K e.1 := by
  unfold blockMat phiBlockMat
  rw [← phiSigned_coeff_eq]
  obtain ⟨_, hlo_e, _⟩ := mem_blockDomExp.mp e.2
  obtain ⟨_, hlo_e', hm_e'⟩ := mem_blockTargExp.mp e'.2
  let u := jetIdx e.1 + k - J
  let u' := jetIdx e'.1 + k - J
  have hlt : u' + (d + 1 + 1) * e'.1 0 < m := by dsimp only [u']; omega
  rw [originContact_apply, jetCoeff_truncContact, ite_eq_left hlt]
  have heval :
      (phiSigned (d + 1) K (MvPolynomial.monomial e.1 (1 : K))).coeff e'.1 =
        ((backShiftMap (d + 1) K (jetMon K e.1 u)).coeff e'.1).eval 1 := by
    rw [← evalT1_jetMon (K := K) e.1 u, ← evalT1_comp_backShiftMap, evalT1_coeff]
  rw [heval]
  set p : Polynomial K := (backShiftMap (d + 1) K (jetMon K e.1 u)).coeff e'.1
  have hsupp : ∀ v ∈ p.support, v = u' := by
    intro v hv
    have hnz : jetCoeff (backShiftMap (d + 1) K (jetMon K e.1 u)) e'.1 v ≠ 0 :=
      Polynomial.mem_support_iff.mp hv
    obtain ⟨_, heul, _⟩ := backShift_tail_le e.1 u e'.1 v hnz
    dsimp only [u, u'] at heul ⊢
    omega
  have hp_eq : p = Polynomial.monomial u' (p.coeff u') := by
    conv_lhs => rw [p.as_sum_support]
    by_cases hmem : u' ∈ p.support
    · rw [Finset.sum_eq_single u']
      · intro v hv hne; exact absurd (hsupp v hv) hne
      · intro h; exact absurd hmem h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hmem, map_zero]
      · intro v hv; exact absurd (hsupp v hv) (fun h => hmem (h ▸ hv))
  conv_rhs => rw [hp_eq, Polynomial.eval_monomial, one_pow, mul_one]
  rfl

/-- Helper: reindexing a matrix by row and column equivalences preserves rank. -/
theorem matrix_rank_submatrix_equiv {α α' β β' : Type*}
    [Fintype α] [Fintype α'] [Fintype β] [Fintype β']
    [DecidableEq α] [DecidableEq α'] [DecidableEq β] [DecidableEq β']
    {K : Type*} [Field K] (eR : α' ≃ α) (eC : β' ≃ β) (M : Matrix α β K) :
    (M.submatrix eR eC).rank = M.rank := by
  let PL : Matrix α' α K := Matrix.of fun i j => if eR i = j then 1 else 0
  let PR : Matrix β β' K := Matrix.of fun i j => if i = eC j then 1 else 0
  have h1 : M.submatrix eR eC = PL * M * PR := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, PL, PR, Matrix.of_apply]
    rw [Finset.sum_eq_single (eC j)]
    · rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (eR i)]
      · rw [ite_eq_left rfl, one_mul]
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  let QL : Matrix α α' K := Matrix.of fun i j => if eR.symm i = j then 1 else 0
  let QR : Matrix β' β K := Matrix.of fun i j => if i = eC.symm j then 1 else 0
  have h2 : M = QL * M.submatrix eR eC * QR := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, QL, QR, Matrix.of_apply]
    rw [Finset.sum_eq_single (eC.symm j)]
    · rw [ite_eq_left rfl, mul_one, Finset.sum_eq_single (eR.symm i)]
      · rw [ite_eq_left rfl, one_mul, eR.apply_symm_apply, eC.apply_symm_apply]
      · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; rw [ite_eq_right hk, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  apply le_antisymm
  · rw [h1]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- Helper: multiplying rows and columns of a matrix by nonzero scalars preserves rank. -/
theorem matrix_rank_diag_scale {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {K : Type*} [Field K]
    (M : Matrix α β K) (r : α → K) (c : β → K)
    (hr : ∀ a, r a ≠ 0) (hc : ∀ b, c b ≠ 0) :
    (Matrix.of fun a b => r a * M a b * c b).rank = M.rank := by
  let N : Matrix α β K := Matrix.of fun a b => r a * M a b * c b
  have hN : N = Matrix.diagonal r * M * Matrix.diagonal c := by
    ext a b
    simp [N, Matrix.mul_apply, Matrix.diagonal_apply]
  have hle1 : N.rank ≤ M.rank := by
    rw [hN]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hM : M = Matrix.diagonal (fun a => (r a)⁻¹) * N * Matrix.diagonal (fun b => (c b)⁻¹) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_ite, mul_zero, Finset.sum_ite_eq', N, Matrix.of_apply]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (hr a), one_mul, mul_assoc,
      mul_inv_cancel₀ (hc b), mul_one]
  have hle2 : M.rank ≤ N.rank := by
    conv_lhs => rw [hM]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

private theorem expSign_ne_zero {D : ℕ} (K : Type*) [Field K] (e : Fin (D + 1) →₀ ℕ) :
    expSign K e ≠ 0 := by
  intro h0
  have h1 := expSign_mul_self K e
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem blockMat_rank_eq_phiBlockMat (d m J s k : ℕ) (K : Type*) [Field K] :
    (blockMat d m J s k K).rank = (phiBlockMat d m J s k K).rank := by
  have heq : blockMat d m J s k K =
      Matrix.of fun e' e => expSign K e'.1 * phiBlockMat d m J s k K e' e * expSign K e.1 := by
    ext e' e; exact blockMat_entry_eq K e' e
  rw [heq]
  exact matrix_rank_diag_scale (phiBlockMat d m J s k K)
    (fun e' => expSign K e'.1) (fun e => expSign K e.1)
    (fun e' => expSign_ne_zero K e'.1) (fun e => expSign_ne_zero K e.1)

/-! ### 3. Matrix Representation of Linear Maps on Homogeneous `ScalarPoly` Spaces -/

/-- Support of `f (monomial e 1)` for a homogeneous degree-1 variable substitution. -/
theorem homog_support_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → grade e' = 1)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    grade e' = grade e := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → grade d = a) →
      (∀ d, Q.coeff d ≠ 0 → grade d = b) →
      ∀ d, (P * Q).coeff d ≠ 0 → grade d = a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    have hx1 : P.coeff x1 ≠ 0 := left_ne_zero_of_mul hxne
    have hx2 : Q.coeff x2 ≠ 0 := right_ne_zero_of_mul hxne
    rw [← (Finset.mem_antidiagonal.mp hxmem), grade_add, hP x1 hx1, hQ x2 hx2]
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → grade d = n := by
    intro i n
    induction n with
    | zero =>
      intro d hd
      rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; exact grade_zero
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      exact hmul _ _ n 1 ih (hvar i) d hd
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 → grade d = ∑ i ∈ S, e i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [grade_zero]
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (e a) (∑ i ∈ S, e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

/-- Support jetIdx monotonicity when every `f (X i)` only uses variables `j` with `i ≤ j` (up)
or `j ≤ i` (down). -/
theorem jetIdx_mono_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → i.val ≤ jetIdx e')
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    jetIdx e ≤ jetIdx e' := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → a ≤ jetIdx d) →
      (∀ d, Q.coeff d ≠ 0 → b ≤ jetIdx d) →
      ∀ d, (P * Q).coeff d ≠ 0 → a + b ≤ jetIdx d := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), jetIdx_add]
    exact Nat.add_le_add (hP x1 (left_ne_zero_of_mul hxne)) (hQ x2 (right_ne_zero_of_mul hxne))
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → i.val * n ≤ jetIdx d := by
    intro i n
    induction n with
    | zero => intro d _; simp
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      have h := hmul _ _ (i.val * n) i.val ih (hvar i) d hd
      rw [Nat.mul_succ]; exact h
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 →
        ∑ i ∈ S, i.val * e i ≤ jetIdx d := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro d _; simp
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (a.val * e a) (∑ i ∈ S, i.val * e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

theorem jetIdx_anti_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hvar : ∀ (i : Fin (D + 1)) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i)).coeff e' ≠ 0 → jetIdx e' ≤ i.val)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    jetIdx e' ≤ jetIdx e := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → jetIdx d ≤ a) →
      (∀ d, Q.coeff d ≠ 0 → jetIdx d ≤ b) →
      ∀ d, (P * Q).coeff d ≠ 0 → jetIdx d ≤ a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), jetIdx_add]
    exact Nat.add_le_add (hP x1 (left_ne_zero_of_mul hxne)) (hQ x2 (right_ne_zero_of_mul hxne))
  have hpow : ∀ (i : Fin (D + 1)) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X i) ^ n).coeff d ≠ 0 → jetIdx d ≤ i.val * n := by
    intro i n
    induction n with
    | zero =>
      intro d hd
      rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [jetIdx_zero]
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd
      rw [pow_succ] at hd
      have h := hmul _ _ (i.val * n) i.val ih (hvar i) d hd
      rw [Nat.mul_succ]; exact h
  have hprod : ∀ (S : Finset (Fin (D + 1))) (d : Fin (D + 1) →₀ ℕ),
      (∏ i ∈ S, f (MvPolynomial.X i) ^ e i).coeff d ≠ 0 →
        jetIdx d ≤ ∑ i ∈ S, i.val * e i := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd
      rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h0
      · subst h0; simp [jetIdx_zero]
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd
      rw [Finset.prod_insert ha] at hd
      rw [Finset.sum_insert ha]
      exact hmul _ _ (a.val * e a) (∑ i ∈ S, i.val * e i) (hpow a (e a)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) = ∏ i : Fin (D + 1), f (MvPolynomial.X i) ^ e i := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp)]
    refine Finset.prod_congr rfl fun i _ => map_pow f (MvPolynomial.X i) (e i)
  rw [hm] at hne
  exact hprod Finset.univ e' hne

theorem e0_eq_of_vars {D : ℕ} {K : Type*} [CommRing K]
    (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (h0 : f (MvPolynomial.X 0) = MvPolynomial.X 0)
    (hs : ∀ (j : Fin D) (e' : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X j.succ)).coeff e' ≠ 0 → e' 0 = 0)
    (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (f (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0) :
    e' 0 = e 0 := by
  have hmul : ∀ (P Q : ScalarPoly D K) (a b : ℕ),
      (∀ d, P.coeff d ≠ 0 → d 0 = a) →
      (∀ d, Q.coeff d ≠ 0 → d 0 = b) →
      ∀ d, (P * Q).coeff d ≠ 0 → d 0 = a + b := by
    intro P Q a b hP hQ d hd
    rw [MvPolynomial.coeff_mul] at hd
    have hex : ∃ x ∈ Finset.antidiagonal d, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hd (Finset.sum_eq_zero fun x hx => h x hx)
    obtain ⟨⟨x1, x2⟩, hxmem, hxne⟩ := hex
    rw [← (Finset.mem_antidiagonal.mp hxmem), Finsupp.coe_add, Pi.add_apply,
      hP x1 (left_ne_zero_of_mul hxne), hQ x2 (right_ne_zero_of_mul hxne)]
  have hpow_s : ∀ (j : Fin D) (n : ℕ) (d : Fin (D + 1) →₀ ℕ),
      (f (MvPolynomial.X j.succ) ^ n).coeff d ≠ 0 → d 0 = 0 := by
    intro j n
    induction n with
    | zero =>
      intro d hd; rw [pow_zero, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h; · subst h; simp
      · exact absurd rfl hd
    | succ n ih =>
      intro d hd; rw [pow_succ] at hd
      exact hmul _ _ 0 0 ih (hs j) d hd
  have hprod_s : ∀ (S : Finset (Fin D)) (d : Fin (D + 1) →₀ ℕ),
      (∏ j ∈ S, f (MvPolynomial.X j.succ) ^ e j.succ).coeff d ≠ 0 → d 0 = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro d hd; rw [Finset.prod_empty, MvPolynomial.coeff_one] at hd
      split_ifs at hd with h; · subst h; simp
      · exact absurd rfl hd
    | insert a S ha ih =>
      intro d hd; rw [Finset.prod_insert ha] at hd
      exact hmul _ _ 0 0 (hpow_s a (e a.succ)) ih d hd
  have hm : f (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.X 0 ^ e 0 * ∏ j : Fin D, f (MvPolynomial.X j.succ) ^ e j.succ := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, map_pow, h0]
    congr 1
    refine Finset.prod_congr rfl fun j _ => map_pow f (MvPolynomial.X j.succ) (e j.succ)
  rw [hm] at hne
  have hx0 : ∀ d, ((MvPolynomial.X (R := K) (0 : Fin (D + 1))) ^ e 0).coeff d ≠ 0 → d 0 = e 0 := by
    intro d hd
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hd
    split_ifs at hd with h
    · rw [← h, Finsupp.single_eq_same]
    · exact absurd rfl hd
  have h := hmul _ _ (e 0) 0 hx0 (hprod_s Finset.univ) e' hne
  omega

/-- Finite set of all exponents `Fin (D + 1) →₀ ℕ` with `grade e = s`. -/
def homogExp (D s : ℕ) : Finset (Fin (D + 1) →₀ ℕ) :=
  (boxExpFinset D s (D * s)).filter fun e => grade e = s

theorem mem_homogExp {D s : ℕ} {e : Fin (D + 1) →₀ ℕ} :
    e ∈ homogExp D s ↔ grade e = s := by
  unfold homogExp
  rw [Finset.mem_filter, mem_boxExpFinset_iff]
  constructor
  · exact fun h => h.2
  · intro hs
    refine ⟨⟨hs.le, ?_⟩, hs⟩
    rw [← hs]; exact jetIdx_le_mul_grade e

/-- Submatrix of an `AlgHom` `f` on arbitrary row/column exponent sets `R, C`. -/
def algMat {D : ℕ} {K : Type*} [CommRing K] (f : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (R C : Finset (Fin (D + 1) →₀ ℕ)) : Matrix R C K :=
  fun r c => (f (MvPolynomial.monomial c.1 (1 : K))).coeff r.1

/-- Matrix multiplication matches composition of grade-preserving `AlgHom`s on `homogExp D s`. -/
theorem algMat_comp_homog {D s : ℕ} {K : Type*} [CommRing K]
    (f g : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (hg : ∀ e e', (g (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (R C : Finset (Fin (D + 1) →₀ ℕ))
    (hC : ∀ c ∈ C, grade c = s) :
    algMat (f.comp g) R C = algMat f R (homogExp D s) * algMat g (homogExp D s) C := by
  ext r c
  rw [Matrix.mul_apply]
  unfold algMat
  change (f (g (MvPolynomial.monomial c.1 (1 : K)))).coeff r.1 = _
  set Q := g (MvPolynomial.monomial c.1 (1 : K))
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hsub : Q.support ⊆ homogExp D s := by
    intro d hd
    rw [mem_homogExp, hg c.1 d (MvPolynomial.mem_support_iff.mp hd), hC c.1 c.2]
  have hsum :
      (∑ d ∈ Q.support, (f (MvPolynomial.monomial d (Q.coeff d))).coeff r.1) =
      ∑ d ∈ homogExp D s, (f (MvPolynomial.monomial d (1 : K))).coeff r.1 * Q.coeff d := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have hm : MvPolynomial.monomial d (Q.coeff d) = Q.coeff d • MvPolynomial.monomial d 1 := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]
    · intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, mul_zero]
  rw [hsum]
  exact (Finset.sum_coe_sort (homogExp D s)
    (fun d => (f (MvPolynomial.monomial d (1 : K))).coeff r.1 * Q.coeff d)).symm

/-- Submatrix conjugation preserves rank when `L, L⁻¹` preserve `R^c` and `Rmap, Rmap⁻¹` preserve `C`. -/
theorem algMat_rank_eq_of_conj {D s : ℕ} {K : Type*} [Field K]
    (L LInv F Rmap RmapInv : ScalarPoly D K →ₐ[K] ScalarPoly D K)
    (R C : Finset (Fin (D + 1) →₀ ℕ))
    (hR : R ⊆ homogExp D s) (hC : C ⊆ homogExp D s)
    (hLInv_id : LInv.comp L = AlgHom.id K _)
    (hR_id : Rmap.comp RmapInv = AlgHom.id K _)
    (hLg : ∀ e e', (L (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hFg : ∀ e e', (F (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hRg : ∀ e e', (Rmap (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hRIg : ∀ e e', (RmapInv (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → grade e' = grade e)
    (hL_ker : ∀ d ∈ homogExp D s, d ∉ R → ∀ r ∈ R, (L (MvPolynomial.monomial d 1)).coeff r = 0)
    (hLI_ker : ∀ d ∈ homogExp D s, d ∉ R → ∀ r ∈ R, (LInv (MvPolynomial.monomial d 1)).coeff r = 0)
    (hR_pres : ∀ c ∈ C, ∀ d, (Rmap (MvPolynomial.monomial c 1)).coeff d ≠ 0 → d ∈ C)
    (hRI_pres : ∀ c ∈ C, ∀ d, (RmapInv (MvPolynomial.monomial c 1)).coeff d ≠ 0 → d ∈ C) :
    (algMat (L.comp (F.comp Rmap)) R C).rank = (algMat F R C).rank := by
  have hC_s : ∀ c ∈ C, grade c = s := fun c hc => mem_homogExp.mp (hC hc)
  have hR_s : ∀ r ∈ R, grade r = s := fun r hr => mem_homogExp.mp (hR hr)
  have hH_s : ∀ d ∈ homogExp D s, grade d = s := fun d hd => mem_homogExp.mp hd
  have hFRg : ∀ e e', ((F.comp Rmap) (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e := by
    intro e e' hne
    have hcomp := algMat_comp_homog F Rmap hRg {e'} {e} (fun c hc => by simp at hc; subst hc; rfl)
    have hent : algMat (F.comp Rmap) {e'} {e} ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ =
        (algMat F {e'} (homogExp D (grade e)) * algMat Rmap (homogExp D (grade e)) {e})
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ := by
      rw [hcomp]
    rw [Matrix.mul_apply] at hent
    change ((F.comp Rmap) (MvPolynomial.monomial e 1)).coeff e' = _ at hent
    rw [hent] at hne
    have hex : ∃ d : homogExp D (grade e),
        algMat F {e'} (homogExp D (grade e)) ⟨e', Finset.mem_singleton_self _⟩ d *
          algMat Rmap (homogExp D (grade e)) {e} d ⟨e, Finset.mem_singleton_self _⟩ ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun d _ => h d)
    obtain ⟨d, hd⟩ := hex
    have h1 := hFg d.1 e' (left_ne_zero_of_mul hd)
    rw [h1, mem_homogExp.mp d.2]
  have hmul_L : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K)
      (hGg : ∀ e e', (G (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e),
      algMat (L.comp G) R C = algMat L R R * algMat G R C := by
    intro G hGg
    rw [algMat_comp_homog L G hGg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (L (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort R
      (fun d => (L (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hR fun d hd hdR => ?_
    rw [hL_ker d hd hdR r.1 r.2, zero_mul]
  have hmul_LI : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K)
      (hGg : ∀ e e', (G (MvPolynomial.monomial e 1)).coeff e' ≠ 0 → grade e' = grade e),
      algMat (LInv.comp G) R C = algMat LInv R R * algMat G R C := by
    intro G hGg
    rw [algMat_comp_homog LInv G hGg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (LInv (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort R
      (fun d => (LInv (MvPolynomial.monomial d 1)).coeff r.1 * (G (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hR fun d hd hdR => ?_
    rw [hLI_ker d hd hdR r.1 r.2, zero_mul]
  have hmul_R : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K),
      algMat (G.comp Rmap) R C = algMat G R C * algMat Rmap C C := by
    intro G
    rw [algMat_comp_homog G Rmap hRg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (Rmap (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort C
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (Rmap (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hC fun d _ hdC => ?_
    have h0 : (Rmap (MvPolynomial.monomial c.1 1)).coeff d = 0 := by
      by_contra hnz; exact hdC (hR_pres c.1 c.2 d hnz)
    rw [h0, mul_zero]
  have hmul_RI : ∀ (G : ScalarPoly D K →ₐ[K] ScalarPoly D K),
      algMat (G.comp RmapInv) R C = algMat G R C * algMat RmapInv C C := by
    intro G
    rw [algMat_comp_homog G RmapInv hRIg R C hC_s]
    ext r c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    dsimp only [algMat]
    rw [Finset.sum_coe_sort (homogExp D s)
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (RmapInv (MvPolynomial.monomial c.1 1)).coeff d)]
    rw [Finset.sum_coe_sort C
      (fun d => (G (MvPolynomial.monomial d 1)).coeff r.1 * (RmapInv (MvPolynomial.monomial c.1 1)).coeff d)]
    symm
    refine Finset.sum_subset hC fun d _ hdC => ?_
    have h0 : (RmapInv (MvPolynomial.monomial c.1 1)).coeff d = 0 := by
      by_contra hnz; exact hdC (hRI_pres c.1 c.2 d hnz)
    rw [h0, mul_zero]
  have h1 : algMat (L.comp (F.comp Rmap)) R C =
      algMat L R R * algMat F R C * algMat Rmap C C := by
    rw [hmul_L (F.comp Rmap) hFRg, hmul_R F, Matrix.mul_assoc]
  have h2 : algMat F R C =
      algMat LInv R R * algMat (L.comp (F.comp Rmap)) R C * algMat RmapInv C C := by
    have hFLg : ∀ e e', ((L.comp (F.comp Rmap)) (MvPolynomial.monomial e 1)).coeff e' ≠ 0 →
        grade e' = grade e := by
      intro e e' hne
      have hcomp := algMat_comp_homog L (F.comp Rmap) hFRg {e'} {e}
        (fun c hc => by simp at hc; subst hc; rfl)
      have hent : algMat (L.comp (F.comp Rmap)) {e'} {e}
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ =
        (algMat L {e'} (homogExp D (grade e)) * algMat (F.comp Rmap) (homogExp D (grade e)) {e})
          ⟨e', Finset.mem_singleton_self _⟩ ⟨e, Finset.mem_singleton_self _⟩ := by rw [hcomp]
      rw [Matrix.mul_apply] at hent
      change ((L.comp (F.comp Rmap)) (MvPolynomial.monomial e 1)).coeff e' = _ at hent
      rw [hent] at hne
      have hex : ∃ d : homogExp D (grade e),
          algMat L {e'} (homogExp D (grade e)) ⟨e', Finset.mem_singleton_self _⟩ d *
            algMat (F.comp Rmap) (homogExp D (grade e)) {e} d ⟨e, Finset.mem_singleton_self _⟩ ≠ 0 := by
        by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun d _ => h d)
      obtain ⟨d, hd⟩ := hex
      rw [hLg d.1 e' (left_ne_zero_of_mul hd), mem_homogExp.mp d.2]
    have hcomp_eq : (LInv.comp (L.comp (F.comp Rmap))).comp RmapInv = F := by
      rw [← AlgHom.comp_assoc, hLInv_id, AlgHom.id_comp, AlgHom.comp_assoc, hR_id, AlgHom.comp_id]
    rw [← hmul_LI (L.comp (F.comp Rmap)) hFLg, ← hmul_RI (LInv.comp (L.comp (F.comp Rmap))),
      hcomp_eq]
  apply le_antisymm
  · rw [h1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · conv_lhs => rw [h2]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end

end ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
