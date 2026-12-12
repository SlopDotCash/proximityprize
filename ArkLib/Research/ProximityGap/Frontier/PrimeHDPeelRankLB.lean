/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/PeelRankLB.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelCyclic

/-!
# A uniform lower bound on local contact rank from the dual Pascal matrix
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open scoped BigOperators

noncomputable section

/-! ### 5. Theorem 2.2 + `PeelCore`: Jacobi Nullity & `Omega_cyc` on Region III -/

/-- Left cyclic automorphism `A_cyc`: `X_0 ↦ X_0`, `X_{j+1} ↦ ∑_{r ≤ j} X_{r+1}`. -/
def mapACyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) => ∑ r : Fin (d + 1), if r.val ≤ j.val then MvPolynomial.X r.succ else 0)
      i

/-- Inverse `A_cyc⁻¹`: `X_0 ↦ X_0`, `X_1 ↦ X_1`, `X_{r+2} ↦ X_{r+2} - X_{r+1}`. -/
def mapACycInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) =>
        Fin.cases (MvPolynomial.X (0 : Fin (d + 1)).succ)
          (fun r : Fin d => MvPolynomial.X r.succ.succ - MvPolynomial.X r.castSucc.succ) j)
      i

/-- Sign flip on variable `0`: `X_0 ↦ -X_0`, `X_{j+1} ↦ X_{j+1}`. -/
def flip0 (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (-MvPolynomial.X 0) (fun j : Fin (d + 1) => MvPolynomial.X j.succ) i

/-- Dual Kronecker-Pascal conjugation `Omega_cyc = flip0 ∘ A_cyc⁻¹ ∘ Phi_D⁻¹ ∘ B ∘ flip0`. -/
def omegaCyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (flip0 d K).comp ((mapACycInv d K).comp ((phiPlainInv (d + 1) K).comp ((mapB d K).comp (flip0 d K))))

private theorem flip0_comp_flip0 (d : ℕ) (K : Type*) [CommRing K] :
    (flip0 d K).comp (flip0 d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flip0]
  · simp [flip0]

private theorem mapACycInv_sum_prefix (d : ℕ) (K : Type*) [CommRing K] (j : Fin (d + 1)) :
    (∑ r : Fin (d + 1), if r.val ≤ j.val then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
      MvPolynomial.X j.succ := by
  have hup : ∀ (k : ℕ) (hk : k < d + 1),
      (∑ r : Fin (d + 1), if r.val ≤ k then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
        MvPolynomial.X (⟨k, hk⟩ : Fin (d + 1)).succ := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp only [Fin.val_zero, le_rfl, ite_true, mapACycInv, MvPolynomial.aeval_X,
          Fin.cases_succ, Fin.cases_zero]
        rfl
      · intro r _ hne
        have hgt : ¬ r.val ≤ 0 := by have hnv : r.val ≠ 0 := fun h => hne (Fin.ext h); omega
        rw [ite_eq_right hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk
      let idx : Fin (d + 1) := ⟨k + 1, hk⟩
      let idx' : Fin d := ⟨k, by omega⟩
      have hidx_eq : idx = idx'.succ := Fin.ext rfl
      have hsplit :
          (∑ r : Fin (d + 1), if r.val ≤ k + 1 then mapACycInv d K (MvPolynomial.X r.succ) else 0) =
          mapACycInv d K (MvPolynomial.X idx.succ) +
            ∑ r : Fin (d + 1), if r.val ≤ k then mapACycInv d K (MvPolynomial.X r.succ) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx), ite_eq_left (by simp [idx])]
        congr 1; symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have h0 : ¬ idx.val ≤ k := by simp [idx]
        rw [ite_eq_right h0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.val ≠ k + 1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hle : r.val ≤ k
        · rw [ite_eq_left hle, ite_eq_left (by omega)]
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
      rw [hsplit, ih (by omega), hidx_eq]
      simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ]
      have hca : idx'.castSucc.succ = (⟨k, by omega⟩ : Fin (d + 1)).succ := Fin.ext rfl
      have hsu : idx'.succ.succ = (⟨k + 1, hk⟩ : Fin (d + 1)).succ := Fin.ext rfl
      rw [hca, hsu, sub_add_cancel]
  simpa only [Fin.eta] using hup j.val j.isLt

private theorem mapACyc_comp_mapACycInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapACyc d K).comp (mapACycInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mapACyc, mapACycInv]
  · refine Fin.cases ?_ (fun r => ?_) j
    · simp only [AlgHom.comp_apply, mapACycInv, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.cases_zero, AlgHom.id_apply]
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp
      · intro x _ hne
        have hgt : ¬ x.val ≤ (0 : Fin (d + 1)).val := by
          have hnv : x.val ≠ 0 := fun h => hne (Fin.ext h); simp; omega
        rw [ite_eq_right hgt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [AlgHom.comp_apply, mapACycInv, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ,
        map_sub, AlgHom.id_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r.succ]
      · rw [ite_eq_left le_rfl, ite_eq_right (by simp), sub_zero]
      · intro x _ hne
        have hnv : x.val ≠ r.val + 1 := fun h => hne (Fin.ext h)
        by_cases hle : x.val ≤ r.val
        · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega), sub_self]
        · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem mapACycInv_comp_mapACyc (d : ℕ) (K : Type*) [CommRing K] :
    (mapACycInv d K).comp (mapACyc d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mapACyc, mapACycInv]
  · simp only [AlgHom.comp_apply, mapACyc, MvPolynomial.aeval_X, Fin.cases_succ, map_sum,
      AlgHom.id_apply]
    have hterm (r : Fin (d + 1)) :
        mapACycInv d K (if r.val ≤ j.val then MvPolynomial.X r.succ else 0) =
          if r.val ≤ j.val then mapACycInv d K (MvPolynomial.X r.succ) else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    exact mapACycInv_sum_prefix d K j

private theorem mapACycInv_sum_all (d : ℕ) (K : Type*) [CommRing K] :
    (∑ r : Fin (d + 1), mapACycInv d K (MvPolynomial.X r.succ)) =
      MvPolynomial.X (Fin.last (d + 1)) := by
  have h := mapACycInv_sum_prefix d K (Fin.last d)
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : r.val ≤ (Fin.last d : Fin (d + 1)).val := by simp; omega
  rw [ite_eq_left hle]

private theorem omegaCyc_X_zero (d : ℕ) (K : Type*) [CommRing K] :
    omegaCyc d K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X (Fin.last (d + 1)) := by
  unfold omegaCyc
  have h1 : flip0 d K (MvPolynomial.X 0) = -MvPolynomial.X 0 := by simp [flip0]
  have h2 : mapB d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapB]
  have h3 : phiPlainInv (d + 1) K (MvPolynomial.X 0) =
      MvPolynomial.X 0 - ∑ r : Fin (d + 1), MvPolynomial.X r.succ := by simp [phiPlainInv]
  have h4 : mapACycInv d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapACycInv]
  simp only [AlgHom.comp_apply]
  rw [h1, map_neg, h2, map_neg, h3, map_neg, map_sub, h4, map_sum, mapACycInv_sum_all,
    map_neg, map_sub, h1]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  have h5 : flip0 d K (MvPolynomial.X (Fin.last d : Fin (d + 1)).succ) =
      MvPolynomial.X (Fin.last d : Fin (d + 1)).succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [h5]
  ring

private theorem omegaCyc_X_one (d : ℕ) (K : Type*) [CommRing K] :
    omegaCyc d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = MvPolynomial.X (Fin.last (d + 1)) := by
  unfold omegaCyc
  simp only [AlgHom.comp_apply]
  have h1 : flip0 d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = MvPolynomial.X (0 : Fin (d + 1)).succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  have h2 : mapB d K (MvPolynomial.X (0 : Fin (d + 1)).succ) = ∑ r : Fin (d + 1), MvPolynomial.X r.succ := by
    simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, Fin.val_zero, Nat.zero_le, ite_true]
  have hp (r : Fin (d + 1)) : phiPlainInv (d + 1) K (MvPolynomial.X r.succ) = MvPolynomial.X r.succ := by
    simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [h1, h2, map_sum]
  simp_rw [hp]
  rw [map_sum, mapACycInv_sum_all]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]

private theorem omegaCyc_X_high (d : ℕ) (K : Type*) [CommRing K] (r : Fin d) :
    omegaCyc d K (MvPolynomial.X r.succ.succ) =
      MvPolynomial.X (Fin.last (d + 1)) - MvPolynomial.X r.castSucc.succ := by
  unfold omegaCyc
  simp only [AlgHom.comp_apply]
  have h1 : flip0 d K (MvPolynomial.X r.succ.succ) = MvPolynomial.X r.succ.succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  have h2 : mapB d K (MvPolynomial.X r.succ.succ) =
      ∑ x : Fin (d + 1), if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0 := by
    simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ]
  have hp (x : Fin (d + 1)) :
      phiPlainInv (d + 1) K (if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0) =
        if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0 := by
    split_ifs <;> simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ, map_zero]
  have ha (x : Fin (d + 1)) :
      mapACycInv d K (if r.succ.val ≤ x.val then MvPolynomial.X x.succ else 0) =
        if r.succ.val ≤ x.val then mapACycInv d K (MvPolynomial.X x.succ) else 0 := by
    split_ifs <;> simp
  rw [h1, h2, map_sum]
  simp_rw [hp]
  rw [map_sum]
  simp_rw [ha]
  have hdiff :
      (∑ x : Fin (d + 1), if r.succ.val ≤ x.val then mapACycInv d K (MvPolynomial.X x.succ) else 0) =
      (∑ x : Fin (d + 1), mapACycInv d K (MvPolynomial.X x.succ)) -
        (∑ x : Fin (d + 1), if x.val ≤ r.castSucc.val then mapACycInv d K (MvPolynomial.X x.succ) else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : r.val + 1 ≤ x.val
    · rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega), add_zero]
    · rw [ite_eq_right (by simp; omega), ite_eq_left (by simp; omega), zero_add]
  rw [hdiff, mapACycInv_sum_all, mapACycInv_sum_prefix, map_sub]
  have hlast_ne : (Fin.last (d + 1) : Fin (d + 2)) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast_ne]
  simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]

/-- Exact binomial expansion of `X_D^a * ∏_{j : Fin D} (X_D + c_j * X_j)^{v_j}`! -/
private theorem coeff_prod_binomial_last {D : ℕ} {K : Type*} [CommRing K]
    (c : Fin D → K) (v : Fin D → ℕ) (a : ℕ) (e : Fin (D + 1) →₀ ℕ)
    (hgr : grade e = a + ∑ j : Fin D, v j) :
    (MvPolynomial.X (Fin.last D) ^ a *
      ∏ j : Fin D, (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j).coeff e =
      ∏ j : Fin D, (c j) ^ (e j.castSucc) * ((v j).choose (e j.castSucc) : K) := by
  classical
  let Tbox : Finset (Fin D → ℕ) :=
    Fintype.piFinset fun j : Fin D => Finset.range (v j + 1)
  let expT (t : Fin D → ℕ) : Fin (D + 1) →₀ ℕ :=
    Finsupp.single (Fin.last D) a +
    ∑ j : Fin D, (Finsupp.single (Fin.last D) (v j - t j) + Finsupp.single j.castSucc (t j))
  let coeffT (t : Fin D → ℕ) : K :=
    ∏ j : Fin D, (c j) ^ (t j) * ((v j).choose (t j) : K)
  have hexp :
      MvPolynomial.X (Fin.last D) ^ a *
        ∏ j : Fin D, (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j =
      ∑ t ∈ Tbox, MvPolynomial.monomial (expT t) (coeffT t) := by
    have hfac (j : Fin D) :
        (MvPolynomial.X (Fin.last D) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j =
        ∑ q ∈ Finset.range (v j + 1),
          MvPolynomial.monomial
            (Finsupp.single (Fin.last D) (v j - q) + Finsupp.single j.castSucc q)
            ((c j) ^ q * ((v j).choose q : K)) := by
      rw [add_comm (MvPolynomial.X (R := K) (Fin.last D)), add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast]
      calc
        MvPolynomial.C ((c j) ^ q) * MvPolynomial.monomial (Finsupp.single j.castSucc q) 1 *
            MvPolynomial.monomial (Finsupp.single (Fin.last D) (v j - q)) 1 *
            MvPolynomial.C (((v j).choose q : ℕ) : K)
          = MvPolynomial.C ((c j) ^ q * (((v j).choose q : ℕ) : K)) *
              (MvPolynomial.monomial (Finsupp.single (Fin.last D) (v j - q)) 1 *
                MvPolynomial.monomial (Finsupp.single j.castSucc q) 1) := by
              rw [map_mul]; ring
        _ = _ := by
              rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hfac]
    rw [Finset.prod_univ_sum, MvPolynomial.X_pow_eq_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hpm : ∀ (S : Finset (Fin D)) (f1 : Fin D → (Fin (D + 1) →₀ ℕ)) (f2 : Fin D → K),
        ∏ j ∈ S, MvPolynomial.monomial (f1 j) (f2 j) =
          MvPolynomial.monomial (∑ j ∈ S, f1 j) (∏ j ∈ S, f2 j) := by
      intro S f1 f2
      induction S using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert x S hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
          MvPolynomial.monomial_mul_monomial]
    rw [hpm Finset.univ, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hsum_apply : ∀ (S : Finset (Fin D)) (g : Fin D → (Fin (D + 1) →₀ ℕ)) (i : Fin (D + 1)),
      (∑ x ∈ S, g x) i = ∑ x ∈ S, g x i := by
    intro S g i
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Finsupp.coe_add, Pi.add_apply, ih]
  have hexp_cast (t : Fin D → ℕ) (j : Fin D) : expT t j.castSucc = t j := by
    dsimp only [expT]
    rw [Finsupp.coe_add, Pi.add_apply,
      Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add, hsum_apply]
    rw [Finset.sum_eq_single j]
    · rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add, Finsupp.single_eq_same]
    · intro x _ hxj
      rw [Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne, zero_add,
        Finsupp.single_eq_of_ne (fun h => hxj (Fin.castSucc_injective D h).symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  by_cases hle : ∀ j : Fin D, e j.castSucc ≤ v j
  · let t0 : Fin D → ℕ := fun j => e j.castSucc
    have ht0_mem : t0 ∈ Tbox := Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle j))
    have ht0_eq : expT t0 = e := by
      ext i
      refine Fin.lastCases ?_ (fun j => hexp_cast t0 j) i
      dsimp only [expT, t0]
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, hsum_apply]
      have hterm (j : Fin D) :
          (Finsupp.single (Fin.last D) (v j - e j.castSucc) +
            Finsupp.single j.castSucc (e j.castSucc)) (Fin.last D) = v j - e j.castSucc := by
        rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (Fin.castSucc_lt_last j).ne', add_zero]
      simp_rw [hterm]
      have hge : grade e = (∑ j : Fin D, e j.castSucc) + e (Fin.last D) := by
        unfold grade; exact Fin.sum_univ_castSucc e
      have hsum_add : (∑ j : Fin D, (v j - e j.castSucc)) + ∑ j : Fin D, e j.castSucc =
          ∑ j : Fin D, v j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
      omega
    rw [Finset.sum_eq_single t0]
    · rw [ite_eq_left ht0_eq]
    · intro t _ htne
      rw [ite_eq_right]
      intro h
      exact htne (funext fun j => by rw [← hexp_cast t j, h])
    · intro h; exact absurd ht0_mem h
  · push Not at hle
    obtain ⟨j0, hj0⟩ := hle
    have hprod0 : (∏ j : Fin D, (c j) ^ (e j.castSucc) * ((v j).choose (e j.castSucc) : K)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
      rw [Nat.choose_eq_zero_of_lt hj0, Nat.cast_zero, mul_zero]
    rw [hprod0]
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [ite_eq_right]
    intro h
    have htj0 : t j0 ≤ v j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp ht) j0))
    have heq := hexp_cast t j0
    rw [h] at heq
    omega

/-- Exact Kronecker-Pascal matrix entry of `omegaCyc d K`! -/
private theorem omegaCyc_coeff_eq {d s : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (d + 2) →₀ ℕ) (he : grade e = s) (he' : grade e' = s) :
    (omegaCyc d K (MvPolynomial.monomial e' (1 : K))).coeff e =
      (-1 : K) ^ (∑ r : Fin d, e r.castSucc.succ) *
        ∏ j : Fin (d + 1),
          (((Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ) : Fin (d + 1) → ℕ) j).choose
            (e j.castSucc) : K) := by
  let v : Fin (d + 1) → ℕ := Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ)
  let c : Fin (d + 1) → K := Fin.cons (1 : K) (fun _ : Fin d => (-1 : K))
  have hm : omegaCyc d K (MvPolynomial.monomial e' (1 : K)) =
      MvPolynomial.X (Fin.last (d + 1)) ^ (e' (0 : Fin (d + 1)).succ) *
      ∏ j : Fin (d + 1),
        (MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c j) * MvPolynomial.X j.castSucc) ^ v j := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, Fin.prod_univ_succ,
      Fin.prod_univ_succ]
    simp_rw [map_pow, omegaCyc_X_zero, omegaCyc_X_one, omegaCyc_X_high]
    have h0 : MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c 0) * MvPolynomial.X (0 : Fin (d + 1)).castSucc =
        MvPolynomial.X (0 : Fin (d + 2)) + MvPolynomial.X (Fin.last (d + 1)) := by
      simp only [c, Fin.cons_zero, map_one, one_mul, Fin.castSucc_zero]
      ring
    have hs (r : Fin d) :
        MvPolynomial.X (Fin.last (d + 1)) + MvPolynomial.C (c r.succ) * MvPolynomial.X r.succ.castSucc =
          MvPolynomial.X (Fin.last (d + 1)) - MvPolynomial.X r.castSucc.succ := by
      simp [c, sub_eq_add_neg]
    rw [h0]
    simp_rw [hs]
    dsimp only [v]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  have hgr : grade e = e' (0 : Fin (d + 1)).succ + ∑ j : Fin (d + 1), v j := by
    rw [he, ← he']
    unfold grade
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [v, Fin.cons_zero, Fin.cons_succ]
    omega
  rw [hm, coeff_prod_binomial_last c v (e' (0 : Fin (d + 1)).succ) e hgr]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [c, Fin.cons_zero, Fin.cons_succ, one_pow, one_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

/-- Ambient Region-III `V_lo` space, `H_set`, and `Tc_set`. -/
private def vLoSet (d J s k : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e => J - k ≤ jetIdx e

private def hSet (d J s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e => J < jetIdx e

private def tcSet (d m J s k : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e' =>
    J - k ≤ jetIdx e' ∧ m + J ≤ jetIdx e' + (d + 2) * e' 0 + k

/-- **5-Line Jacobi Nullity Identity** for an invertible matrix `M` partitioned as `V = D ⊔ H = T ⊔ Tc`. -/
private theorem jacobi_nullity_rank {α : Type*} [Fintype α] [DecidableEq α] {K : Type*} [Field K]
    (M MInv : Matrix α α K) (hLM : MInv * M = 1) (hRM : M * MInv = 1)
    (D H T Tc : Finset α)
    (hDH_disj : Disjoint D H) (hDH_cov : D ∪ H = Finset.univ)
    (hTTc_disj : Disjoint T Tc) (hTTc_cov : T ∪ Tc = Finset.univ) :
    (M.submatrix (fun t : T => t.1) (fun d : D => d.1)).rank + H.card =
      T.card + (MInv.submatrix (fun h : H => h.1) (fun c : Tc => c.1)).rank := by
  let A := M.submatrix (fun t : T => t.1) (fun d : D => d.1)
  let B := MInv.submatrix (fun h : H => h.1) (fun c : Tc => c.1)
  let f : (α → K) ≃ₗ[K] (α → K) :=
    LinearEquiv.ofLinearMap M.mulVecLin MInv.mulVecLin
      (by
        apply LinearMap.ext; intro v; funext a
        change (M.mulVec (MInv.mulVec v)) a = v a
        rw [Matrix.mulVec_mulVec, hRM, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v; funext a
        change (MInv.mulVec (M.mulVec v)) a = v a
        rw [Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec])
  let KD : Submodule K (α → K) := {
    carrier := {v | ∀ h ∈ H, v h = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy h hh => by simp [hx h hh, hy h hh]
    smul_mem' := fun c _ hx h hh => by simp [hx h hh]
  }
  let KTc : Submodule K (α → K) := {
    carrier := {v | ∀ t ∈ T, v t = 0}
    zero_mem' := by simp
    add_mem' := fun hx hy t ht => by simp [hx t ht, hy t ht]
    smul_mem' := fun c _ hx t ht => by simp [hx t ht]
  }
  -- `ker A ≃ₗ[K] KD ⊓ KTc.comap f`
  let embD : (D → K) →ₗ[K] (α → K) := {
    toFun := fun x a => if ha : a ∈ D then x ⟨a, ha⟩ else 0
    map_add' := fun x y => by funext a; dsimp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c x => by funext a; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  }
  let embTc : (Tc → K) →ₗ[K] (α → K) := {
    toFun := fun y a => if ha : a ∈ Tc then y ⟨a, ha⟩ else 0
    map_add' := fun x y => by funext a; dsimp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun c x => by funext a; dsimp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  }
  have hD_iff (a : α) : a ∈ D ↔ a ∉ H := by
    constructor
    · exact fun ha hh => Finset.disjoint_left.mp hDH_disj ha hh
    · intro hnot
      have hu : a ∈ D ∪ H := hDH_cov.symm ▸ Finset.mem_univ a
      exact (Finset.mem_union.mp hu).resolve_right hnot
  have hTc_iff (a : α) : a ∈ Tc ↔ a ∉ T := by
    constructor
    · exact fun ha ht => Finset.disjoint_right.mp hTTc_disj ha ht
    · intro hnot
      have hu : a ∈ T ∪ Tc := hTTc_cov.symm ▸ Finset.mem_univ a
      exact (Finset.mem_union.mp hu).resolve_left hnot
  have hmulA (x : D → K) (t : T) : (f (embD x)) t.1 = A.mulVec x t := by
    change (M.mulVec (embD x)) t.1 = A.mulVec x t
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hR : (∑ d : D, A t d * x d) = ∑ d ∈ D, M t.1 d * (if hd : d ∈ D then x ⟨d, hd⟩ else 0) := by
      rw [← Finset.sum_coe_sort D]; refine Finset.sum_congr rfl fun d _ => by simp [A, d.2]
    rw [hR]; symm
    refine Finset.sum_subset (Finset.subset_univ D) fun a _ ha => by simp [ha]
  have hmulB (y : Tc → K) (h : H) : (f.symm (embTc y)) h.1 = B.mulVec y h := by
    change (MInv.mulVec (embTc y)) h.1 = B.mulVec y h
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    have hR : (∑ c : Tc, B h c * y c) = ∑ c ∈ Tc, MInv h.1 c * (if hc : c ∈ Tc then y ⟨c, hc⟩ else 0) := by
      rw [← Finset.sum_coe_sort Tc]; refine Finset.sum_congr rfl fun c _ => by simp [B, c.2]
    rw [hR]; symm
    refine Finset.sum_subset (Finset.subset_univ Tc) fun a _ ha => by simp [ha]
  let fA : LinearMap.ker A.mulVecLin →ₗ[K] (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) := {
    toFun := fun x => ⟨embD x.1, by
      refine ⟨fun h hh => ?_, fun t ht => ?_⟩
      · have hnot : h ∉ D := (hD_iff h).not.mpr (not_not.mpr hh)
        simp [embD, hnot]
      · change (f (embD x.1)) t = 0
        rw [hmulA x.1 ⟨t, ht⟩]
        have hx := x.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
        exact congrFun hx ⟨t, ht⟩⟩
    map_add' := fun x y => Subtype.ext (embD.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (embD.map_smul c x.1)
  }
  let eA : LinearMap.ker A.mulVecLin ≃ₗ[K] (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fA
      ⟨fun x y hxy => by
          ext d
          have := congrFun (congrArg Subtype.val hxy) d.1
          simpa [fA, embD, d.2] using this,
       fun ⟨v, hvD, hvT⟩ => by
          refine ⟨⟨fun d => v d.1, ?_⟩, ?_⟩
          · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext t
            have hveq : embD (fun d => v d.1) = v := by
              funext a; by_cases ha : a ∈ D
              · simp [embD, ha]
              · simp [embD, ha]; exact (hvD a (by rwa [hD_iff, not_not] at ha)).symm
            rw [← hmulA, hveq]
            exact hvT t.1 t.2
          · ext a; change embD (fun d => v d.1) a = v a; by_cases ha : a ∈ D
            · simp [embD, ha]
            · simp [embD, ha]; exact (hvD a (by rwa [hD_iff, not_not] at ha)).symm⟩
  let fB : LinearMap.ker B.mulVecLin →ₗ[K] (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) := {
    toFun := fun y => ⟨embTc y.1, by
      refine ⟨fun t ht => ?_, fun h hh => ?_⟩
      · have hnot : t ∉ Tc := (hTc_iff t).not.mpr (not_not.mpr ht)
        simp [embTc, hnot]
      · change (f.symm (embTc y.1)) h = 0
        rw [hmulB y.1 ⟨h, hh⟩]
        have hy := y.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hy
        exact congrFun hy ⟨h, hh⟩⟩
    map_add' := fun x y => Subtype.ext (embTc.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (embTc.map_smul c x.1)
  }
  let eB : LinearMap.ker B.mulVecLin ≃ₗ[K] (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fB
      ⟨fun x y hxy => by
          ext c
          have := congrFun (congrArg Subtype.val hxy) c.1
          simpa [fB, embTc, c.2] using this,
       fun ⟨w, hwT, hwD⟩ => by
          refine ⟨⟨fun c => w c.1, ?_⟩, ?_⟩
          · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            funext h
            have hweq : embTc (fun c => w c.1) = w := by
              funext a; by_cases ha : a ∈ Tc
              · simp [embTc, ha]
              · simp [embTc, ha]; exact (hwT a (by rwa [hTc_iff, not_not] at ha)).symm
            rw [← hmulB, hweq]
            exact hwD h.1 h.2
          · ext a; change embTc (fun c => w c.1) a = w a; by_cases ha : a ∈ Tc
            · simp [embTc, ha]
            · simp [embTc, ha]; exact (hwT a (by rwa [hTc_iff, not_not] at ha)).symm⟩
  let fAB : (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) →ₗ[K]
      (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) := {
    toFun := fun x => ⟨f x.1, x.2.2, by change f.symm (f x.1) ∈ KD; simpa using x.2.1⟩
    map_add' := fun x y => Subtype.ext (f.map_add x.1 y.1)
    map_smul' := fun c x => Subtype.ext (f.map_smul c x.1)
  }
  let eAB : (KD ⊓ KTc.comap f.toLinearMap : Submodule K (α → K)) ≃ₗ[K]
      (KTc ⊓ KD.comap f.symm.toLinearMap : Submodule K (α → K)) :=
    LinearEquiv.ofBijective fAB
      ⟨fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)),
       fun ⟨w, hwT, hwD⟩ => ⟨⟨f.symm w, hwD, by change f (f.symm w) ∈ KTc; simpa using hwT⟩,
         Subtype.ext (f.apply_symm_apply w)⟩⟩
  have hker_eq : Module.finrank K (LinearMap.ker A.mulVecLin) =
      Module.finrank K (LinearMap.ker B.mulVecLin) :=
    (eA.trans (eAB.trans eB.symm)).finrank_eq
  have hrnA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrnB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hdomA : Module.finrank K (D → K) = D.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hdomB : Module.finrank K (Tc → K) = Tc.card := by rw [Module.finrank_pi, Fintype.card_coe]
  have hcardDH : D.card + H.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hDH_disj, hDH_cov, Finset.card_univ]
  have hcardTTc : T.card + Tc.card = Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hTTc_disj, hTTc_cov, Finset.card_univ]
  change A.rank + _ = _ at hrnA
  change B.rank + _ = _ at hrnB
  rw [hdomA] at hrnA
  rw [hdomB] at hrnB
  change A.rank + H.card = T.card + B.rank
  omega

/-- Support properties of `mapACyc`, `mapACycInv`, and `flip0`. -/
private theorem mapACyc_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapACyc d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapACyc d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapACyc, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · intro d' hd'
      simp only [mapACyc, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
      have hex : ∃ r : Fin (d + 1),
          (if r.val ≤ j.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      split_ifs at hr with hle
      · rw [coeff_X_ne_zero r.succ d' hr, grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp; omega⟩
      · simp at hr
  exact ⟨homog_support_of_vars (mapACyc d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapACyc d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem mapACycInv_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapACycInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapACycInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · refine Fin.cases ?_ (fun r => ?_) j
      · intro d' hd'
        simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.cases_zero] at hd'
        rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, le_rfl⟩
      · intro d' hd'
        simp only [mapACycInv, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sub] at hd'
        by_cases h1 : (MvPolynomial.X (R := K) r.succ.succ).coeff d' ≠ 0
        · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, le_rfl⟩
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
          rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, by simp⟩
  exact ⟨homog_support_of_vars (mapACycInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapACycInv d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem flip0_monomial (d : ℕ) (K : Type*) [CommRing K] (e : Fin (d + 2) →₀ ℕ) :
    flip0 d K (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 0)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : flip0 d K (MvPolynomial.X 0) = MvPolynomial.C (-1 : K) * MvPolynomial.X 0 := by
    simp [flip0]
  have hs (j : Fin (d + 1)) : flip0 d K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp [flip0]
  simp_rw [map_pow, h0, hs, mul_pow, ← map_pow]
  rw [mul_assoc]
  have hmon : MvPolynomial.X 0 ^ e 0 * ∏ j : Fin (d + 1), MvPolynomial.X j.succ ^ e j.succ =
      MvPolynomial.monomial e (1 : K) := by
    conv_rhs =>
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp),
        Fin.prod_univ_succ]
  rw [hmon, MvPolynomial.C_mul_monomial, mul_one]

private theorem flip0_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (flip0 d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    e' = e := by
  rw [flip0_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with h
  · exact h.symm
  · exact absurd rfl hne

/-- Step 1 of Region III: Jacobi nullity gives `rank(phiBlock) + |hSet| = |blockTarg| + rank(phiPlainInv_{H, Tc})`. -/
private theorem regionIII_jacobi_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (phiBlockMat d m J s k K).rank + (hSet d J s).card =
      (blockTargExp (d + 1) m J s k).card +
        (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  classical
  let V := vLoSet d J s k
  let Dset : Finset V := Finset.univ.filter fun e => jetIdx e.1 ≤ J
  let Hset : Finset V := Finset.univ.filter fun e => J < jetIdx e.1
  let Tset : Finset V := Finset.univ.filter fun e => jetIdx e.1 + (d + 2) * e.1 0 + k < m + J
  let Tcset : Finset V := Finset.univ.filter fun e => m + J ≤ jetIdx e.1 + (d + 2) * e.1 0 + k
  let M : Matrix V V K := algMat (phiPlain (d + 1) K) V V
  let MInv : Matrix V V K := algMat (phiPlainInv (d + 1) K) V V
  have hV_s : ∀ v ∈ V, grade v = s := fun v hv => mem_homogExp.mp (Finset.mem_filter.mp hv).1
  have hLM : MInv * M = 1 := by
    have hcomp := algMat_comp_homog (phiPlainInv (d + 1) K) (phiPlain (d + 1) K)
      (fun e e' h => (phiPlain_grade_jetIdx (d + 1) K e e' h).1) V V hV_s
    have hmul_eq : MInv * M = algMat ((phiPlainInv (d + 1) K).comp (phiPlain (d + 1) K)) V V := by
      rw [hcomp]
      ext r c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [M, MInv, algMat]
      rw [Finset.sum_coe_sort V
        (fun x => (phiPlainInv (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      rw [Finset.sum_coe_sort (homogExp (d + 1) s)
        (fun x => (phiPlainInv (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
      have h0 : (phiPlain (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x = 0 := by
        by_contra hnz
        have hj := (phiPlain_grade_jetIdx (d + 1) K c.1 x hnz).2
        have hlo := (Finset.mem_filter.mp c.2).2
        exact hxnot (Finset.mem_filter.mpr ⟨hx, le_trans hlo hj⟩)
      rw [h0, mul_zero]
    rw [hmul_eq]
    have hid : (phiPlainInv (d + 1) K).comp (phiPlain (d + 1) K) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i
      exact (phiPlainEquiv (d + 1) K).symm_apply_apply (MvPolynomial.X i)
    rw [hid]
    ext r c
    change (MvPolynomial.monomial c.1 (1 : K)).coeff r.1 = (1 : Matrix V V K) r c
    rw [MvPolynomial.coeff_monomial, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : c.1 ≠ r.1 := fun h => hrc (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hrc]
  have hRM : M * MInv = 1 := by
    have hcomp := algMat_comp_homog (phiPlain (d + 1) K) (phiPlainInv (d + 1) K)
      (fun e e' h => (phiPlainInv_grade_jetIdx (d + 1) K e e' h).1) V V hV_s
    have hmul_eq : M * MInv = algMat ((phiPlain (d + 1) K).comp (phiPlainInv (d + 1) K)) V V := by
      rw [hcomp]
      ext r c
      rw [Matrix.mul_apply, Matrix.mul_apply]
      dsimp only [M, MInv, algMat]
      rw [Finset.sum_coe_sort V
        (fun x => (phiPlain (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      rw [Finset.sum_coe_sort (homogExp (d + 1) s)
        (fun x => (phiPlain (d + 1) K (MvPolynomial.monomial x 1)).coeff r.1 *
          (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxnot => ?_
      have h0 : (phiPlainInv (d + 1) K (MvPolynomial.monomial c.1 1)).coeff x = 0 := by
        by_contra hnz
        have hj := (phiPlainInv_grade_jetIdx (d + 1) K c.1 x hnz).2
        have hlo := (Finset.mem_filter.mp c.2).2
        exact hxnot (Finset.mem_filter.mpr ⟨hx, le_trans hlo hj⟩)
      rw [h0, mul_zero]
    rw [hmul_eq]
    have hid : (phiPlain (d + 1) K).comp (phiPlainInv (d + 1) K) = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i
      exact (phiPlainEquiv (d + 1) K).apply_symm_apply (MvPolynomial.X i)
    rw [hid]
    ext r c
    change (MvPolynomial.monomial c.1 (1 : K)).coeff r.1 = (1 : Matrix V V K) r c
    rw [MvPolynomial.coeff_monomial, Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : c.1 ≠ r.1 := fun h => hrc (Subtype.ext h.symm)
      rw [ite_eq_right hne, ite_eq_right hrc]
  have hjac := jacobi_nullity_rank M MInv hLM hRM Dset Hset Tset Tcset
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (by ext x; simp [Dset, Hset]; omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    (by ext x; simp [Tset, Tcset]; omega)
  let eD : Dset ≃ blockDomExp (d + 1) J s k := {
    toFun := fun x => ⟨x.1.1, mem_blockDomExp.mpr
      ⟨mem_homogExp.mp (Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2,
        (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨mem_homogExp.mpr (mem_blockDomExp.mp x.2).1, (mem_blockDomExp.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_blockDomExp.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eT : Tset ≃ blockTargExp (d + 1) m J s k := {
    toFun := fun x => ⟨x.1.1, mem_blockTargExp.mpr
      ⟨mem_homogExp.mp (Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2,
        (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨mem_homogExp.mpr (mem_blockTargExp.mp x.2).1, (mem_blockTargExp.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_blockTargExp.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eH : Hset ≃ hSet d J s := {
    toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.2).1, le_trans (Nat.sub_le J k) (le_of_lt (Finset.mem_filter.mp x.2).2)⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  let eTc : Tcset ≃ tcSet d m J s k := {
    toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.1.2).1, (Finset.mem_filter.mp x.1.2).2, (Finset.mem_filter.mp x.2).2⟩⟩
    invFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp x.2).1, (Finset.mem_filter.mp x.2).2.1⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp x.2).2.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hrA : (M.submatrix (fun t : Tset => t.1) (fun c : Dset => c.1)).rank =
      (phiBlockMat d m J s k K).rank := by
    have hsub : M.submatrix (fun t : Tset => t.1) (fun c : Dset => c.1) =
        (phiBlockMat d m J s k K).submatrix eT eD := by ext t c; rfl
    rw [hsub, matrix_rank_submatrix_equiv eT eD]
  have hrB : (MInv.submatrix (fun h : Hset => h.1) (fun c : Tcset => c.1)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
    have hsub : MInv.submatrix (fun h : Hset => h.1) (fun c : Tcset => c.1) =
        (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).submatrix eH eTc := by
      ext h c; rfl
    rw [hsub, matrix_rank_submatrix_equiv eH eTc]
  have hHcard : Hset.card = (hSet d J s).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eH
  have hTcard : Tset.card = (blockTargExp (d + 1) m J s k).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr eT
  rw [hrA, hrB, hHcard, hTcard] at hjac
  exact hjac

/-- Middle conjugation `mapACycInv ∘ phiPlainInv ∘ mapB`. -/
private def midOmega (d : ℕ) (K : Type*) [CommRing K] :
    ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (mapACycInv d K).comp ((phiPlainInv (d + 1) K).comp (mapB d K))

/-- Step 2a of Region III: Conjugating `phiPlainInv` to `midOmega` preserves rank on `(hSet, tcSet)`. -/
private theorem regionIII_conj_step1 (d m J s k : ℕ) (K : Type*) [Field K] :
    (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  exact algMat_rank_eq_of_conj (mapACycInv d K) (mapACyc d K) (phiPlainInv (d + 1) K)
    (mapB d K) (mapBInv d K) (hSet d J s) (tcSet d m J s k)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (mapACyc_comp_mapACycInv d K)
    (mapB_comp_mapBInv d K)
    (fun e e' h => (mapACycInv_grade_jetIdx d K e e' h).1)
    (fun e e' h => (phiPlainInv_grade_jetIdx (d + 1) K e e' h).1)
    (fun e e' h => (mapB_grade_jetIdx_e0 d K e e' h).1)
    (fun e e' h => (mapBInv_grade_jetIdx_e0 d K e e' h).1)
    (fun e he hnot r hr => by
      by_contra hnz
      have hj := (mapACycInv_grade_jetIdx d K e r hnz).2
      have hrJ := (Finset.mem_filter.mp hr).2
      have heJ : jetIdx e ≤ J := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨he, by omega⟩)
      omega)
    (fun e he hnot r hr => by
      by_contra hnz
      have hj := (mapACyc_grade_jetIdx d K e r hnz).2
      have hrJ := (Finset.mem_filter.mp hr).2
      have heJ : jetIdx e ≤ J := by
        by_contra h; exact hnot (Finset.mem_filter.mpr ⟨he, by omega⟩)
      omega)
    (fun c hc e' hnz => by
      obtain ⟨hg, hj, he0⟩ := mapB_grade_jetIdx_e0 d K c e' hnz
      obtain ⟨hcs, hlo, htm⟩ := Finset.mem_filter.mp hc
      rw [← he0] at htm
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr (hg.trans (mem_homogExp.mp hcs)),
        le_trans hlo hj, by omega⟩)
    (fun c hc e' hnz => by
      obtain ⟨hg, hj, he0⟩ := mapBInv_grade_jetIdx_e0 d K c e' hnz
      obtain ⟨hcs, hlo, htm⟩ := Finset.mem_filter.mp hc
      rw [← he0] at htm
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr (hg.trans (mem_homogExp.mp hcs)),
        le_trans hlo hj, by omega⟩)

/-- Helper: diagonal `flip0` action on a monomial is `(-1)^(e 0) • monomial e 1`. -/
private theorem flip0_monomial_pow (d : ℕ) (K : Type*) [CommRing K] (e : Fin (d + 2) →₀ ℕ) :
    flip0 d K (MvPolynomial.monomial e (1 : K)) =
      MvPolynomial.monomial e ((-1 : K) ^ (e 0)) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
    Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]
  have h0 : flip0 d K (MvPolynomial.X 0) = -MvPolynomial.X 0 := by simp [flip0]
  have hs (j : Fin (d + 1)) : flip0 d K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp only [flip0, MvPolynomial.aeval_X, Fin.cases_succ]
  rw [map_pow, h0]
  simp_rw [map_pow, hs]
  rw [neg_eq_neg_one_mul, mul_pow,
    show (-1 : ScalarPoly (d + 1) K) ^ e 0 = MvPolynomial.C ((-1 : K) ^ e 0) by simp,
    mul_assoc]
  conv_rhs =>
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ]

/-- Helper: coefficient of `flip0 P` is `(-1)^(e 0) * P.coeff e`. -/
private theorem flip0_coeff (d : ℕ) (K : Type*) [CommRing K]
    (P : ScalarPoly (d + 1) K) (e : Fin (d + 2) →₀ ℕ) :
    (flip0 d K P).coeff e = (-1 : K) ^ (e 0) * P.coeff e := by
  conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm (a : Fin (d + 2) →₀ ℕ) :
      (flip0 d K (MvPolynomial.monomial a (P.coeff a))).coeff e =
        if a = e then (-1 : K) ^ (e 0) * P.coeff e else 0 := by
    have hm : MvPolynomial.monomial a (P.coeff a) = P.coeff a • MvPolynomial.monomial a (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, flip0_monomial_pow, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]
  simp_rw [hterm]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp
    · intro a _ hae; simp [hae]
    · intro h; exact absurd he h
  · rw [Finset.sum_eq_zero, MvPolynomial.notMem_support_iff.mp he, mul_zero]
    intro a ha; exact ite_eq_right (fun h : a = e => he (h ▸ ha))

/-- Step 2 of Region III: Conjugating `phiPlainInv` to `omegaCyc` preserves rank on `(hSet, tcSet)`. -/
private theorem regionIII_conj_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank =
      (algMat (phiPlainInv (d + 1) K) (hSet d J s) (tcSet d m J s k)).rank := by
  rw [← regionIII_conj_step1 d m J s k K]
  let DL : Matrix (hSet d J s) (hSet d J s) K :=
    Matrix.diagonal fun r => (-1 : K) ^ (r.1 0)
  let DR : Matrix (tcSet d m J s k) (tcSet d m J s k) K :=
    Matrix.diagonal fun c => (-1 : K) ^ (c.1 0)
  have hmat :
      algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) =
        DL * algMat (midOmega d K) (hSet d J s) (tcSet d m J s k) * DR := by
    ext r c
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    unfold algMat omegaCyc midOmega
    simp only [AlgHom.comp_apply]
    rw [flip0_coeff, flip0_monomial_pow]
    have hm : MvPolynomial.monomial c.1 ((-1 : K) ^ (c.1 0)) =
        ((-1 : K) ^ (c.1 0)) • MvPolynomial.monomial c.1 (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hm, map_smul, map_smul, map_smul, MvPolynomial.coeff_smul, smul_eq_mul]
    ring
  have hDL2 : DL * DL = 1 := by
    ext i j; simp only [DL, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow]; simp
    · simp [h]
  have hDR2 : DR * DR = 1 := by
    ext i j; simp only [DR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ← mul_pow]; simp
    · simp [h]
  have hle1 : (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank ≤
      (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank := by
    rw [hmat]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  have hle2 : (algMat (midOmega d K) (hSet d J s) (tcSet d m J s k)).rank ≤
      (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank := by
    have hinv : algMat (midOmega d K) (hSet d J s) (tcSet d m J s k) =
        DL * algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) * DR := by
      rw [hmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDL2, Matrix.one_mul,
        Matrix.mul_assoc, hDR2, Matrix.mul_one]
    rw [hinv]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

/-- Step 3 of Region III: Exact bijection identifying `omegaCyc` with `PeelCore.kroneckerPascalMat`. -/
private theorem regionIII_omega_rank_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (hSet d J s).card = (regionIII_H (d + 1) J s).card ∧
      (algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k)).rank =
        (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank := by
  let toHVec (e : Fin (d + 2) →₀ ℕ) : Fin (d + 1) → ℕ := fun j => e j.castSucc
  let ofHVec (u : Fin (d + 1) → ℕ) : Fin (d + 2) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (Fin.snoc u (s - vecW u))
  have hgr_split (e : Fin (d + 2) →₀ ℕ) :
      vecW (toHVec e) + e (Fin.last (d + 1)) = grade e := by
    unfold grade vecW toHVec; exact (Fin.sum_univ_castSucc e).symm
  have hjetIdx_add_vecU (e : Fin (d + 2) →₀ ℕ) (hs : grade e = s) :
      jetIdx e + vecU (toHVec e) = (d + 1) * s := by
    have hgr : vecW (toHVec e) + e (Fin.last (d + 1)) = s := (hgr_split e).trans hs
    unfold jetIdx vecU toHVec
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    have hpair :
        (∑ j : Fin (d + 1), j.castSucc.val * e j.castSucc) +
          (∑ j : Fin (d + 1), (d + 1 - j.val) * e j.castSucc) =
        (d + 1) * ∑ j : Fin (d + 1), e j.castSucc := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := j.isLt
      have hadd : j.val + (d + 1 - j.val) = d + 1 := by omega
      simp only [Fin.val_castSucc]
      rw [← Nat.add_mul, hadd]
    have hmul : (d + 1) * vecW (toHVec e) + (d + 1) * e (Fin.last (d + 1)) = (d + 1) * s := by
      rw [← Nat.mul_add, hgr]
    unfold vecW toHVec at hmul
    omega
  let eH_vec : hSet d J s ≃ regionIII_H (d + 1) J s := {
    toFun := fun x => ⟨toHVec x.1, by
      obtain ⟨hxs, hxJ⟩ := Finset.mem_filter.mp x.2
      have hs := mem_homogExp.mp hxs
      have hsum := hjetIdx_add_vecU x.1 hs
      have hsp := hgr_split x.1
      have hw : vecW (toHVec x.1) ≤ s := by omega
      have hJD : J < (d + 1) * s := by omega
      unfold regionIII_H
      rw [ite_eq_left hJD, mem_peelH]
      exact ⟨hw, by omega⟩⟩
    invFun := fun u => ⟨ofHVec u.1, by
      let u0 : Fin (d + 1) → ℕ := u.1
      have hu : u0 ∈ regionIII_H (d + 1) J s := u.2
      unfold regionIII_H at hu
      have hJD : J < (d + 1) * s := by
        by_contra h; rw [ite_eq_right h] at hu; exact (Finset.notMem_empty _ hu).elim
      rw [ite_eq_left hJD, mem_peelH] at hu
      have hgr : grade (ofHVec u0) = s := by
        unfold grade ofHVec
        rw [Fin.sum_univ_castSucc]
        have h1 : (∑ i : Fin (d + 1),
            (Finsupp.equivFunOnFinite.symm (Fin.snoc u0 (s - vecW u0))) i.castSucc) = vecW u0 := by
          unfold vecW; refine Finset.sum_congr rfl fun j _ => by simp
        have h2 : (Finsupp.equivFunOnFinite.symm (Fin.snoc u0 (s - vecW u0))) (Fin.last (d + 1)) =
            s - vecW u0 := by simp
        rw [h1, h2]; omega
      have hto : toHVec (ofHVec u0) = u0 := by
        funext j; simp [toHVec, ofHVec]
      have hsum := hjetIdx_add_vecU (ofHVec u0) hgr
      rw [hto] at hsum
      change ofHVec u0 ∈ hSet d J s
      exact Finset.mem_filter.mpr ⟨mem_homogExp.mpr hgr, by omega⟩⟩
    left_inv := fun x => by
      ext i
      have hs := mem_homogExp.mp (Finset.mem_filter.mp x.2).1
      have hsp := hgr_split x.1
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change (Finsupp.equivFunOnFinite.symm (Fin.snoc (toHVec x.1) (s - vecW (toHVec x.1))))
          (Fin.last (d + 1)) = x.1 (Fin.last (d + 1))
        simp; omega
      · simp [ofHVec, toHVec]
    right_inv := fun u => by ext j; simp [toHVec, ofHVec]
  }
  let toTcVec (e' : Fin (d + 2) →₀ ℕ) : Fin (d + 1) → ℕ :=
    Fin.cons (e' 0) (fun r : Fin d => e' r.succ.succ)
  let ofTcVec (v : Fin (d + 1) → ℕ) : Fin (d + 2) →₀ ℕ :=
    mkExpTail (v 0) (s - vecW v) (Fin.tail v)
  have hjetIdx_tc (e' : Fin (d + 2) →₀ ℕ) (hs : grade e' = s) :
      jetIdx e' + e' 0 = s + vecV (Fin.tail (toTcVec e')) := by
    have hgr := grade_eq_add_tailWeight e'
    have hji := jetIdx_eq_add_tailIdx e'
    have htail : Fin.tail (toTcVec e') = expTail e' := by funext r; simp [toTcVec, expTail]
    rw [htail]
    have hsplit : tailIdx (expTail e') = vecV (expTail e') + tailWeight (expTail e') := by
      unfold tailIdx vecV tailWeight
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    omega
  let eTc_vec : tcSet d m J s k ≃ regionIII_Tc d m J s k := {
    toFun := fun x => ⟨toTcVec x.1, by
      obtain ⟨hxs, hlo, htm⟩ := Finset.mem_filter.mp x.2
      have hs := mem_homogExp.mp hxs
      have hji := hjetIdx_tc x.1 hs
      have hw : vecW (toTcVec x.1) ≤ s := by
        have hgr := grade_eq_add_tailWeight x.1
        have hwt : vecW (toTcVec x.1) = x.1 0 + tailWeight (expTail x.1) := by
          unfold vecW toTcVec tailWeight expTail
          rw [Fin.sum_univ_succ]; simp
        omega
      unfold regionIII_Tc
      rw [Finset.mem_filter]
      have hv0 : toTcVec x.1 0 = x.1 0 := rfl
      have hmul2 : (d + 2) * x.1 0 = (d + 1) * x.1 0 + x.1 0 := by ring
      refine ⟨mem_boundedBox_of_vecW_le hw, hw, ?_, ?_⟩
      · rw [hv0]; omega
      · rw [hv0]; omega⟩
    invFun := fun v => ⟨ofTcVec v.1, by
      have hv : v.1 ∈ regionIII_Tc d m J s k := v.2
      unfold regionIII_Tc at hv
      obtain ⟨_, hw, htm, hlo⟩ := Finset.mem_filter.mp hv
      have hw_split : vecW v.1 = v.1 0 + tailWeight (Fin.tail v.1) := by
        unfold vecW tailWeight; rw [Fin.sum_univ_succ]; rfl
      have hgr : grade (ofTcVec v.1) = s := by
        unfold ofTcVec
        rw [grade_eq_add_tailWeight, mkExpTail_zero, mkExpTail_one, expTail_mkExpTail]
        omega
      have hto : toTcVec (ofTcVec v.1) = v.1 := by
        funext i
        refine Fin.cases ?_ (fun r => ?_) i
        · simp [toTcVec, ofTcVec, mkExpTail_zero]
        · simp only [toTcVec, Fin.cons_succ]
          exact congrFun (expTail_mkExpTail (v.1 0) (s - vecW v.1) (Fin.tail v.1)) r
      have hji := hjetIdx_tc (ofTcVec v.1) hgr
      rw [hto] at hji
      have he0 : ofTcVec v.1 0 = v.1 0 := mkExpTail_zero _ _ _
      rw [he0] at hji
      have hmul2 : (d + 2) * v.1 0 = (d + 1) * v.1 0 + v.1 0 := by ring
      refine Finset.mem_filter.mpr ⟨mem_homogExp.mpr hgr, by omega, ?_⟩
      rw [he0]; omega⟩
    left_inv := fun x => by
      have hs := mem_homogExp.mp (Finset.mem_filter.mp x.2).1
      have hgr := grade_eq_add_tailWeight x.1
      have hw : vecW (toTcVec x.1) = x.1 0 + tailWeight (expTail x.1) := by
        unfold vecW toTcVec tailWeight expTail; rw [Fin.sum_univ_succ]; simp
      have htail : Fin.tail (toTcVec x.1) = expTail x.1 := by funext r; simp [toTcVec, expTail]
      have hv0 : toTcVec x.1 0 = x.1 0 := rfl
      have hsub : s - vecW (toTcVec x.1) = x.1 1 := by omega
      ext i
      change mkExpTail (toTcVec x.1 0) (s - vecW (toTcVec x.1)) (Fin.tail (toTcVec x.1)) i = x.1 i
      rw [hv0, hsub, htail, mkExpTail_eta]
    right_inv := fun v => by
      ext i
      refine Fin.cases ?_ (fun r => ?_) i
      · simp [toTcVec, ofTcVec, mkExpTail_zero]
      · simp only [toTcVec, Fin.cons_succ]
        exact congrFun (expTail_mkExpTail (v.1 0) (s - vecW v.1) (Fin.tail v.1)) r
  }
  refine ⟨by simpa only [Fintype.card_coe] using Fintype.card_congr eH_vec, ?_⟩
  let rowSgn (u : regionIII_H (d + 1) J s) : K := (-1 : K) ^ (∑ r : Fin d, u.1 r.succ)
  have hsub : algMat (omegaCyc d K) (hSet d J s) (tcSet d m J s k) =
      (Matrix.of fun u v =>
        rowSgn u * kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k) u v *
          (1 : K)).submatrix eH_vec eTc_vec := by
    ext e e'
    have he := mem_homogExp.mp (Finset.mem_filter.mp e.2).1
    have he' := mem_homogExp.mp (Finset.mem_filter.mp e'.2).1
    change (omegaCyc d K (MvPolynomial.monomial e'.1 (1 : K))).coeff e.1 = _
    rw [omegaCyc_coeff_eq K e.1 e'.1 he he']
    simp only [Matrix.submatrix_apply, Matrix.of_apply, mul_one, rowSgn, kroneckerPascalMat]
    rfl
  rw [hsub, matrix_rank_submatrix_equiv eH_vec eTc_vec]
  exact matrix_rank_diag_scale
    (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k))
    rowSgn (fun _ => (1 : K))
    (fun u => pow_ne_zero _ (by norm_num)) (fun _ => one_ne_zero)

/-- **Exact Region-III Jacobi Duality Identity (`regionIII_jacobi_dual_eq`):**
Over EVERY field `K` and ALL `d, m, J, s, k`:
`(phiBlockMat d m J s k K).rank + (regionIII_H (d + 1) J s).card = (blockTargExp (d + 1) m J s k).card + (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank`. -/
theorem regionIII_jacobi_dual_eq (d m J s k : ℕ) (K : Type*) [Field K] :
    (phiBlockMat d m J s k K).rank + (regionIII_H (d + 1) J s).card =
      (blockTargExp (d + 1) m J s k).card +
        (kroneckerPascalMat K (regionIII_H (d + 1) J s) (regionIII_Tc d m J s k)).rank := by
  have hjac := regionIII_jacobi_eq d m J s k K
  have hconj := regionIII_conj_eq d m J s k K
  obtain ⟨hHcard, hrk⟩ := regionIII_omega_rank_eq d m J s k K
  rw [← hconj, hrk, hHcard] at hjac
  exact hjac

/-- **Theorem 2.2 + `PeelCore` (`regionIII_rank_ge`):**
Over EVERY field `K`, for ALL `d, m, J, s, k` in Region III (`k < J ∧ m ≤ s + k`),
`(blockTargExp (d + 1) m J s k).card - peelDefect0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank`. -/
theorem regionIII_rank_ge (d m J s k : ℕ) (K : Type*) [Field K]
    (hreg : m ≤ s + k) (hk : k < J) :
    (blockTargExp (d + 1) m J s k).card - peelDefect0 (d + 1) m J s k ≤
      (phiBlockMat d m J s k K).rank := by
  have hjac := regionIII_jacobi_dual_eq d m J s k K
  have hpeel := regionIII_dual_rank_ge d m J s k K hreg hk
  omega

/-! ### 6. Master Theorem: Global `peelLB` Contact Rank Lower Bound -/

/-- Per-block characteristic-free Kronecker-Pascal peeling rank lower bound. -/
def peelBlockLB (D m J s k : ℕ) : ℕ :=
  if J ≤ k ∨ s + k < m then
    blockB0 D m J s k
  else
    (blockTargExp D m J s k).card - peelDefect0 D m J s k

/-- Global characteristic-free Kronecker-Pascal peeling rank lower bound `peelLB(D, m, B, J)`. -/
def peelLB (D m B J : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s), peelBlockLB D m J s k

/-- Every `(s, k)` Euler block satisfies `peelBlockLB (d + 1) m J s k ≤ (blockMat d m J s k K).rank`. -/
theorem peelBlockLB_le_blockMat_rank (d m J s k : ℕ) (K : Type*) [Field K] :
    peelBlockLB (d + 1) m J s k ≤ (blockMat d m J s k K).rank := by
  rw [blockMat_rank_eq_phiBlockMat]
  unfold peelBlockLB
  split_ifs with hreg
  · exact regionI_II_rank_ge d m J s k K hreg
  · push Not at hreg
    exact regionIII_rank_ge d m J s k K hreg.2 hreg.1

/-- Lift a block vector `v : blockDomExp (d + 1) J s k → K` to a `JetPoly (d + 1) K`. -/
private def blockPoly (d J s k : ℕ) {K : Type*} [Field K]
    (v : blockDomExp (d + 1) J s k → K) : JetPoly (d + 1) K :=
  ∑ e : blockDomExp (d + 1) J s k,
    (v e) • jetMon K e.1 (jetIdx e.1 + k - J)

private theorem blockPoly_mem_box {d B J s k : ℕ} {K : Type*} [Field K]
    (hs : s ≤ B) (v : blockDomExp (d + 1) J s k → K) :
    blockPoly d J s k v ∈ BoxSpace (d + 1) B J K := by
  unfold blockPoly
  apply Submodule.sum_mem; intro e _
  apply Submodule.smul_mem
  obtain ⟨hgs, _, hJle⟩ := mem_blockDomExp.mp e.2
  intro e0 he0
  have heq : e0 = e.1 := by
    by_contra hne
    have h0 : (jetMon K e.1 (jetIdx e.1 + k - J)).coeff e0 = 0 := by
      unfold jetMon; rw [MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hne)]
    exact (MvPolynomial.mem_support_iff.mp he0) h0
  subst heq
  exact ⟨hgs.le.trans hs, hJle⟩

private theorem blockPoly_jetCoeff_other {d m J s k s' k' : ℕ} {K : Type*} [Field K]
    (hne : (s', k') ≠ (s, k)) (v : blockDomExp (d + 1) J s' k' → K)
    (e' : blockTargExp (d + 1) m J s k) :
    jetCoeff (originContact (d + 1) m K (blockPoly d J s' k' v))
      e'.1 (jetIdx e'.1 + k - J) = 0 := by
  unfold blockPoly
  rw [map_sum]
  unfold jetCoeff
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [map_smul]
  change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k' - J)))
    e'.1 (jetIdx e'.1 + k - J) = 0
  rw [jetCoeff_smul]
  suffices hz : jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k' - J)))
      e'.1 (jetIdx e'.1 + k - J) = 0 by rw [hz, mul_zero]
  by_contra hnz
  rw [originContact_apply, jetCoeff_truncContact] at hnz
  split_ifs at hnz with hlt
  · obtain ⟨hgr, heul, _⟩ := backShift_tail_le e.1 (jetIdx e.1 + k' - J)
      e'.1 (jetIdx e'.1 + k - J) hnz
    obtain ⟨hDs, hDlo, _⟩ := mem_blockDomExp.mp e.2
    obtain ⟨hTs, hTlo, _⟩ := mem_blockTargExp.mp e'.2
    exact hne (Prod.ext (by omega) (by omega))
  · exact hnz rfl

private theorem blockPoly_jetCoeff_self {d m J s k : ℕ} {K : Type*} [Field K]
    (v : blockDomExp (d + 1) J s k → K) (e' : blockTargExp (d + 1) m J s k) :
    jetCoeff (originContact (d + 1) m K (blockPoly d J s k v))
      e'.1 (jetIdx e'.1 + k - J) =
    (blockMat d m J s k K).mulVec v e' := by
  unfold blockPoly
  rw [map_sum, Matrix.mulVec, dotProduct]
  unfold jetCoeff
  rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul]
  change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
    e'.1 (jetIdx e'.1 + k - J) = blockMat d m J s k K e' e * v e
  rw [jetCoeff_smul, mul_comm]; rfl

private theorem li_of_fintype_sub {ι K V : Type*} [Fintype ι] [Field K]
    [AddCommGroup V] [Module K V] {S : Submodule K V}
    {v : ι → S} (h : ∀ c : ι → K, (∑ x : ι, c x • (v x : V)) = 0 → ∀ x, c x = 0) :
    LinearIndependent K v :=
  ((Fintype.linearIndependent_iff (R := K)).mpr h).of_comp S.subtype

/-- Helper: linearly independent columns across disjoint `(s, k)` blocks lift to linearly
independent images in `range (originContact|_Box)`. -/
private theorem block_cols_linearIndependent (d m B J : ℕ) (K : Type*) [Field K]
    (Blocks : Finset (ℕ × ℕ)) (hB : ∀ b ∈ Blocks, b.1 ≤ B)
    (rk : Blocks → ℕ)
    (cols : (b : Blocks) → Fin (rk b) → (blockDomExp (d + 1) J b.1.1 b.1.2 → K))
    (hcols : ∀ b : Blocks,
      LinearIndependent K (fun i : Fin (rk b) => (blockMat d m J b.1.1 b.1.2 K).mulVec (cols b i))) :
    ∃ vec : (Σ b : Blocks, Fin (rk b)) →
        LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K)),
      LinearIndependent K vec := by
  let vec (x : Σ b : Blocks, Fin (rk b)) :
      LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K)) :=
    ⟨originContact (d + 1) m K (blockPoly d J x.1.1.1 x.1.1.2 (cols x.1 x.2)),
      ⟨⟨blockPoly d J x.1.1.1 x.1.1.2 (cols x.1 x.2),
        blockPoly_mem_box (hB x.1.1 x.1.2) (cols x.1 x.2)⟩, rfl⟩⟩
  refine ⟨vec, li_of_fintype_sub ?_⟩
  intro c hval0 ⟨b, i⟩
  have hcomb : (∑ j : Fin (rk b), c ⟨b, j⟩ •
      (blockMat d m J b.1.1 b.1.2 K).mulVec (cols b j)) = 0 := by
    funext e'
    rw [Finset.sum_apply, Pi.zero_apply]
    have hcoord : jetCoeff (∑ x : Σ b : Blocks, Fin (rk b), c x • (vec x).1)
        e'.1 (jetIdx e'.1 + b.1.2 - J) = 0 := by
      rw [hval0, jetCoeff_zero]
    have hsum_c :
        jetCoeff (∑ x : Σ b : Blocks, Fin (rk b), c x • (vec x).1)
          e'.1 (jetIdx e'.1 + b.1.2 - J) =
        ∑ x : Σ b : Blocks, Fin (rk b),
          c x * jetCoeff (vec x).1 e'.1 (jetIdx e'.1 + b.1.2 - J) := by
      unfold jetCoeff
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun x _ => jetCoeff_smul _ _ _ _
    rw [hsum_c, Fintype.sum_sigma, Finset.sum_eq_single b] at hcoord
    · rw [← hcoord]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, blockPoly_jetCoeff_self]
    · intro b' _ hbne
      exact Finset.sum_eq_zero fun j _ => by
        have hpair : (b'.1.1, b'.1.2) ≠ (b.1.1, b.1.2) := fun h =>
          hbne (Subtype.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2))
        rw [show (vec ⟨b', j⟩).1 = originContact (d + 1) m K (blockPoly d J b'.1.1 b'.1.2 (cols b' j)) from rfl,
          blockPoly_jetCoeff_other hpair, mul_zero]
    · intro h; exact absurd (Finset.mem_univ b) h
  exact (Fintype.linearIndependent_iff.mp (hcols b)) (fun j => c ⟨b, j⟩) hcomb i

/-- Global origin-contact rank lower bound `peelLB (d + 1) m B J ≤ finrank(range(originContact|_Box))`. -/
theorem originContact_finrank_ge_peelLB (d m B J : ℕ) (K : Type*) [Field K] :
    peelLB (d + 1) m B J ≤
      Module.finrank K
        (LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))) := by
  classical
  let R := LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))
  let Blocks : Finset (ℕ × ℕ) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).image fun k => (s, k)
  have hBlocks_le : ∀ b ∈ Blocks, b.1 ≤ B := by
    intro b hb
    rcases Finset.mem_biUnion.mp hb with ⟨s, hs, hk⟩
    rcases Finset.mem_image.mp hk with ⟨k, _, heq⟩
    have := congrArg Prod.fst heq; dsimp only at this; rw [← this]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  let rk (b : Blocks) : ℕ := (blockMat d m J b.1.1 b.1.2 K).rank
  have hcol (b : Blocks) :
      ∃ cols : Fin (rk b) → (blockDomExp (d + 1) J b.1.1 b.1.2 → K),
        LinearIndependent K (fun i : Fin (rk b) => (blockMat d m J b.1.1 b.1.2 K).mulVec (cols i)) := by
    let M := blockMat d m J b.1.1 b.1.2 K
    let bRng : Module.Basis (Fin M.rank) K (LinearMap.range M.mulVecLin) :=
      Module.finBasis K (LinearMap.range M.mulVecLin)
    have hpre : ∀ i : Fin M.rank, ∃ v : blockDomExp (d + 1) J b.1.1 b.1.2 → K,
        M.mulVec v = (bRng i).1 := fun i => (bRng i).2
    choose cols hcols using hpre
    refine ⟨cols, ?_⟩
    have hli : LinearIndependent K (fun i : Fin M.rank => bRng i) := bRng.linearIndependent
    have hli_val : LinearIndependent K (fun i : Fin M.rank => (bRng i).1) :=
      hli.map' (LinearMap.range M.mulVecLin).subtype (Submodule.ker_subtype _)
    simpa only [← hcols] using hli_val
  choose cols hcols using hcol
  obtain ⟨vec, hlin⟩ := block_cols_linearIndependent d m B J K Blocks hBlocks_le rk cols hcols
  let Idx := Σ b : Blocks, Fin (rk b)
  -- Establish `Module.Finite K R` via the finite block-target cover.
  have hfinR : Module.Finite K R := by
    let BigTarg : Submodule K (JetPoly (d + 1) K) :=
      ⨆ s ∈ Finset.range (B + 1),
        ⨆ k ∈ Finset.range (m + J - s),
          BlockTargSub (d + 1) m J s k K
    have hfg_finset : ∀ (S : Finset ℕ) (F : ℕ → Submodule K (JetPoly (d + 1) K)),
        (∀ i ∈ S, (F i).FG) → (⨆ i ∈ S, F i).FG := by
      intro S F hF
      induction S using Finset.induction_on with
      | empty => simp only [Finset.notMem_empty, iSup_false, iSup_bot]; exact Submodule.fg_bot
      | insert a S ha ih =>
        have hsup : (⨆ i ∈ insert a S, F i) = F a ⊔ (⨆ i ∈ S, F i) := by
          simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
        rw [hsup]
        exact Submodule.FG.sup (hF a (Finset.mem_insert_self a S))
          (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hBig_fin : Module.Finite K BigTarg :=
      Module.Finite.iff_fg.mpr <|
        hfg_finset (Finset.range (B + 1)) _ fun s _ =>
          hfg_finset (Finset.range (m + J - s)) _ fun k _ =>
            Submodule.fg_span ((blockTargExp (d + 1) m J s k).finite_toSet.image _)
    have hR_le : R ≤ BigTarg := by
      rintro _ ⟨⟨P, hP⟩, rfl⟩
      change originContact (d + 1) m K P ∈ BigTarg
      have hdecomp : P = ∑ e ∈ P.support, ∑ u ∈ (P.coeff e).support,
          (jetCoeff P e u) • jetMon K e u := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        conv_lhs => rw [(P.coeff e).as_sum_support]
        rw [map_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold jetMon jetCoeff
        ext e0
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        split_ifs with hde
        · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
        · simp
      rw [hdecomp, map_sum]
      apply Submodule.sum_mem; intro e he
      rw [map_sum]
      apply Submodule.sum_mem; intro u _
      rw [map_smul]; apply Submodule.smul_mem
      obtain ⟨hB, hJ⟩ := hP e he
      let s := grade e
      let k := u + J - jetIdx e
      by_cases hk : k < m + J - s
      · refine Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hB)) ?_)
        refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem (Finset.mem_range.mpr hk) ?_)
        let Q := originContact (d + 1) m K (jetMon K e u)
        have hQ : Q = ∑ e' ∈ Q.support, ∑ u' ∈ (Q.coeff e').support,
            (jetCoeff Q e' u') • jetMon K e' u' := by
          conv_lhs => rw [Q.as_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          conv_lhs => rw [(Q.coeff e').as_sum_support]
          rw [map_sum]
          refine Finset.sum_congr rfl fun u' _ => ?_
          unfold jetMon jetCoeff
          ext e0
          rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
          split_ifs with hde
          · rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
          · simp
        change Q ∈ BlockTargSub (d + 1) m J s k K
        rw [hQ]
        apply Submodule.sum_mem; intro e' _
        apply Submodule.sum_mem; intro u' hu'
        apply Submodule.smul_mem
        have hnz : jetCoeff Q e' u' ≠ 0 := Polynomial.mem_support_iff.mp hu'
        have htr := jetCoeff_truncContact (D := d + 1) (m := m)
          (backShiftMap (d + 1) K (jetMon K e u)) e' u'
        change jetCoeff Q e' u' = _ at htr
        have hlt : u' + (d + 1 + 1) * e' 0 < m := by
          by_contra hge; rw [ite_eq_right hge] at htr; exact hnz htr
        rw [ite_eq_left hlt] at htr
        rw [htr] at hnz
        obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
        have hu'_eq : u' = jetIdx e' + k - J := by omega
        have he'_mem : e' ∈ blockTargExp (d + 1) m J s k :=
          mem_blockTargExp.mpr ⟨hg', by omega, by omega⟩
        rw [hu'_eq]
        exact Submodule.subset_span ⟨e', he'_mem, rfl⟩
      · have hzero : originContact (d + 1) m K (jetMon K e u) = 0 := by
          ext e' u'
          change jetCoeff (originContact (d + 1) m K (jetMon K e u)) e' u' = 0
          rw [originContact_apply, jetCoeff_truncContact]
          split_ifs with hlt
          · by_contra hnz
            obtain ⟨hg', heu', _⟩ := backShift_tail_le e u e' u' hnz
            have h1 := grade_eq_add_jdiff e'
            have h2 := jdiff_le_jetIdx e'
            have h3 : e' 0 ≤ (d + 1 + 1) * e' 0 := Nat.le_mul_of_pos_left _ (by omega)
            omega
          · rfl
        rw [hzero]; exact Submodule.zero_mem _
    have : IsNoetherian K BigTarg := isNoetherian_of_isNoetherianRing_of_finite K BigTarg
    exact Module.Finite.of_injective (Submodule.inclusion hR_le) (Submodule.inclusion_injective hR_le)
  have hcard_le := hlin.fintype_card_le_finrank
  have hcard_eq : Fintype.card Idx =
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, rk]
    rw [Finset.sum_coe_sort Blocks (fun p => (blockMat d m J p.1 p.2 K).rank)]
    dsimp only [Blocks]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_image]
      intro k1 _ k2 _ h; exact (Prod.mk.inj h).2
    · intro s1 _ s2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨k1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨k2, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcard_eq] at hcard_le
  refine le_trans ?_ hcard_le
  unfold peelLB
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => ?_
  exact peelBlockLB_le_blockMat_rank d m J s k K

/-- The peeling bound applies at every evaluation point, in every positive order. -/
theorem localContact_finrank_ge_peelLB (d m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    peelLB (d + 1) m B J ≤
      Module.finrank K
        (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K))) := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_ge_peelLB d m B J K

end

end ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
