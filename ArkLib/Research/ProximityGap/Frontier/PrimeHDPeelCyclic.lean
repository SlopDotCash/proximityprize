/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/PeelRankLB.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelScalar

/-!
# Full rank on the first two Euler block regions
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open scoped BigOperators

noncomputable section

/-! ### 4. Theorem 2.1: Exact Two-Region Universal Rank Theorem via `Psi_cyc` -/

/-- Right automorphism `A`: `X_D ↦ ∑_{j=1}^D X_j`, `X_i ↦ X_i` (`i < D`). -/
def mapA (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    if i = Fin.last (d + 1) then ∑ j : Fin (d + 1), MvPolynomial.X j.succ
    else MvPolynomial.X i

/-- Inverse `A⁻¹`: `X_D ↦ X_D - ∑_{j=1}^{D-1} X_j`, `X_i ↦ X_i` (`i < D`). -/
def mapAInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    if i = Fin.last (d + 1) then
      MvPolynomial.X (Fin.last (d + 1)) - ∑ r : Fin d, MvPolynomial.X r.castSucc.succ
    else MvPolynomial.X i

/-- Left automorphism `B`: `X_0 ↦ X_0`, `X_{j+1} ↦ ∑_{r ≥ j} X_{r+1}`. -/
def mapB (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) => ∑ r : Fin (d + 1), if j.val ≤ r.val then MvPolynomial.X r.succ else 0)
      i

/-- Inverse `B⁻¹`: `X_0 ↦ X_0`, `X_i ↦ X_i - X_{i+1}` (`1 ≤ i < D`), `X_D ↦ X_D`. -/
def mapBInv (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  MvPolynomial.aeval fun i : Fin (d + 2) =>
    Fin.cases (MvPolynomial.X 0)
      (fun j : Fin (d + 1) =>
        Fin.lastCases (MvPolynomial.X (Fin.last (d + 1)))
          (fun r : Fin d => MvPolynomial.X r.castSucc.succ - MvPolynomial.X r.succ.succ) j)
      i

/-- Cyclic conjugation `Psi_cyc = B⁻¹ ∘ Phi_D ∘ A`. -/
def psiCyc (d : ℕ) (K : Type*) [CommRing K] : ScalarPoly (d + 1) K →ₐ[K] ScalarPoly (d + 1) K :=
  (mapBInv d K).comp ((phiPlain (d + 1) K).comp (mapA d K))

private theorem mapBInv_sum_tail (d : ℕ) (K : Type*) [CommRing K] (j : Fin (d + 1)) :
    (∑ r : Fin (d + 1), if j.val ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
      MvPolynomial.X j.succ := by
  have hdown : ∀ (k : ℕ) (hk : k ≤ d),
      (∑ r : Fin (d + 1), if d - k ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
        MvPolynomial.X (⟨d - k, by omega⟩ : Fin (d + 1)).succ := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Fin.val_last, ite_eq_left le_rfl]
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last]
        rfl
      · intro r _ hne
        have hlt : ¬ d ≤ r.val := by
          have := r.isLt
          have hnv : r.val ≠ d := fun h => hne (Fin.ext h)
          omega
        rw [ite_eq_right hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro hk
      let idx : Fin (d + 1) := ⟨d - (k + 1), by omega⟩
      let idx' : Fin d := ⟨d - (k + 1), by omega⟩
      have hidx_eq : idx = idx'.castSucc := Fin.ext rfl
      have hsplit :
          (∑ r : Fin (d + 1), if d - (k + 1) ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0) =
          mapBInv d K (MvPolynomial.X idx.succ) +
            ∑ r : Fin (d + 1), if d - k ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        rw [ite_eq_left (by simp [idx])]
        congr 1
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        have h0 : ¬ d - k ≤ idx.val := by simp [idx]; omega
        rw [ite_eq_right h0, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hne : r.val ≠ d - (k + 1) := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
        by_cases hle : d - k ≤ r.val
        · rw [ite_eq_left hle, ite_eq_left (by omega)]
        · rw [ite_eq_right hle, ite_eq_right (by omega)]
      rw [hsplit, ih (by omega)]
      have hBidx : mapBInv d K (MvPolynomial.X idx.succ) =
          MvPolynomial.X idx.succ - MvPolynomial.X (⟨d - k, by omega⟩ : Fin (d + 1)).succ := by
        rw [hidx_eq]
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc]
        congr 2
        ext
        simp [idx']
        omega
      rw [hBidx, sub_add_cancel]
  have hj := hdown (d - j.val) (Nat.sub_le d j.val)
  have hsub : d - (d - j.val) = j.val := Nat.sub_sub_self (Nat.lt_succ_iff.mp j.isLt)
  simpa only [hsub, Fin.eta] using hj

theorem mapB_comp_mapBInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapB d K).comp (mapBInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ ?_ i
  · simp [mapB, mapBInv]
  · intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [AlgHom.comp_apply, mapBInv, mapB, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.lastCases_last, AlgHom.id_apply]
      have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
      rw [← hlast]
      simp only [Fin.cases_succ]
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [ite_eq_left le_rfl]
      · intro r _ hne
        have hlt : ¬ (Fin.last d : Fin (d + 1)).val ≤ r.val := by
          have := r.isLt; have hnv : r.val ≠ d := fun h => hne (Fin.ext h); simp; omega
        rw [ite_eq_right hlt]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro r
      simp only [AlgHom.comp_apply, mapBInv, mapB, MvPolynomial.aeval_X, Fin.cases_succ,
        Fin.lastCases_castSucc, map_sub, AlgHom.id_apply]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r.castSucc]
      · rw [ite_eq_left le_rfl, ite_eq_right (by simp), sub_zero]
      · intro x _ hne
        have hnv : x.val ≠ r.val := fun h => hne (Fin.ext h)
        by_cases hle : r.val + 1 ≤ x.val
        · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega), sub_self]
        · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp; omega), sub_self]
      · intro h; exact absurd (Finset.mem_univ _) h

private theorem mapBInv_comp_mapB (d : ℕ) (K : Type*) [CommRing K] :
    (mapBInv d K).comp (mapB d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  refine Fin.cases ?_ ?_ i
  · simp [mapB, mapBInv]
  · intro j
    simp only [AlgHom.comp_apply, mapB, MvPolynomial.aeval_X, Fin.cases_succ, map_sum,
      AlgHom.id_apply]
    have hterm (r : Fin (d + 1)) :
        mapBInv d K (if j.val ≤ r.val then MvPolynomial.X r.succ else 0) =
          if j.val ≤ r.val then mapBInv d K (MvPolynomial.X r.succ) else 0 := by
      split_ifs <;> simp
    simp_rw [hterm]
    exact mapBInv_sum_tail d K j

private theorem mapA_comp_mapAInv (d : ℕ) (K : Type*) [CommRing K] :
    (mapA d K).comp (mapAInv d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, mapAInv, MvPolynomial.aeval_X, AlgHom.id_apply]
  split_ifs with hi
  · rw [hi, map_sub, map_sum]
    simp only [mapA, MvPolynomial.aeval_X, ite_true]
    have hne (r : Fin d) : r.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp_rw [ite_eq_right (hne _)]
    rw [Fin.sum_univ_castSucc]
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    rw [hlast, add_sub_cancel_left]
  · simp [mapA, hi]

private theorem mapAInv_comp_mapA (d : ℕ) (K : Type*) [CommRing K] :
    (mapAInv d K).comp (mapA d K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, AlgHom.id_apply]
  split_ifs with hi
  · rw [hi, map_sum, Fin.sum_univ_castSucc]
    have hne (r : Fin d) : r.castSucc.succ ≠ Fin.last (d + 1) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    simp only [mapAInv, MvPolynomial.aeval_X, hlast, ite_true]
    simp_rw [ite_eq_right (hne _)]
    ring
  · simp [mapAInv, hi]

private theorem psiCyc_X_zero (d : ℕ) (K : Type*) [CommRing K] :
    psiCyc d K (MvPolynomial.X 0) = MvPolynomial.X 0 + MvPolynomial.X (0 : Fin (d + 1)).succ := by
  unfold psiCyc
  have h0ne : (0 : Fin (d + 2)) ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; simp at this
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_eq_right h0ne,
    phiPlain, Fin.cases_zero, map_add, map_sum]
  have hB0 : mapBInv d K (MvPolynomial.X 0) = MvPolynomial.X 0 := by simp [mapBInv]
  rw [hB0]
  congr 1
  have htail := mapBInv_sum_tail d K 0
  simpa only [Fin.val_zero, Nat.zero_le, ite_true] using htail

private theorem psiCyc_X_last (d : ℕ) (K : Type*) [CommRing K] :
    psiCyc d K (MvPolynomial.X (Fin.last (d + 1))) = MvPolynomial.X (0 : Fin (d + 1)).succ := by
  unfold psiCyc
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_true, map_sum]
  have hp (j : Fin (d + 1)) : phiPlain (d + 1) K (MvPolynomial.X j.succ) = MvPolynomial.X j.succ := by
    simp [phiPlain]
  simp_rw [hp]
  have htail := mapBInv_sum_tail d K 0
  simpa only [Fin.val_zero, Nat.zero_le, ite_true] using htail

private theorem psiCyc_X_mid (d : ℕ) (K : Type*) [CommRing K] (r : Fin d) :
    psiCyc d K (MvPolynomial.X r.castSucc.succ) =
      MvPolynomial.X r.castSucc.succ - MvPolynomial.X r.succ.succ := by
  unfold psiCyc
  have hne : r.castSucc.succ ≠ Fin.last (d + 1) := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp only [AlgHom.comp_apply, mapA, MvPolynomial.aeval_X, ite_eq_right hne,
    phiPlain, Fin.cases_succ, mapBInv, Fin.lastCases_castSucc]

/-- Target weight `W_targ(e') = ∑ i, (i.val - 1) * e' i = ∑ r : Fin d, (r + 1) * e'_{r+2}`. -/
def psiWtTarg {d : ℕ} (e' : Fin (d + 2) →₀ ℕ) : ℕ :=
  ∑ i : Fin (d + 2), (i.val - 1) * e' i

/-- Domain weight `W_dom(e) = ∑ r : Fin d, (r + 1) * e_{r+1}`. -/
def psiWtDom {d : ℕ} (e : Fin (d + 2) →₀ ℕ) : ℕ :=
  ∑ r : Fin d, (r.val + 1) * e r.castSucc.succ

private theorem psiWtTarg_eq_sum {d : ℕ} (e' : Fin (d + 2) →₀ ℕ) :
    psiWtTarg e' = ∑ r : Fin d, (r.val + 1) * e' r.succ.succ := by
  unfold psiWtTarg
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp

private theorem psiWtTarg_add {d : ℕ} (e₁ e₂ : Fin (d + 2) →₀ ℕ) :
    psiWtTarg (e₁ + e₂) = psiWtTarg e₁ + psiWtTarg e₂ := by
  simp only [psiWtTarg, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem psiWtTarg_single {d : ℕ} (i : Fin (d + 2)) (n : ℕ) :
    psiWtTarg (Finsupp.single i n) = (i.val - 1) * n := by
  simp [psiWtTarg, Finsupp.single_apply]

/-- Exact triangularity and diagonal binomial coefficient of `psiCyc`! -/
private theorem psiCyc_monomial_triangular {d : ℕ} (K : Type*) [CommRing K]
    (e e' : Fin (d + 2) →₀ ℕ) :
    ((psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 → psiWtTarg e' ≤ psiWtDom e) ∧
    (psiWtTarg e' = psiWtDom e →
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' ≠ 0 →
        (∀ r : Fin d, e' r.succ.succ = e r.castSucc.succ)) ∧
    ((∀ r : Fin d, e' r.succ.succ = e r.castSucc.succ) → grade e' = grade e →
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' =
        (-1 : K) ^ (∑ r : Fin d, e r.castSucc.succ) * (((e 0).choose (e' 0) : ℕ) : K)) := by
  classical
  let e1 : Fin (d + 2) := (0 : Fin (d + 1)).succ
  have hm : psiCyc d K (MvPolynomial.monomial e (1 : K)) =
      (MvPolynomial.X 0 + MvPolynomial.X e1) ^ (e 0) *
      (MvPolynomial.X e1) ^ (e (Fin.last (d + 1))) *
      ∏ r : Fin d, (MvPolynomial.X r.castSucc.succ +
        MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
    simp_rw [map_pow, psiCyc_X_zero, hlast, psiCyc_X_last, psiCyc_X_mid, sub_eq_add_neg]
    have hneg (r : Fin d) :
        -MvPolynomial.X (R := K) r.succ.succ = MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ := by
      simp
    simp_rw [hneg]
    ring
  -- Expand `(X 0 + X e1)^(e 0)` and the product over `Fin d` into explicit monomial sums.
  let Qbox : Finset (ℕ × (Fin d → ℕ)) :=
    Finset.range (e 0 + 1) ×ˢ Fintype.piFinset (fun r : Fin d => Finset.range (e r.castSucc.succ + 1))
  let expOf (p : ℕ × (Fin d → ℕ)) : Fin (d + 2) →₀ ℕ :=
    Finsupp.single 0 p.1 +
    Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) +
    ∑ r : Fin d, (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
      Finsupp.single r.succ.succ (p.2 r))
  let coeffOf (p : ℕ × (Fin d → ℕ)) : K :=
    (((e 0).choose p.1 : ℕ) : K) *
      ∏ r : Fin d, (-1 : K) ^ (p.2 r) * (((e r.castSucc.succ).choose (p.2 r) : ℕ) : K)
  have hexpand : psiCyc d K (MvPolynomial.monomial e (1 : K)) =
      ∑ p ∈ Qbox, MvPolynomial.monomial (expOf p) (coeffOf p) := by
    rw [hm]
    have h0 : (MvPolynomial.X (R := K) (0 : Fin (d + 2)) + MvPolynomial.X e1) ^ (e 0) =
        ∑ q ∈ Finset.range (e 0 + 1),
          MvPolynomial.monomial (Finsupp.single 0 q + Finsupp.single e1 (e 0 - q))
            (((e 0).choose q : ℕ) : K) := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, ← MvPolynomial.C_eq_natCast,
        mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    have hp (r : Fin d) :
        (MvPolynomial.X (R := K) r.castSucc.succ +
          MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ) =
        ∑ t ∈ Finset.range (e r.castSucc.succ + 1),
          MvPolynomial.monomial
            (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t) + Finsupp.single r.succ.succ t)
            ((-1 : K) ^ t * (((e r.castSucc.succ).choose t : ℕ) : K)) := by
      rw [add_comm (MvPolynomial.X (R := K) r.castSucc.succ), add_pow]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [mul_pow, ← map_pow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.C_eq_natCast]
      calc
        MvPolynomial.C ((-1 : K) ^ t) * MvPolynomial.monomial (Finsupp.single r.succ.succ t) 1 *
            MvPolynomial.monomial (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t)) 1 *
            MvPolynomial.C (((e r.castSucc.succ).choose t : ℕ) : K)
          = MvPolynomial.C ((-1 : K) ^ t * (((e r.castSucc.succ).choose t : ℕ) : K)) *
              (MvPolynomial.monomial (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t)) 1 *
                MvPolynomial.monomial (Finsupp.single r.succ.succ t) 1) := by
              rw [map_mul]; ring
        _ = _ := by
              rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    have hprod_sum :
        (∏ r : Fin d, (MvPolynomial.X (R := K) r.castSucc.succ +
          MvPolynomial.C (-1 : K) * MvPolynomial.X r.succ.succ) ^ (e r.castSucc.succ)) =
        ∑ t ∈ Fintype.piFinset (fun r : Fin d => Finset.range (e r.castSucc.succ + 1)),
          MvPolynomial.monomial
            (∑ r : Fin d, (Finsupp.single r.castSucc.succ (e r.castSucc.succ - t r) +
              Finsupp.single r.succ.succ (t r)))
            (∏ r : Fin d, (-1 : K) ^ (t r) * (((e r.castSucc.succ).choose (t r) : ℕ) : K)) := by
      simp_rw [hp]
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      -- Product of monomials = monomial of sum and product
      have hpm : ∀ (S : Finset (Fin d)) (f1 : Fin d → (Fin (d + 2) →₀ ℕ)) (f2 : Fin d → K),
          ∏ r ∈ S, MvPolynomial.monomial (f1 r) (f2 r) =
            MvPolynomial.monomial (∑ r ∈ S, f1 r) (∏ r ∈ S, f2 r) := by
        intro S f1 f2
        induction S using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
            MvPolynomial.monomial_mul_monomial]
      exact hpm Finset.univ _ _
    rw [h0, hprod_sum, MvPolynomial.X_pow_eq_monomial, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    congr 1
    dsimp only [expOf]
    rw [add_assoc (Finsupp.single 0 p.1), ← Finsupp.single_add]
  have hwt (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) :
      psiWtTarg (expOf p) = ∑ r : Fin d, (r.val * e r.castSucc.succ + p.2 r) := by
    have ht : ∀ r : Fin d, p.2 r ≤ e r.castSucc.succ := fun r =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    dsimp only [expOf]
    rw [psiWtTarg_add, psiWtTarg_add, psiWtTarg_single, psiWtTarg_single]
    have h0 : (0 : Fin (d + 2)).val - 1 = 0 := rfl
    have h1 : e1.val - 1 = 0 := rfl
    rw [h0, h1, zero_mul, zero_mul, add_zero, zero_add]
    have hsum_wt : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
        psiWtTarg (∑ r ∈ S, g r) = ∑ r ∈ S, psiWtTarg (g r) := by
      intro S g
      induction S using Finset.induction_on with
      | empty => simp [psiWtTarg]
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, psiWtTarg_add, ih]
    rw [hsum_wt]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [psiWtTarg_add, psiWtTarg_single, psiWtTarg_single]
    have hca : r.castSucc.succ.val - 1 = r.val := by simp
    have hsu : r.succ.succ.val - 1 = r.val + 1 := by simp
    rw [hca, hsu]
    have htr := ht r
    have hmul : r.val * (e r.castSucc.succ - p.2 r) + r.val * p.2 r = r.val * e r.castSucc.succ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel htr]
    have hmul2 : (r.val + 1) * p.2 r = r.val * p.2 r + p.2 r := by ring
    omega
  have hwt_le (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) : psiWtTarg (expOf p) ≤ psiWtDom e := by
    rw [hwt p hp, psiWtDom]
    refine Finset.sum_le_sum fun r _ => ?_
    have htr : p.2 r ≤ e r.castSucc.succ :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    rw [Nat.succ_mul]
    omega
  have hwt_eq_iff (p : ℕ × (Fin d → ℕ)) (hp : p ∈ Qbox) :
      psiWtTarg (expOf p) = psiWtDom e ↔ ∀ r : Fin d, p.2 r = e r.castSucc.succ := by
    have ht : ∀ r : Fin d, p.2 r ≤ e r.castSucc.succ := fun r =>
      Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) r))
    rw [hwt p hp, psiWtDom]
    constructor
    · intro heq r
      by_contra hne
      have hlt : r.val * e r.castSucc.succ + p.2 r < (r.val + 1) * e r.castSucc.succ := by
        have := ht r; rw [Nat.succ_mul]; omega
      have hle_all : ∀ r' ∈ (Finset.univ : Finset (Fin d)),
          r'.val * e r'.castSucc.succ + p.2 r' ≤ (r'.val + 1) * e r'.castSucc.succ := by
        intro r' _; have := ht r'; rw [Nat.succ_mul]; omega
      have hsum_lt := Finset.sum_lt_sum hle_all ⟨r, Finset.mem_univ r, hlt⟩
      omega
    · intro hall
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hall r]; ring
  have hexp_succ (p : ℕ × (Fin d → ℕ)) (ht_eq : ∀ r : Fin d, p.2 r = e r.castSucc.succ) :
      ∀ r : Fin d, expOf p r.succ.succ = e r.castSucc.succ := by
    intro r
    dsimp only [expOf]
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply]
    have h0 : Finsupp.single (0 : Fin (d + 2)) p.1 r.succ.succ = 0 :=
      Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)
    have h1 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) r.succ.succ = 0 := by
      refine Finsupp.single_eq_of_ne ?_
      intro heq; have := congrArg Fin.val heq; simp [e1] at this
    rw [h0, h1, add_zero, zero_add]
    have hsum_apply : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)) (i : Fin (d + 2)),
        (∑ x ∈ S, g x) i = ∑ x ∈ S, g x i := by
      intro S g i
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    rw [hsum_apply]
    have hterm (x : Fin d) :
        (Finsupp.single x.castSucc.succ (e x.castSucc.succ - p.2 x) +
          Finsupp.single x.succ.succ (p.2 x)) r.succ.succ =
        if x = r then e r.castSucc.succ else 0 := by
      rw [ht_eq x, Nat.sub_self, Finsupp.single_zero, zero_add, Finsupp.single_apply]
      by_cases hxr : x = r
      · subst hxr; simp
      · have hne : x.succ.succ ≠ r.succ.succ := fun h =>
          hxr (Fin.succ_injective _ (Fin.succ_injective _ h))
        rw [ite_eq_right hne, ite_eq_right hxr]
    simp_rw [hterm]
    simp
  have hcoeff_sum :
      (psiCyc d K (MvPolynomial.monomial e (1 : K))).coeff e' =
        ∑ p ∈ Qbox, if expOf p = e' then coeffOf p else 0 := by
    rw [hexpand, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun p _ => MvPolynomial.coeff_monomial _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hne
    rw [hcoeff_sum] at hne
    have hex : ∃ p ∈ Qbox, (if expOf p = e' then coeffOf p else 0) ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun p hp => h p hp)
    obtain ⟨p, hp, hpnz⟩ := hex
    have heq : expOf p = e' := by by_contra h; rw [ite_eq_right h] at hpnz; exact hpnz rfl
    rw [← heq]
    exact hwt_le p hp
  · intro hweq hne
    rw [hcoeff_sum] at hne
    have hex : ∃ p ∈ Qbox, (if expOf p = e' then coeffOf p else 0) ≠ 0 := by
      by_contra h; push Not at h; exact hne (Finset.sum_eq_zero fun p hp => h p hp)
    obtain ⟨p, hp, hpnz⟩ := hex
    have heq : expOf p = e' := by by_contra h; rw [ite_eq_right h] at hpnz; exact hpnz rfl
    have hteq : ∀ r : Fin d, p.2 r = e r.castSucc.succ :=
      (hwt_eq_iff p hp).mp (heq.symm ▸ hweq)
    intro r
    rw [← heq]
    exact hexp_succ p hteq r
  · intro htail hgrade
    rw [hcoeff_sum]
    have hweq : psiWtTarg e' = psiWtDom e := by
      rw [psiWtTarg_eq_sum, psiWtDom]
      refine Finset.sum_congr rfl fun r _ => by rw [htail r]
    by_cases hle0 : e' 0 ≤ e 0
    · let p0 : ℕ × (Fin d → ℕ) := (e' 0, fun r => e r.castSucc.succ)
      have hp0_mem : p0 ∈ Qbox := by
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle0), ?_⟩
        exact Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hp0_exp : expOf p0 = e' := by
        have hsucc : ∀ r : Fin d, expOf p0 r.succ.succ = e' r.succ.succ := fun r =>
          (hexp_succ p0 (fun _ => rfl) r).trans (htail r).symm
        have hzero : expOf p0 0 = e' 0 := by
          dsimp only [expOf, p0]
          have hsum0 : (∑ r : Fin d,
              (Finsupp.single r.castSucc.succ (e r.castSucc.succ - e r.castSucc.succ) +
                Finsupp.single r.succ.succ (e r.castSucc.succ))) 0 = 0 := by
            have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
              intro S g
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
            rw [hsa]
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
            Finsupp.single_eq_same]
          have h10 : Finsupp.single e1 (e 0 - e' 0 + e (Fin.last (d + 1))) 0 = 0 := by
            dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
          rw [h10, add_zero]
        have hgr : grade (expOf p0) = grade e' := by
          rw [hgrade]
          have hgs : grade (expOf p0) = e 0 + e (Fin.last (d + 1)) + ∑ r : Fin d, e r.castSucc.succ := by
            dsimp only [expOf, p0]
            have hga : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                grade (∑ x ∈ S, g x) = ∑ x ∈ S, grade (g x) := by
              intro S g
              induction S using Finset.induction_on with
              | empty => exact grade_zero
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, grade_add, ih]
            rw [grade_add, grade_add, grade_single, grade_single, hga]
            have ht (r : Fin d) :
                grade (Finsupp.single r.castSucc.succ (e r.castSucc.succ - e r.castSucc.succ) +
                  Finsupp.single r.succ.succ (e r.castSucc.succ)) = e r.castSucc.succ := by
              rw [Nat.sub_self, Finsupp.single_zero, zero_add, grade_single]
            simp_rw [ht]
            omega
          have hge : grade e = e 0 + e (Fin.last (d + 1)) + ∑ r : Fin d, e r.castSucc.succ := by
            unfold grade
            rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
            have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
            rw [hlast]; omega
          omega
        ext i
        refine Fin.cases hzero (fun i1 => ?_) i
        refine Fin.cases ?_ (fun r => hsucc r) i1
        have hge1 : grade (expOf p0) = expOf p0 0 + expOf p0 e1 + ∑ r : Fin d, expOf p0 r.succ.succ := by
          unfold grade; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; dsimp only [e1]; omega
        have hge2 : grade e' = e' 0 + e' e1 + ∑ r : Fin d, e' r.succ.succ := by
          unfold grade; rw [Fin.sum_univ_succ, Fin.sum_univ_succ]; dsimp only [e1]; omega
        have hsum_eq : ∑ r : Fin d, expOf p0 r.succ.succ = ∑ r : Fin d, e' r.succ.succ :=
          Finset.sum_congr rfl fun r _ => hsucc r
        change expOf p0 e1 = e' e1
        omega
      rw [Finset.sum_eq_single p0]
      · rw [ite_eq_left hp0_exp]
        dsimp only [coeffOf, p0]
        simp_rw [Nat.choose_self, Nat.cast_one, mul_one]
        rw [← Finset.prod_pow_eq_pow_sum, mul_comm]
      · intro p hp hpne
        rw [ite_eq_right]
        intro hexp
        have hteq : ∀ r : Fin d, p.2 r = e r.castSucc.succ :=
          (hwt_eq_iff p hp).mp (hexp.symm ▸ hweq)
        have hq0 : p.1 = e' 0 := by
          have h0 : expOf p 0 = e' 0 := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) hexp
          have hsum0 : (∑ r : Fin d,
              (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
                Finsupp.single r.succ.succ (p.2 r))) 0 = 0 := by
            have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
                (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
              intro S g
              induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
            rw [hsa]
            refine Finset.sum_eq_zero fun r _ => ?_
            simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
          dsimp only [expOf] at h0
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
            Finsupp.single_eq_same] at h0
          have h10 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) 0 = 0 := by
            dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
          rw [h10, add_zero] at h0
          exact h0
        exact hpne (Prod.ext hq0 (funext hteq))
      · intro h; exact absurd hp0_mem h
    · have hgt : e 0 < e' 0 := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [ite_eq_right]
      intro hexp
      have hqle : p.1 ≤ e 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
      have h0 : expOf p 0 = e' 0 := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) hexp
      have hsum0 : (∑ r : Fin d,
          (Finsupp.single r.castSucc.succ (e r.castSucc.succ - p.2 r) +
            Finsupp.single r.succ.succ (p.2 r))) 0 = 0 := by
        have hsa : ∀ (S : Finset (Fin d)) (g : Fin d → (Fin (d + 2) →₀ ℕ)),
            (∑ x ∈ S, g x) 0 = ∑ x ∈ S, g x 0 := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
        rw [hsa]
        refine Finset.sum_eq_zero fun r _ => ?_
        simp [Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
      dsimp only [expOf] at h0
      rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_add, Pi.add_apply, hsum0, add_zero,
        Finsupp.single_eq_same] at h0
      have h10 : Finsupp.single e1 (e 0 - p.1 + e (Fin.last (d + 1))) 0 = 0 := by
        dsimp only [e1]; exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm
      rw [h10, add_zero] at h0
      omega

/-- Build domain exponent `(e0, tau_0, ..., tau_{d-1}, eD)` from `(e0, tau, eD)`. -/
def mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) : Fin (d + 2) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons e0 (Fin.snoc tau eD))

/-- Build target exponent `(e0, e1, tau_0, ..., tau_{d-1})` from `(e0, e1, tau)`. -/
def mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) : Fin (d + 2) →₀ ℕ :=
  mkExpTail e0 e1 tau

private theorem mkDomExp_zero {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    mkDomExp e0 eD tau 0 = e0 := by simp [mkDomExp]

private theorem mkDomExp_mid {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) (r : Fin d) :
    mkDomExp e0 eD tau r.castSucc.succ = tau r := by
  simp [mkDomExp, Fin.cons_succ, Fin.snoc_castSucc]

private theorem mkDomExp_last {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    mkDomExp e0 eD tau (Fin.last (d + 1)) = eD := by
  have hlast : Fin.last (d + 1) = (Fin.last d : Fin (d + 1)).succ := Fin.ext rfl
  rw [hlast]
  simp [mkDomExp]

private theorem grade_mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    grade (mkDomExp e0 eD tau) = e0 + eD + vecW tau := by
  unfold grade vecW
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, mkDomExp_zero]
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast, mkDomExp_last]
  have hmid : (∑ r : Fin d, mkDomExp e0 eD tau r.castSucc.succ) = ∑ r : Fin d, tau r :=
    Finset.sum_congr rfl fun r _ => mkDomExp_mid e0 eD tau r
  rw [hmid]; omega

private theorem jetIdx_mkDomExp {d : ℕ} (e0 eD : ℕ) (tau : Fin d → ℕ) :
    jetIdx (mkDomExp e0 eD tau) = vecV tau + (d + 1) * eD := by
  rw [jetIdx_eq_sum_succ, Fin.sum_univ_castSucc]
  have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
  rw [hlast, mkDomExp_last]
  have hmid : (∑ r : Fin d, (r.castSucc.val + 1) * mkDomExp e0 eD tau r.castSucc.succ) =
      vecV tau := by
    unfold vecV
    refine Finset.sum_congr rfl fun r _ => by rw [mkDomExp_mid]; rfl
  rw [hmid]; simp

private theorem grade_mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) :
    grade (mkTargExp e0 e1 tau) = e0 + e1 + vecW tau := by
  unfold mkTargExp
  rw [grade_eq_add_tailWeight, expTail_mkExpTail, mkExpTail_zero, mkExpTail_one]
  rfl

private theorem jetIdx_mkTargExp {d : ℕ} (e0 e1 : ℕ) (tau : Fin d → ℕ) :
    jetIdx (mkTargExp e0 e1 tau) = e1 + vecV tau + vecW tau := by
  unfold mkTargExp
  rw [jetIdx_eq_add_tailIdx, expTail_mkExpTail, mkExpTail_one]
  unfold tailIdx vecV vecW
  have hsplit : (∑ r : Fin d, (r.val + 2) * tau r) =
      (∑ r : Fin d, (r.val + 1) * tau r) + ∑ r : Fin d, tau r := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring
  omega

/-- Full `lo = 0` domain set `{e | grade e = s ∧ jetIdx e ≤ J}`. -/
def domZeroSet (d J s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  blockDomExp (d + 1) J s J

/-- Full `lo = 0` target set `{e' | grade e' = s ∧ jetIdx e' + (d + 2) * e' 0 < Tlim}`. -/
def targZeroSet (d Tlim s : ℕ) : Finset (Fin (d + 2) →₀ ℕ) :=
  (homogExp (d + 1) s).filter fun e' => jetIdx e' + (d + 2) * e' 0 < Tlim

private theorem mem_domZeroSet {d J s : ℕ} {e : Fin (d + 2) →₀ ℕ} :
    e ∈ domZeroSet d J s ↔ grade e = s ∧ jetIdx e ≤ J := by
  unfold domZeroSet
  rw [mem_blockDomExp, Nat.sub_self]
  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩

private theorem mem_targZeroSet {d Tlim s : ℕ} {e' : Fin (d + 2) →₀ ℕ} :
    e' ∈ targZeroSet d Tlim s ↔ grade e' = s ∧ jetIdx e' + (d + 2) * e' 0 < Tlim := by
  unfold targZeroSet
  rw [Finset.mem_filter, mem_homogExp]

/-- Core `Psi_cyc` rank lower bound on `(targZeroSet d Tlim s, domZeroSet d J s)`:
for every `tau`, we get `min(|dom(tau)|, |targ(tau)|)` linearly independent columns! -/
private theorem psiCyc_zero_rank_ge (d J Tlim s : ℕ) (K : Type*) [Field K] :
    (∑ tau ∈ boundedBox d s,
      min (if vecW tau ≤ s ∧ vecV tau ≤ J then
            min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0)
          (if vecW tau ≤ s ∧ s + vecV tau < Tlim then
            min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0)) ≤
      (algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
  classical
  let domCnt (tau : Fin d → ℕ) : ℕ :=
    if vecW tau ≤ s ∧ vecV tau ≤ J then
      min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0
  let targCnt (tau : Fin d → ℕ) : ℕ :=
    if vecW tau ≤ s ∧ s + vecV tau < Tlim then
      min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0
  let rOf (tau : Fin d → ℕ) : ℕ := min (domCnt tau) (targCnt tau)
  let Active : Finset (Fin d → ℕ) := (boundedBox d s).filter fun tau => 0 < rOf tau
  let Idx := Σ tau : Active, Fin (rOf tau.1)
  have hActive_prop (tau : Active) :
      vecW tau.1 ≤ s ∧ vecV tau.1 ≤ J ∧ s + vecV tau.1 < Tlim ∧
      rOf tau.1 ≤ s - vecW tau.1 + 1 ∧
      (d + 1) * (rOf tau.1 - 1) ≤ J - vecV tau.1 ∧
      (d + 1) * (rOf tau.1 - 1) ≤ Tlim - s - 1 - vecV tau.1 := by
    have hpos : 0 < rOf tau.1 := (Finset.mem_filter.mp tau.2).2
    have hdp : 0 < domCnt tau.1 := lt_of_lt_of_le hpos (min_le_left _ _)
    have htp : 0 < targCnt tau.1 := lt_of_lt_of_le hpos (min_le_right _ _)
    have hd_cond : vecW tau.1 ≤ s ∧ vecV tau.1 ≤ J := by
      by_contra h; dsimp only [domCnt] at hdp; rw [ite_eq_right h] at hdp; omega
    have ht_cond : vecW tau.1 ≤ s ∧ s + vecV tau.1 < Tlim := by
      by_contra h; dsimp only [targCnt] at htp; rw [ite_eq_right h] at htp; omega
    have hd_eq : domCnt tau.1 = min (s - vecW tau.1) ((J - vecV tau.1) / (d + 1)) + 1 := by
      dsimp only [domCnt]; rw [ite_eq_left hd_cond]
    have ht_eq : targCnt tau.1 = min (s - vecW tau.1) ((Tlim - s - 1 - vecV tau.1) / (d + 1)) + 1 := by
      dsimp only [targCnt]; rw [ite_eq_left ht_cond]
    have hr1 : rOf tau.1 - 1 ≤ s - vecW tau.1 := by
      have h1 : rOf tau.1 ≤ domCnt tau.1 := min_le_left _ _
      rw [hd_eq] at h1; omega
    have hr2 : rOf tau.1 - 1 ≤ (J - vecV tau.1) / (d + 1) := by
      have h1 : rOf tau.1 ≤ domCnt tau.1 := min_le_left _ _
      rw [hd_eq] at h1; omega
    have hr3 : rOf tau.1 - 1 ≤ (Tlim - s - 1 - vecV tau.1) / (d + 1) := by
      have h1 : rOf tau.1 ≤ targCnt tau.1 := min_le_right _ _
      rw [ht_eq] at h1; omega
    have hmul2 := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hr2
    have hmul3 := (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mp hr3
    refine ⟨hd_cond.1, hd_cond.2, ht_cond.2, by omega, by rw [Nat.mul_comm]; exact hmul2,
      by rw [Nat.mul_comm]; exact hmul3⟩
  -- For slice `tau`, domain columns take `eD = r - 1 - j` (so `e0 = v0 + j`), target rows take `e'0 = i`.
  let domVec (x : Idx) : domZeroSet d J s :=
    let tau := x.1.1
    let r := rOf tau
    let t := s - vecW tau
    let eD := r - 1 - x.2.val
    let e0 := t - eD
    ⟨mkDomExp e0 eD tau, by
      obtain ⟨hw, hv, _, hr_t, hr_J, _⟩ := hActive_prop x.1
      have hj := x.2.isLt
      rw [mem_domZeroSet, grade_mkDomExp, jetIdx_mkDomExp]
      have hmul : (d + 1) * eD ≤ (d + 1) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
      dsimp only [e0, t, eD, r, tau] at hr_t hr_J hmul ⊢
      exact ⟨by omega, by omega⟩⟩
  let targVec (tau : Active) (i : Fin (rOf tau.1)) : targZeroSet d Tlim s :=
    let t := s - vecW tau.1
    ⟨mkTargExp i.val (t - i.val) tau.1, by
      obtain ⟨hw, _, htlim, hr_t, _, hr_T⟩ := hActive_prop tau
      have hi := i.isLt
      rw [mem_targZeroSet, grade_mkTargExp, jetIdx_mkTargExp]
      have hmul : (d + 1) * i.val ≤ (d + 1) * (rOf tau.1 - 1) := Nat.mul_le_mul_left _ (by omega)
      have hmul2 : (d + 2) * i.val = (d + 1) * i.val + i.val := by ring
      refine ⟨by dsimp only [t]; omega, ?_⟩
      dsimp only [mkTargExp]; rw [mkExpTail_zero]
      dsimp only [t]; omega⟩
  let M := algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)
  let fam (x : Idx) : (domZeroSet d J s → K) := fun c => if c = domVec x then 1 else 0
  have hli : LinearIndependent K (fun x : Idx => M.mulVec (fam x)) := by
    apply (Fintype.linearIndependent_iff (R := K)).mpr
    intro c hc
    by_contra hne
    push Not at hne
    let Supp : Finset Active :=
      Finset.univ.filter fun tau : Active => ∃ j : Fin (rOf tau.1), c ⟨tau, j⟩ ≠ 0
    have hSupp_ne : Supp.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hx⟩⟩
    obtain ⟨tau0, htau0_mem, htau0_max⟩ :=
      Finset.exists_max_image Supp (fun tau : Active => vecV tau.1) hSupp_ne
    let r0 := rOf tau0.1
    let t0 := s - vecW tau0.1
    let v0 := t0 - (r0 - 1)
    let sgn0 : K := (-1 : K) ^ (vecW tau0.1)
    have hmul0 : (pascalMatrix K v0 r0).mulVec (fun j => c ⟨tau0, j⟩) = 0 := by
      funext i
      have hcoord : (∑ x : Idx, c x • M.mulVec (fam x)) (targVec tau0 i) = 0 := by
        rw [hc]; rfl
      rw [Finset.sum_apply] at hcoord
      have hterm (x : Idx) :
          (c x • M.mulVec (fam x)) (targVec tau0 i) =
            c x * M (targVec tau0 i) (domVec x) := by
        simp [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, fam]
      simp_rw [hterm] at hcoord
      have hother (x : Idx) (hxne : x.1 ≠ tau0) :
          c x * M (targVec tau0 i) (domVec x) = 0 := by
        by_cases hcx : c x = 0
        · rw [hcx, zero_mul]
        · suffices hz : M (targVec tau0 i) (domVec x) = 0 by rw [hz, mul_zero]
          by_contra hnz
          obtain ⟨hle, heq_tail, _⟩ := psiCyc_monomial_triangular K (domVec x).1 (targVec tau0 i).1
          have hwt_le := hle hnz
          have hwtT : psiWtTarg (targVec tau0 i).1 = vecV tau0.1 := by
            rw [psiWtTarg_eq_sum]; unfold vecV
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [targVec, mkTargExp]
            have h1 := congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            change (r.val + 1) * mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1 r.succ.succ = _
            rw [show mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1 r.succ.succ = tau0.1 r from h1]
          have hwtD : psiWtDom (domVec x).1 = vecV x.1.1 := by
            unfold psiWtDom vecV
            refine Finset.sum_congr rfl fun r _ => by dsimp only [domVec]; rw [mkDomExp_mid]
          rw [hwtT, hwtD] at hwt_le
          have hmax := htau0_max x.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, hcx⟩)
          have hweq : psiWtTarg (targVec tau0 i).1 = psiWtDom (domVec x).1 := by omega
          have htail_eq := heq_tail hweq hnz
          have htau_eq : tau0.1 = x.1.1 := by
            funext r
            have h1 := htail_eq r
            have hL : (targVec tau0 i).1 r.succ.succ = tau0.1 r :=
              congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            have hR : (domVec x).1 r.castSucc.succ = x.1.1 r := mkDomExp_mid _ _ _ r
            rw [hL, hR] at h1; exact h1
          exact hxne (Subtype.ext htau_eq.symm)
      rw [Fintype.sum_sigma, Finset.sum_eq_single tau0] at hcoord
      · have hdiag (j : Fin r0) :
            M (targVec tau0 i) (domVec ⟨tau0, j⟩) = sgn0 * pascalMatrix K v0 r0 i j := by
          obtain ⟨_, _, hcoeff⟩ := psiCyc_monomial_triangular K (domVec ⟨tau0, j⟩).1 (targVec tau0 i).1
          have htail : ∀ r : Fin d, (targVec tau0 i).1 r.succ.succ = (domVec ⟨tau0, j⟩).1 r.castSucc.succ := by
            intro r
            have hL : (targVec tau0 i).1 r.succ.succ = tau0.1 r :=
              congrFun (expTail_mkExpTail i.val (s - vecW tau0.1 - i.val) tau0.1) r
            have hR : (domVec ⟨tau0, j⟩).1 r.castSucc.succ = tau0.1 r := mkDomExp_mid _ _ _ r
            rw [hL, hR]
          have hgr : grade (targVec tau0 i).1 = grade (domVec ⟨tau0, j⟩).1 := by
            rw [(mem_targZeroSet.mp (targVec tau0 i).2).1, (mem_domZeroSet.mp (domVec ⟨tau0, j⟩).2).1]
          change (psiCyc d K (MvPolynomial.monomial (domVec ⟨tau0, j⟩).1 1)).coeff (targVec tau0 i).1 = _
          rw [hcoeff htail hgr]
          have hsumW : (∑ r : Fin d, (domVec ⟨tau0, j⟩).1 r.castSucc.succ) = vecW tau0.1 := by
            unfold vecW; refine Finset.sum_congr rfl fun r _ => mkDomExp_mid _ _ _ r
          have h0D : (domVec ⟨tau0, j⟩).1 0 = v0 + j.val := by
            dsimp only [domVec]; rw [mkDomExp_zero]
            obtain ⟨_, _, _, hr_t, _, _⟩ := hActive_prop tau0
            have hj := j.isLt
            dsimp only [v0, t0, r0] at hr_t ⊢; omega
          have h0T : (targVec tau0 i).1 0 = i.val := mkExpTail_zero _ _ _
          rw [hsumW, h0D, h0T]
          rfl
        simp_rw [hdiag] at hcoord
        have hfact : sgn0 * (pascalMatrix K v0 r0).mulVec (fun j => c ⟨tau0, j⟩) i = 0 := by
          rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
          rw [← hcoord]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsgn_ne : sgn0 ≠ 0 := by
          dsimp only [sgn0]; exact pow_ne_zero _ (by norm_num)
        exact (mul_eq_zero.mp hfact).resolve_left hsgn_ne
      · intro tau _ hne
        exact Finset.sum_eq_zero fun j _ => hother ⟨tau, j⟩ hne
      · intro h; exact absurd (Finset.mem_univ tau0) h
    have hzero := pascalMatrix_mulVec_injective K v0 r0 (hmul0.trans (Matrix.mulVec_zero _).symm)
    obtain ⟨j0, hj0⟩ := (Finset.mem_filter.mp htau0_mem).2
    exact hj0 (congrFun hzero j0)
  have hcard : Fintype.card Idx ≤ M.rank := by
    let vecR (x : Idx) : LinearMap.range M.mulVecLin := ⟨M.mulVec (fam x), ⟨fam x, rfl⟩⟩
    have hliR : LinearIndependent K vecR := by
      apply (Fintype.linearIndependent_iff (R := K)).mpr
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli c
      have := congrArg Subtype.val hc
      simpa [Submodule.coe_sum, vecR] using this
    exact hliR.fintype_card_le_finrank
  have hsum : Fintype.card Idx = ∑ tau ∈ boundedBox d s, rOf tau := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort Active rOf]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun tau htau hnot => ?_
    have : ¬ 0 < rOf tau := fun h => hnot (Finset.mem_filter.mpr ⟨htau, h⟩)
    omega
  rwa [hsum] at hcard

/-- Exact cardinality of `domZeroSet d J s` as sum of slice counts. -/
private theorem domZeroSet_card_eq (d J s : ℕ) :
    (domZeroSet d J s).card =
      ∑ tau ∈ boundedBox d s,
        if vecW tau ≤ s ∧ vecV tau ≤ J then
          min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0 := by
  classical
  have hbi : (domZeroSet d J s).card =
      ((boundedBox d s).sigma fun tau =>
        Finset.range (if vecW tau ≤ s ∧ vecV tau ≤ J then
          min (s - vecW tau) ((J - vecV tau) / (d + 1)) + 1 else 0)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkDomExp (s - vecW x.1 - x.2) x.2 x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hx2 := Finset.mem_range.mp hx.2
      have hcond : vecW x.1 ≤ s ∧ vecV x.1 ≤ J := by
        by_contra h; rw [ite_eq_right h] at hx2; omega
      obtain ⟨hw1, hv1⟩ := hcond
      rw [ite_eq_left ⟨hw1, hv1⟩] at hx2
      have hle1 : x.2 ≤ s - vecW x.1 := by omega
      have hle2 : x.2 ≤ (J - vecV x.1) / (d + 1) := by omega
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp hle2
      rw [mem_domZeroSet, grade_mkDomExp, jetIdx_mkDomExp]
      rw [Nat.mul_comm] at hmul
      exact ⟨by omega, by omega⟩
    · intro x1 hx1 x2 hx2 heq
      have htau : x1.1 = x2.1 := by
        funext r
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f r.castSucc.succ) heq
        rwa [mkDomExp_mid, mkDomExp_mid] at this
      have heD : x1.2 = x2.2 := by
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f (Fin.last (d + 1))) heq
        rwa [mkDomExp_last, mkDomExp_last] at this
      exact Sigma.ext htau (heq_of_eq heD)
    · intro e he
      obtain ⟨hs, hJ⟩ := mem_domZeroSet.mp he
      let tau : Fin d → ℕ := fun r => e r.castSucc.succ
      let eD : ℕ := e (Fin.last (d + 1))
      have he_eq : mkDomExp (s - vecW tau - eD) eD tau = e := by
        have hgr : grade e = e 0 + eD + vecW tau := by
          unfold grade vecW
          rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast]; dsimp only [eD, tau]; omega
        ext i
        refine Fin.cases ?_ (fun i1 => ?_) i
        · rw [mkDomExp_zero]; omega
        · refine Fin.lastCases ?_ (fun r => mkDomExp_mid _ _ _ r) i1
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast, mkDomExp_last]
      have hgr : e 0 + eD + vecW tau = s := by
        have h1 := grade_mkDomExp (s - vecW tau - eD) eD tau
        have h2 : grade e = e 0 + eD + vecW tau := by
          unfold grade vecW; rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
          have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.ext rfl
          rw [hlast]; dsimp only [eD, tau]; omega
        omega
      have hji : vecV tau + (d + 1) * eD ≤ J := by
        rw [← jetIdx_mkDomExp (s - vecW tau - eD) eD tau, he_eq]; exact hJ
      have hw_tau : vecW tau ≤ s := by omega
      have hv_tau : vecV tau ≤ J := by omega
      refine ⟨⟨tau, eD⟩, Finset.mem_sigma.mpr ⟨mem_boundedBox_of_vecW_le hw_tau, ?_⟩, he_eq⟩
      dsimp only
      rw [Finset.mem_range, ite_eq_left ⟨hw_tau, hv_tau⟩, Nat.lt_succ_iff, le_min_iff,
        Nat.le_div_iff_mul_le (by omega : 0 < d + 1), Nat.mul_comm eD (d + 1)]
      exact ⟨by omega, by omega⟩
  rw [hbi, Finset.card_sigma]
  simp only [Finset.card_range]

/-- Exact cardinality of `targZeroSet d Tlim s` as sum of slice counts. -/
private theorem targZeroSet_card_eq (d Tlim s : ℕ) :
    (targZeroSet d Tlim s).card =
      ∑ tau ∈ boundedBox d s,
        if vecW tau ≤ s ∧ s + vecV tau < Tlim then
          min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0 := by
  classical
  have hbi : (targZeroSet d Tlim s).card =
      ((boundedBox d s).sigma fun tau =>
        Finset.range (if vecW tau ≤ s ∧ s + vecV tau < Tlim then
          min (s - vecW tau) ((Tlim - s - 1 - vecV tau) / (d + 1)) + 1 else 0)).card := by
    symm
    refine Finset.card_bij
      (fun x _ => mkTargExp x.2 (s - vecW x.1 - x.2) x.1) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hx2 := Finset.mem_range.mp hx.2
      have hcond : vecW x.1 ≤ s ∧ s + vecV x.1 < Tlim := by
        by_contra h; rw [ite_eq_right h] at hx2; omega
      obtain ⟨hw1, hv1⟩ := hcond
      rw [ite_eq_left ⟨hw1, hv1⟩] at hx2
      have hle1 : x.2 ≤ s - vecW x.1 := by omega
      have hle2 : x.2 ≤ (Tlim - s - 1 - vecV x.1) / (d + 1) := by omega
      have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < d + 1)).mp hle2
      have hmul2 : (d + 2) * x.2 = (d + 1) * x.2 + x.2 := by ring
      rw [mem_targZeroSet, grade_mkTargExp, jetIdx_mkTargExp]
      dsimp only [mkTargExp]; rw [mkExpTail_zero]
      rw [Nat.mul_comm] at hmul
      exact ⟨by omega, by omega⟩
    · intro x1 _ x2 _ heq
      have htau : x1.1 = x2.1 := by
        funext r
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f r.succ.succ) heq
        have h1 : mkTargExp x1.2 (s - vecW x1.1 - x1.2) x1.1 r.succ.succ = x1.1 r :=
          congrFun (expTail_mkExpTail _ _ _) r
        have h2 : mkTargExp x2.2 (s - vecW x2.1 - x2.2) x2.1 r.succ.succ = x2.1 r :=
          congrFun (expTail_mkExpTail _ _ _) r
        rwa [h1, h2] at this
      have he0 : x1.2 = x2.2 := by
        have := congrArg (fun f : Fin (d + 2) →₀ ℕ => f 0) heq
        dsimp only [mkTargExp] at this
        rwa [mkExpTail_zero, mkExpTail_zero] at this
      exact Sigma.ext htau (heq_of_eq he0)
    · intro e' he'
      obtain ⟨hs, hT⟩ := mem_targZeroSet.mp he'
      let tau : Fin d → ℕ := expTail e'
      let e0 : ℕ := e' 0
      have hgr : e0 + e' 1 + vecW tau = s := by
        have := grade_eq_add_tailWeight e'
        have hwt : vecW tau = tailWeight (expTail e') := rfl
        dsimp only [e0]; omega
      have he'_eq : mkTargExp e0 (s - vecW tau - e0) tau = e' := by
        have hsub : s - vecW tau - e0 = e' 1 := by omega
        rw [hsub]; exact mkExpTail_eta e'
      have hji : jetIdx e' = e' 1 + vecV tau + vecW tau := by
        conv_lhs => rw [← he'_eq, jetIdx_mkTargExp]
        omega
      have hmul2 : (d + 2) * e0 = (d + 1) * e0 + e0 := by ring
      have hw_tau : vecW tau ≤ s := by omega
      have hT' : jetIdx e' + (d + 2) * e0 < Tlim := hT
      have hv_tau : s + vecV tau < Tlim := by omega
      refine ⟨⟨tau, e0⟩, Finset.mem_sigma.mpr ⟨mem_boundedBox_of_vecW_le hw_tau, ?_⟩, he'_eq⟩
      dsimp only
      rw [Finset.mem_range, ite_eq_left ⟨hw_tau, hv_tau⟩, Nat.lt_succ_iff, le_min_iff,
        Nat.le_div_iff_mul_le (by omega : 0 < d + 1), Nat.mul_comm e0 (d + 1)]
      exact ⟨by omega, by omega⟩
  rw [hbi, Finset.card_sigma]
  simp only [Finset.card_range]

/-- Helper: if `(MvPolynomial.X i).coeff d' ≠ 0`, then `d' = Finsupp.single i 1`. -/
theorem coeff_X_ne_zero {D : ℕ} {K : Type*} [CommRing K]
    (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ)
    (h : (MvPolynomial.X (R := K) i).coeff d' ≠ 0) : d' = Finsupp.single i 1 := by
  rw [MvPolynomial.coeff_X] at h
  by_contra hne
  exact h (ite_eq_right (Ne.symm hne))

/-- Support properties of `mapA`, `mapAInv`, `mapB`, `mapBInv`, `phiPlain`, `phiPlainInv`. -/
private theorem mapA_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapA d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapA d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i d' hd'
    simp only [mapA, MvPolynomial.aeval_X] at hd'
    split_ifs at hd' with hi
    · rw [MvPolynomial.coeff_sum] at hd'
      have hex : ∃ j : Fin (d + 1), (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
      obtain ⟨j, hj⟩ := hex
      rw [coeff_X_ne_zero j.succ d' hj, grade_single, jetIdx_single, mul_one, hi]
      exact ⟨rfl, by simp; omega⟩
    · rw [coeff_X_ne_zero i d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (mapA d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapA d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

private theorem mapAInv_grade_jetIdx (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapAInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e' ≤ jetIdx e := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapAInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ jetIdx d' ≤ i.val := by
    intro i d' hd'
    simp only [mapAInv, MvPolynomial.aeval_X] at hd'
    split_ifs at hd' with hi
    · rw [MvPolynomial.coeff_sub] at hd'
      by_cases h1 : (MvPolynomial.X (R := K) (Fin.last (d + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one, hi]
        exact ⟨rfl, le_rfl⟩
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ r : Fin d, (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
        obtain ⟨r, hr⟩ := hex
        rw [coeff_X_ne_zero _ d' hr, grade_single, jetIdx_single, mul_one, hi]
        exact ⟨rfl, by simp⟩
    · rw [coeff_X_ne_zero i d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (mapAInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_anti_of_vars (mapAInv d K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

theorem mapB_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapB d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' ∧ e' 0 = e 0 := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapB d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapB, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · intro d' hd'
      simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
      have hex : ∃ r : Fin (d + 1),
          (if j.val ≤ r.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
        by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
      obtain ⟨r, hr⟩ := hex
      split_ifs at hr with hle
      · rw [coeff_X_ne_zero r.succ d' hr, grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp; omega⟩
      · simp at hr
  refine ⟨homog_support_of_vars (mapB d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (mapB d K) (fun i d' h => (hvar i d' h).2) e e' hne,
    e0_eq_of_vars (mapB d K) (by simp [mapB]) ?_ e e' hne⟩
  intro j d' hd'
  simp only [mapB, MvPolynomial.aeval_X, Fin.cases_succ, MvPolynomial.coeff_sum] at hd'
  have hex : ∃ r : Fin (d + 1),
      (if j.val ≤ r.val then MvPolynomial.X (R := K) r.succ else 0).coeff d' ≠ 0 := by
    by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun r _ => h r)
  obtain ⟨r, hr⟩ := hex
  split_ifs at hr with hle
  · rw [coeff_X_ne_zero r.succ d' hr, Finsupp.single_eq_of_ne (Fin.succ_ne_zero r).symm]
  · simp at hr

theorem mapBInv_grade_jetIdx_e0 (d : ℕ) (K : Type*) [CommRing K] (e e' : Fin (d + 2) →₀ ℕ)
    (hne : (mapBInv d K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' ∧ e' 0 = e 0 := by
  have hvar : ∀ (i : Fin (d + 2)) (d' : Fin (d + 2) →₀ ℕ),
      (mapBInv d K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      rw [coeff_X_ne_zero 0 d' hd', grade_single, jetIdx_single]; simp
    · refine Fin.lastCases ?_ (fun r => ?_) j
      · intro d' hd'
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last] at hd'
        rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
        exact ⟨rfl, by simp⟩
      · intro d' hd'
        simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc,
          MvPolynomial.coeff_sub] at hd'
        by_cases h1 : (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0
        · rw [coeff_X_ne_zero _ d' h1, grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, le_rfl⟩
        · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
          rw [coeff_X_ne_zero _ d' hd', grade_single, jetIdx_single, mul_one]
          exact ⟨rfl, by simp⟩
  refine ⟨homog_support_of_vars (mapBInv d K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (mapBInv d K) (fun i d' h => (hvar i d' h).2) e e' hne,
    e0_eq_of_vars (mapBInv d K) (by simp [mapBInv]) ?_ e e' hne⟩
  intro j
  refine Fin.lastCases ?_ (fun r => ?_) j
  · intro d' hd'
    simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_last] at hd'
    rw [coeff_X_ne_zero _ d' hd']
    exact Finsupp.single_eq_of_ne (by intro hc; have := congrArg Fin.val hc; simp at this)
  · intro d' hd'
    simp only [mapBInv, MvPolynomial.aeval_X, Fin.cases_succ, Fin.lastCases_castSucc,
      MvPolynomial.coeff_sub] at hd'
    by_cases h1 : (MvPolynomial.X (R := K) r.castSucc.succ).coeff d' ≠ 0
    · rw [coeff_X_ne_zero _ d' h1, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]
    · push Not at h1; rw [h1, zero_sub, neg_ne_zero] at hd'
      rw [coeff_X_ne_zero _ d' hd', Finsupp.single_eq_of_ne (Fin.succ_ne_zero _).symm]

theorem phiPlain_grade_jetIdx (D : ℕ) (K : Type*) [CommRing K] (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (phiPlain D K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' := by
  have hvar : ∀ (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ),
      (phiPlain D K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_zero] at hd'
      change (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' +
        (∑ j : Fin D, MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 at hd'
      refine ⟨?_, by simp⟩
      by_cases h1 : (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero 0 d' h1, grade_single]
      · push Not at h1; rw [h1, zero_add, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ j : Fin D, (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
        obtain ⟨j, hj⟩ := hex
        rw [coeff_X_ne_zero j.succ d' hj, grade_single]
    · intro d' hd'
      simp only [phiPlain, MvPolynomial.aeval_X, Fin.cases_succ] at hd'
      rw [coeff_X_ne_zero j.succ d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (phiPlain D K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (phiPlain D K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

theorem phiPlainInv_grade_jetIdx (D : ℕ) (K : Type*) [CommRing K] (e e' : Fin (D + 1) →₀ ℕ)
    (hne : (phiPlainInv D K (MvPolynomial.monomial e 1)).coeff e' ≠ 0) :
    grade e' = grade e ∧ jetIdx e ≤ jetIdx e' := by
  have hvar : ∀ (i : Fin (D + 1)) (d' : Fin (D + 1) →₀ ℕ),
      (phiPlainInv D K (MvPolynomial.X i)).coeff d' ≠ 0 → grade d' = 1 ∧ i.val ≤ jetIdx d' := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · intro d' hd'
      simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_zero, MvPolynomial.coeff_sub] at hd'
      refine ⟨?_, by simp⟩
      by_cases h1 : (MvPolynomial.X (R := K) (0 : Fin (D + 1))).coeff d' ≠ 0
      · rw [coeff_X_ne_zero 0 d' h1, grade_single]
      · push Not at h1; rw [h1, zero_sub, neg_ne_zero, MvPolynomial.coeff_sum] at hd'
        have hex : ∃ j : Fin D, (MvPolynomial.X (R := K) j.succ).coeff d' ≠ 0 := by
          by_contra h; push Not at h; exact hd' (Finset.sum_eq_zero fun j _ => h j)
        obtain ⟨j, hj⟩ := hex
        rw [coeff_X_ne_zero j.succ d' hj, grade_single]
    · intro d' hd'
      simp only [phiPlainInv, MvPolynomial.aeval_X, Fin.cases_succ] at hd'
      rw [coeff_X_ne_zero j.succ d' hd', grade_single, jetIdx_single, mul_one]
      exact ⟨rfl, le_rfl⟩
  exact ⟨homog_support_of_vars (phiPlainInv D K) (fun i d' h => (hvar i d' h).1) e e' hne,
    jetIdx_mono_of_vars (phiPlainInv D K) (fun i d' h => (hvar i d' h).2) e e' hne⟩

/-- **Theorem 2.1 (`regionI_II_rank_ge`):**
Over EVERY field `K`, for ALL `d, m, J, s, k` in Region I (`J ≤ k`) OR Region II (`s + k < m`),
`blockB0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank`. -/
theorem regionI_II_rank_ge (d m J s k : ℕ) (K : Type*) [Field K]
    (hreg : J ≤ k ∨ s + k < m) :
    blockB0 (d + 1) m J s k ≤ (phiBlockMat d m J s k K).rank := by
  let Tlim := m + J - k
  have hconj :
      (algMat (psiCyc d K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank =
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
    exact algMat_rank_eq_of_conj (mapBInv d K) (mapB d K) (phiPlain (d + 1) K)
      (mapA d K) (mapAInv d K) (targZeroSet d Tlim s) (domZeroSet d J s)
      (fun r hr => mem_homogExp.mpr (mem_targZeroSet.mp hr).1)
      (fun c hc => mem_homogExp.mpr (mem_domZeroSet.mp hc).1)
      (mapB_comp_mapBInv d K)
      (mapA_comp_mapAInv d K)
      (fun e e' h => (mapBInv_grade_jetIdx_e0 d K e e' h).1)
      (fun e e' h => (phiPlain_grade_jetIdx (d + 1) K e e' h).1)
      (fun e e' h => (mapA_grade_jetIdx d K e e' h).1)
      (fun e e' h => (mapAInv_grade_jetIdx d K e e' h).1)
      (fun e he hnot r hr => by
        by_contra hnz
        obtain ⟨_, hjle, he0⟩ := mapBInv_grade_jetIdx_e0 d K e r hnz
        have hlt := (mem_targZeroSet.mp hr).2
        rw [he0] at hlt
        have hge : Tlim ≤ jetIdx e + (d + 2) * e 0 := by
          by_contra h; exact hnot (mem_targZeroSet.mpr ⟨mem_homogExp.mp he, by omega⟩)
        omega)
      (fun e he hnot r hr => by
        by_contra hnz
        obtain ⟨_, hjle, he0⟩ := mapB_grade_jetIdx_e0 d K e r hnz
        have hlt := (mem_targZeroSet.mp hr).2
        rw [he0] at hlt
        have hge : Tlim ≤ jetIdx e + (d + 2) * e 0 := by
          by_contra h; exact hnot (mem_targZeroSet.mpr ⟨mem_homogExp.mp he, by omega⟩)
        omega)
      (fun c hc e' hnz => by
        obtain ⟨hg, hj⟩ := mapA_grade_jetIdx d K c e' hnz
        obtain ⟨hcs, hcJ⟩ := mem_domZeroSet.mp hc
        exact mem_domZeroSet.mpr ⟨hg.trans hcs, hj.trans hcJ⟩)
      (fun c hc e' hnz => by
        obtain ⟨hg, hj⟩ := mapAInv_grade_jetIdx d K c e' hnz
        obtain ⟨hcs, hcJ⟩ := mem_domZeroSet.mp hc
        exact mem_domZeroSet.mpr ⟨hg.trans hcs, hj.trans hcJ⟩)
  by_cases hII : s + k < m
  · -- Region II (and Region I with `s + k < m`): `algMat phiPlain` on `(targZero, domZero)` is injective!
    have hfull : (domZeroSet d J s).card ≤
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
      rw [← hconj]
      refine le_trans ?_ (psiCyc_zero_rank_ge d J Tlim s K)
      rw [domZeroSet_card_eq]
      refine Finset.sum_le_sum fun tau _ => ?_
      by_cases hc : vecW tau ≤ s ∧ vecV tau ≤ J
      · have hT : vecW tau ≤ s ∧ s + vecV tau < Tlim := ⟨hc.1, by dsimp only [Tlim]; omega⟩
        rw [ite_eq_left hc, ite_eq_left hT]
        have hdiv : (J - vecV tau) / (d + 1) ≤ (Tlim - s - 1 - vecV tau) / (d + 1) :=
          Nat.div_le_div_right (by dsimp only [Tlim]; omega)
        omega
      · rw [ite_eq_right hc]; exact Nat.zero_le _
    -- Full column rank on `domZeroSet` implies `mulVec` is injective!
    set M0 := algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)
    have hker0 : Module.finrank K (LinearMap.ker M0.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker M0.mulVecLin
      have hdom : Module.finrank K (domZeroSet d J s → K) = (domZeroSet d J s).card := by
        rw [Module.finrank_pi, Fintype.card_coe]
      change M0.rank + Module.finrank K (LinearMap.ker M0.mulVecLin) = _ at hrn
      rw [hdom] at hrn
      omega
    have hinj0 : Function.Injective M0.mulVec := by
      intro x y hxy
      have hmem : x - y ∈ LinearMap.ker M0.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, hxy, sub_self]
      have hbot : LinearMap.ker M0.mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hker0
      rw [hbot, Submodule.mem_bot] at hmem
      exact sub_eq_zero.mp hmem
    -- Restricting injectivity to `blockDomExp ⊆ domZeroSet` (whose image stays in `blockTargExp`)!
    have hDsub : blockDomExp (d + 1) J s k ⊆ domZeroSet d J s := by
      intro e he; obtain ⟨h1, _, h3⟩ := mem_blockDomExp.mp he; exact mem_domZeroSet.mpr ⟨h1, h3⟩
    have hTsub : blockTargExp (d + 1) m J s k ⊆ targZeroSet d Tlim s := by
      intro e' he'; obtain ⟨h1, _, h3⟩ := mem_blockTargExp.mp he'
      change jetIdx e' + (d + 2) * e' 0 + k < m + J at h3
      exact mem_targZeroSet.mpr ⟨h1, by dsimp only [Tlim]; omega⟩
    have hinj_blk : Function.Injective (phiBlockMat d m J s k K).mulVec := by
      intro x y hxy
      let x0 : domZeroSet d J s → K := fun c =>
        if hc : c.1 ∈ blockDomExp (d + 1) J s k then x ⟨c.1, hc⟩ else 0
      let y0 : domZeroSet d J s → K := fun c =>
        if hc : c.1 ∈ blockDomExp (d + 1) J s k then y ⟨c.1, hc⟩ else 0
      have hM0_eq : M0.mulVec x0 = M0.mulVec y0 := by
        funext r
        by_cases hr : r.1 ∈ blockTargExp (d + 1) m J s k
        · have hrow' (z : blockDomExp (d + 1) J s k → K) :
              M0.mulVec (fun c : domZeroSet d J s =>
                if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0) r =
              (phiBlockMat d m J s k K).mulVec z ⟨r.1, hr⟩ := by
            rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
            have hL :
                (∑ c : domZeroSet d J s,
                  M0 r c * (if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0)) =
                ∑ c ∈ domZeroSet d J s,
                  (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                    (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0) := by
              dsimp only [M0, algMat]
              exact Finset.sum_coe_sort (domZeroSet d J s)
                (fun c => (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                  (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0))
            rw [hL]
            have hR :
                (∑ c : blockDomExp (d + 1) J s k, phiBlockMat d m J s k K ⟨r.1, hr⟩ c * z c) =
                ∑ c ∈ blockDomExp (d + 1) J s k,
                  (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                    (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0) := by
              rw [← Finset.sum_coe_sort (blockDomExp (d + 1) J s k)
                (fun c => (phiPlain (d + 1) K (MvPolynomial.monomial c 1)).coeff r.1 *
                  (if hc : c ∈ blockDomExp (d + 1) J s k then z ⟨c, hc⟩ else 0))]
              refine Finset.sum_congr rfl fun c _ => by simp [phiBlockMat, c.2]
            rw [hR]
            symm
            refine Finset.sum_subset hDsub fun c _ hcnot => ?_
            rw [dite_eq_right hcnot, mul_zero]
          rw [hrow' x, hrow' y, hxy]
        · -- `r.1 ∉ blockTargExp`, so `jetIdx r.1 < J - k`, hence every `c ∈ blockDomExp` has coeff `0`!
          have hlo_lt : jetIdx r.1 < J - k := by
            obtain ⟨hrs, hrT⟩ := mem_targZeroSet.mp r.2
            by_contra hge
            have hlt' : jetIdx r.1 + (d + 1 + 1) * r.1 0 + k < m + J := by
              change jetIdx r.1 + (d + 2) * r.1 0 + k < m + J
              dsimp only [Tlim] at hrT; omega
            exact hr (mem_blockTargExp.mpr ⟨hrs, by omega, hlt'⟩)
          have hzero (z : blockDomExp (d + 1) J s k → K) :
              M0.mulVec (fun c : domZeroSet d J s =>
                if hc : c.1 ∈ blockDomExp (d + 1) J s k then z ⟨c.1, hc⟩ else 0) r = 0 := by
            rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun c _ => ?_
            by_cases hc : c.1 ∈ blockDomExp (d + 1) J s k
            · have hM0 : M0 r c = 0 := by
                by_contra hnz
                have hjle := (phiPlain_grade_jetIdx (d + 1) K c.1 r.1 hnz).2
                have hlo_c := (mem_blockDomExp.mp hc).2.1
                omega
              rw [hM0, zero_mul]
            · rw [dite_eq_right hc, mul_zero]
          rw [hzero x, hzero y]
      have hxy0 := hinj0 hM0_eq
      funext c
      have := congrFun hxy0 ⟨c.1, hDsub c.2⟩
      simpa [x0, y0, c.2] using this
    have hker_blk : Module.finrank K (LinearMap.ker (phiBlockMat d m J s k K).mulVecLin) = 0 := by
      have hbot : LinearMap.ker (phiBlockMat d m J s k K).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        exact hinj_blk (hv.trans (Matrix.mulVec_zero _).symm)
      rw [hbot]; simp
    have hrn := LinearMap.finrank_range_add_finrank_ker (phiBlockMat d m J s k K).mulVecLin
    have hdom : Module.finrank K (blockDomExp (d + 1) J s k → K) = (blockDomExp (d + 1) J s k).card := by
      rw [Module.finrank_pi, Fintype.card_coe]
    change (phiBlockMat d m J s k K).rank + _ = _ at hrn
    rw [hker_blk, add_zero, hdom] at hrn
    rw [hrn]
    exact min_le_left _ _
  · -- Region I surjective case (`J ≤ k` and `m ≤ s + k`): `blockDom = domZero`, `blockTarg = targZero`!
    have hJk : J ≤ k := hreg.resolve_right hII
    have hDeq : blockDomExp (d + 1) J s k = domZeroSet d J s := by
      ext e; rw [mem_blockDomExp, mem_domZeroSet]
      have h0 : J - k = 0 := Nat.sub_eq_zero_of_le hJk
      rw [h0]
      exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, Nat.zero_le _, h3⟩⟩
    have hTeq : blockTargExp (d + 1) m J s k = targZeroSet d Tlim s := by
      ext e'; rw [mem_blockTargExp, mem_targZeroSet]
      have h0 : J - k = 0 := Nat.sub_eq_zero_of_le hJk
      rw [h0]
      constructor
      · rintro ⟨h1, _, h3⟩
        change jetIdx e' + (d + 2) * e' 0 + k < m + J at h3
        exact ⟨h1, by dsimp only [Tlim]; omega⟩
      · rintro ⟨h1, h3⟩
        have hlt' : jetIdx e' + (d + 1 + 1) * e' 0 + k < m + J := by
          change jetIdx e' + (d + 2) * e' 0 + k < m + J
          dsimp only [Tlim] at h3; omega
        exact ⟨h1, Nat.zero_le _, hlt'⟩
    have hrk_eq : (phiBlockMat d m J s k K).rank =
        (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).rank := by
      have hsub : phiBlockMat d m J s k K =
          (algMat (phiPlain (d + 1) K) (targZeroSet d Tlim s) (domZeroSet d J s)).submatrix
            (fun r => ⟨r.1, hTeq ▸ r.2⟩) (fun c => ⟨c.1, hDeq ▸ c.2⟩) := by
        ext r c; rfl
      rw [hsub]
      let eR : blockTargExp (d + 1) m J s k ≃ targZeroSet d Tlim s :=
        Equiv.subtypeEquivRight (fun x => by rw [hTeq])
      let eC : blockDomExp (d + 1) J s k ≃ domZeroSet d J s :=
        Equiv.subtypeEquivRight (fun x => by rw [hDeq])
      exact matrix_rank_submatrix_equiv eR eC _
    rw [hrk_eq, ← hconj]
    refine le_trans (min_le_right _ _) ?_
    rw [hTeq, targZeroSet_card_eq]
    refine le_trans ?_ (psiCyc_zero_rank_ge d J Tlim s K)
    refine Finset.sum_le_sum fun tau _ => ?_
    by_cases hT : vecW tau ≤ s ∧ s + vecV tau < Tlim
    · have hD : vecW tau ≤ s ∧ vecV tau ≤ J := ⟨hT.1, by dsimp only [Tlim] at hT; omega⟩
      rw [ite_eq_left hT, ite_eq_left hD]
      have hdiv : (Tlim - s - 1 - vecV tau) / (d + 1) ≤ (J - vecV tau) / (d + 1) :=
        Nat.div_le_div_right (by dsimp only [Tlim]; omega)
      omega
    · rw [ite_eq_right hT]; exact Nat.zero_le _

end

end ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
