/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from jonashertner's submission to proximity-prize/proximity-prize PR #769,
commit 5076f4f44b0f2b5243ec4e39eeef26d7ead61bd3,
ProximityPrize/SubmissionLower/ExactPeelRankD2.lean.
Reorganized for the downstream research namespace and module boundaries.
-/

import ArkLib.Research.ProximityGap.Frontier.PrimeHDPeelRankLB

/-!
# Unitriangular kernel bounds and five explicit factors in dimension two

The universal lower bound peelLB is sharp in order two. The reverse inequality
uses explicit leading monomials in the kernel and counts them through changes
of the jet index bound. This concerns the full box, before imposing any extra
weighted-degree constraints.
-/

namespace ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2

open Polynomial MvPolynomial Matrix Finset
open ArkLib.ProximityGap.Frontier.JetContact.SymbolicEulerRank
open ArkLib.ProximityGap.Frontier.JetContact.PascalRankLB
open ArkLib.ProximityGap.Frontier.JetContact.PeelCore
open ArkLib.ProximityGap.Frontier.JetContact.PeelRankLB
open scoped BigOperators

noncomputable section

/-- Non-deprecated coefficient-of-sum helper for `MvPolynomial`. -/
theorem mv_coeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  Finsupp.add_apply _ _ _

/-! ### 1. General Unitriangular Kernel Rank Upper Bound & Global Block Upper Bound -/

/-- **Unitriangular Kernel Rank Upper Bound (`matrix_rank_le_card_sub_of_unitriangular_ker`):**
If `S ⊆ C` indexes kernel vectors `v : S → (C → K)` of `M : Matrix R C K` that are strictly
triangular with respect to `key : C → α` (`v c c ≠ 0` and every other nonzero coordinate `c'`
satisfies `key c' < key c`), then `v` is linearly independent in `ker(M.mulVecLin)` and
`M.rank + S.card ≤ Fintype.card C` over EVERY field `K`. -/
theorem matrix_rank_le_card_sub_of_unitriangular_ker
    {R C α K : Type*} [Fintype R] [Fintype C] [DecidableEq C] [LinearOrder α] [Field K]
    (M : Matrix R C K) (S : Finset C) (key : C → α)
    (v : S → (C → K))
    (hker : ∀ c : S, M.mulVec (v c) = 0)
    (hdiag : ∀ c : S, v c c.1 ≠ 0)
    (hsupp : ∀ (c : S) (c' : C), v c c' ≠ 0 → c' = c.1 ∨ key c' < key c.1) :
    M.rank + S.card ≤ Fintype.card C := by
  classical
  let w : S → LinearMap.ker M.mulVecLin := fun c => ⟨v c, by
    rw [LinearMap.mem_ker]; exact hker c⟩
  have hli : LinearIndependent K w := by
    refine ((Fintype.linearIndependent_iff (R := K)).mpr ?_).of_comp
      (LinearMap.ker M.mulVecLin).subtype
    intro coeff hsum
    by_contra hne
    push Not at hne
    obtain ⟨c0, hc0⟩ := hne
    let Tnz : Finset S := Finset.univ.filter fun c : S => coeff c ≠ 0
    have hTne : Tnz.Nonempty := ⟨c0, Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0⟩⟩
    obtain ⟨cm, hcmT, hcmMax⟩ := Finset.exists_max_image Tnz (fun c : S => key c.1) hTne
    have hcm_nz : coeff cm ≠ 0 := (Finset.mem_filter.mp hcmT).2
    have hev := congrFun hsum cm.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Function.comp_apply, Submodule.coe_subtype] at hev
    dsimp only [w] at hev
    have hzero_other : ∀ c : S, c ≠ cm → coeff c * v c cm.1 = 0 := by
      intro c hcne
      by_cases hcc : coeff c = 0
      · rw [hcc, zero_mul]
      · have hcT : c ∈ Tnz := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcc⟩
        have hkle : key c.1 ≤ key cm.1 := hcmMax c hcT
        have hv0 : v c cm.1 = 0 := by
          by_contra hvnz
          rcases hsupp c cm.1 hvnz with heq | hlt
          · exact hcne (Subtype.ext heq.symm)
          · exact not_lt_of_ge hkle hlt
        rw [hv0, mul_zero]
    rw [Finset.sum_eq_single cm (fun c _ hc => hzero_other c hc)
      (fun h => (h (Finset.mem_univ cm)).elim)] at hev
    exact mul_ne_zero hcm_nz (hdiag cm) hev
  have hcard_le : Fintype.card S ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    hli.fintype_card_le_finrank
  have hrk_nul := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrk_nul
  have hS : Fintype.card S = S.card := Fintype.card_coe S
  change Module.finrank K (LinearMap.range M.mulVecLin) + S.card ≤ Fintype.card C
  omega

/-- Helper: `finrank` of a finite supremum of finite-dimensional submodules is at most the sum
of their `finrank`s. -/
private theorem finrank_biSup_le_sum {ι K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Finset ι) (F : ι → Submodule K V) (hfin : ∀ i ∈ S, Module.Finite K (F i)) :
    Module.Finite K (⨆ i ∈ S, F i : Submodule K V) ∧
      Module.finrank K (⨆ i ∈ S, F i : Submodule K V) ≤
        ∑ i ∈ S, Module.finrank K (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), F i : Submodule K V) = ⊥ := by simp
    rw [hbot, Finset.sum_empty]
    exact ⟨inferInstance, by simp⟩
  | insert a S ha ih =>
    have hfinA : Module.Finite K (F a) := hfin a (Finset.mem_insert_self a S)
    obtain ⟨hfinS, hleS⟩ := ih (fun i hi => hfin i (Finset.mem_insert_of_mem hi))
    have hsup : (⨆ i ∈ insert a S, F i : Submodule K V) = F a ⊔ (⨆ i ∈ S, F i) := by
      simp only [Finset.mem_insert, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
    rw [hsup, Finset.sum_insert ha]
    have hfinSup : Module.Finite K (F a ⊔ (⨆ i ∈ S, F i) : Submodule K V) :=
      Module.Finite.iff_fg.mpr (Submodule.FG.sup (Module.Finite.iff_fg.mp hfinA)
        (Module.Finite.iff_fg.mp hfinS))
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ S, F i)
    exact ⟨hfinSup, by omega⟩

/-- **Global Euler-Block Rank Upper Bound (`originContact_finrank_le_sum_blockMat_rank`):**
For EVERY jet order `D = d + 1 ≥ 1`, EVERY `m, B, J`, and EVERY field `K`, the global contact
rank on `BoxSpace (d + 1) B J K` is at most the sum of its `(s, k)` Euler-block ranks. -/
theorem originContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) (K : Type*) [Field K] :
    Module.finrank K
        (LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  classical
  let R := LinearMap.range ((originContact (d + 1) m K).domRestrict (BoxSpace (d + 1) B J K))
  let Blocks : Finset (ℕ × ℕ) :=
    (Finset.range (B + 1)).biUnion fun s =>
      (Finset.range (m + J - s)).image fun k => (s, k)
  let bLin (b : ℕ × ℕ) : (blockDomExp (d + 1) J b.1 b.2 → K) →ₗ[K] JetPoly (d + 1) K :=
    { toFun := fun v =>
        ∑ e : blockDomExp (d + 1) J b.1 b.2,
          v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + b.2 - J))
      map_add' := fun v w => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  let F (b : ℕ × ℕ) : Submodule K (JetPoly (d + 1) K) := LinearMap.range (bLin b)
  -- For each block `b = (s, k)`, `finrank (F b) ≤ (blockMat d m J s k K).rank`.
  have hFb_le : ∀ b : ℕ × ℕ,
      Module.Finite K (F b) ∧ Module.finrank K (F b) ≤ (blockMat d m J b.1 b.2 K).rank := by
    intro b
    let s := b.1
    let k := b.2
    have hfinF : Module.Finite K (F b) := LinearMap.finiteDimensional_range (bLin b)
    -- Define the target-coordinate evaluation map `evalT : JetPoly → (blockTargExp → K)`.
    let evalT : JetPoly (d + 1) K →ₗ[K] (blockTargExp (d + 1) m J s k → K) :=
      { toFun := fun Q e' => jetCoeff Q e'.1 (jetIdx e'.1 + k - J)
        map_add' := fun Q1 Q2 => by
          funext e'; simp only [Pi.add_apply, jetCoeff, mv_coeff_add, Polynomial.coeff_add]
        map_smul' := fun c Q => by
          funext e'; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, jetCoeff_smul] }
    have hcomp : evalT.comp (bLin b) = (blockMat d m J s k K).mulVecLin := by
      apply LinearMap.ext; intro v; funext e'
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
        bLin, evalT, LinearMap.coe_mk, AddHom.coe_mk]
      unfold jetCoeff
      rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun e _ => ?_
      change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J)))
        e'.1 (jetIdx e'.1 + k - J) = blockMat d m J s k K e' e * v e
      rw [jetCoeff_smul, mul_comm]; rfl
    have hinj : Function.Injective (evalT.domRestrict (F b)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨Q, ⟨v, rfl⟩⟩ hQ
      apply Subtype.ext
      change bLin b v = 0
      ext e' u'
      change jetCoeff (bLin b v) e' u' = 0
      have hev : ∀ x : blockTargExp (d + 1) m J s k,
          jetCoeff (bLin b v) x.1 (jetIdx x.1 + k - J) = 0 := fun x => congrFun hQ x
      by_cases hmem : e' ∈ blockTargExp (d + 1) m J s k ∧ u' = jetIdx e' + k - J
      · rw [hmem.2]; exact hev ⟨e', hmem.1⟩
      · unfold bLin
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        unfold jetCoeff
        rw [MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun e _ => ?_
        change jetCoeff (v e • originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0
        rw [jetCoeff_smul]
        suffices hz : jetCoeff (originContact (d + 1) m K (jetMon K e.1 (jetIdx e.1 + k - J))) e' u' = 0 by
          rw [hz, mul_zero]
        by_contra hnz
        rw [originContact_apply, jetCoeff_truncContact] at hnz
        split_ifs at hnz with hlt
        · obtain ⟨hg', heul, _⟩ := backShift_tail_le e.1 (jetIdx e.1 + k - J) e' u' hnz
          obtain ⟨hgs, hlo, _⟩ := mem_blockDomExp.mp e.2
          have hu'_eq : u' = jetIdx e' + k - J := by omega
          have he'_mem : e' ∈ blockTargExp (d + 1) m J s k :=
            mem_blockTargExp.mpr ⟨hg'.trans hgs, by omega, by omega⟩
          exact hmem ⟨he'_mem, hu'_eq⟩
        · exact hnz rfl
    have hrange_le :
        LinearMap.range (evalT.domRestrict (F b)) ≤
          LinearMap.range (blockMat d m J s k K).mulVecLin := by
      rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
      exact ⟨v, congrFun (congrArg DFunLike.coe hcomp.symm) v⟩
    have h1 : Module.finrank K (F b) =
        Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) :=
      (LinearEquiv.ofInjective _ hinj).finrank_eq
    have h2 : Module.finrank K (LinearMap.range (evalT.domRestrict (F b))) ≤
        (blockMat d m J s k K).rank :=
      Submodule.finrank_mono hrange_le
    exact ⟨hfinF, h1 ▸ h2⟩
  -- Containment `R ≤ ⨆ b ∈ Blocks, F b`.
  have hR_le : R ≤ ⨆ b ∈ Blocks, F b := by
    rintro _ ⟨⟨P, hP⟩, rfl⟩
    change originContact (d + 1) m K P ∈ ⨆ b ∈ Blocks, F b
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
    · have hb_mem : (s, k) ∈ Blocks := by
        dsimp only [Blocks]
        exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hB),
          Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩⟩
      refine Submodule.mem_iSup_of_mem (s, k) (Submodule.mem_iSup_of_mem hb_mem ?_)
      have he_dom : e ∈ blockDomExp (d + 1) J s k :=
        mem_blockDomExp.mpr ⟨rfl, by dsimp only [k]; omega, hJ⟩
      let eD : blockDomExp (d + 1) J s k := ⟨e, he_dom⟩
      refine ⟨fun x => if x = eD then 1 else 0, ?_⟩
      dsimp only [bLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single eD]
      · rw [ite_eq_left rfl, one_smul]
        have hu_eq : jetIdx e + k - J = u := by dsimp only [k]; omega
        rw [show eD.1 = e from rfl, hu_eq]
      · intro x _ hx; rw [ite_eq_right hx, zero_smul]
      · intro h; exact absurd (Finset.mem_univ eD) h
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
          dsimp only [s, k] at hk; omega
        · rfl
      rw [hzero]; exact Submodule.zero_mem _
  obtain ⟨hfinSup, hleSup⟩ := finrank_biSup_le_sum Blocks F (fun b _ => (hFb_le b).1)
  have h1 : Module.finrank K R ≤ Module.finrank K (⨆ b ∈ Blocks, F b : Submodule K (JetPoly (d + 1) K)) :=
    Submodule.finrank_mono hR_le
  have h2 : ∑ b ∈ Blocks, Module.finrank K (F b) ≤
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank :=
    Finset.sum_le_sum fun b _ => (hFb_le b).2
  have hsum_eq :
      ∑ b ∈ Blocks, (blockMat d m J b.1 b.2 K).rank =
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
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
  exact (h1.trans hleSup).trans (h2.trans_eq hsum_eq)

/-- Local contact rank at any `(x, r) : K × K` is at most the sum of the Euler-block ranks. -/
theorem localContact_finrank_le_sum_blockMat_rank (d m B J : ℕ) {K : Type*} [Field K] (x r : K) :
    Module.finrank K
        (LinearMap.range ((localContact (d + 1) m x r).domRestrict (BoxSpace (d + 1) B J K))) ≤
      ∑ s ∈ Finset.range (B + 1), ∑ k ∈ Finset.range (m + J - s),
        (blockMat d m J s k K).rank := by
  rw [localContact_range_eq_originContact]
  exact originContact_finrank_le_sum_blockMat_rank d m B J K

/-! ### 2. Exact 5-Factor `d = 2` Kronecker-Pascal Slice Theorem -/

/-- Bivariate shift-by-1 algebra endomorphism `y_0 ↦ y_0 + 1`, `y_1 ↦ y_1 + 1` over any ring `K`. -/
def shift1Poly (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i : Fin 2 => MvPolynomial.X i + 1

private theorem shift1Poly_monomial {K : Type*} [CommRing K] (v u : Fin 2 →₀ ℕ) :
    (shift1Poly K (MvPolynomial.monomial v (1 : K))).coeff u =
      ((v 0).choose (u 0) : K) * ((v 1).choose (u 1) : K) := by
  have hm : shift1Poly K (MvPolynomial.monomial v (1 : K)) =
      (MvPolynomial.X (0 : Fin 2) + 1) ^ (v 0) * (MvPolynomial.X (1 : Fin 2) + 1) ^ (v 1) := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, map_finsuppProd,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp [shift1Poly]
  rw [hm, add_pow, add_pow]
  simp only [one_pow, mul_one]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (a b : ℕ) :
      ((MvPolynomial.X (0 : Fin 2) ^ a * ((v 0).choose a : MvPolynomial (Fin 2) K)) *
        (MvPolynomial.X (1 : Fin 2) ^ b * ((v 1).choose b : MvPolynomial (Fin 2) K))).coeff u =
      if a = u 0 ∧ b = u 1 then ((v 0).choose (u 0) : K) * ((v 1).choose (u 1) : K) else 0 := by
    have hpoly :
        (MvPolynomial.X (0 : Fin 2) ^ a * ((v 0).choose a : MvPolynomial (Fin 2) K) *
          (MvPolynomial.X (1 : Fin 2) ^ b * ((v 1).choose b : MvPolynomial (Fin 2) K))) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![a, b])
          (((v 0).choose a : K) * ((v 1).choose b : K)) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
      have h0 : (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 0 = a := rfl
      have h1 : (Finsupp.equivFunOnFinite.symm ![a, b] : Fin 2 →₀ ℕ) 1 = b := rfl
      rw [h0, h1, map_mul, map_natCast, map_natCast]
      ring
    rw [hpoly, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm ![a, b] = u ↔ a = u 0 ∧ b = u 1 := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun (congrArg DFunLike.coe h) 0,
               by simpa using congrFun (congrArg DFunLike.coe h) 1⟩
      · rintro ⟨ha, hb⟩
        ext i; fin_cases i
        · exact ha
        · exact hb
    by_cases h : a = u 0 ∧ b = u 1
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, h.1, h.2]
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
  simp_rw [hterm]
  by_cases ha : u 0 < v 0 + 1
  · rw [Finset.sum_eq_single (u 0)]
    · by_cases hb : u 1 < v 1 + 1
      · rw [Finset.sum_eq_single (u 1)]
        · rw [ite_eq_left ⟨rfl, rfl⟩]
        · intro b _ hbu; rw [ite_eq_right (fun h => hbu h.2)]
        · intro h; exact absurd (Finset.mem_range.mpr hb) h
      · rw [Finset.sum_eq_zero]
        · have h0 : (v 1).choose (u 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h0]
        · intro b hb'; have hne : b ≠ u 1 := by have := Finset.mem_range.mp hb'; omega
          rw [ite_eq_right (fun h => hne h.2)]
    · intro a _ hau
      exact Finset.sum_eq_zero fun b _ => by rw [ite_eq_right (fun h => hau h.1)]
    · intro h; exact absurd (Finset.mem_range.mpr ha) h
  · rw [Finset.sum_eq_zero]
    · have h0 : (v 0).choose (u 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
    · intro a ha'
      exact Finset.sum_eq_zero fun b _ => by
        have hne : a ≠ u 0 := by have := Finset.mem_range.mp ha'; omega
        rw [ite_eq_right (fun h => hne h.1)]

/-- Clean `sum_subset` form of `kroneckerPascal_mulVec_eq_shift1_coeff` (handling zero coeffs). -/
private theorem kroneckerPascal_mulVec_eq_shift1_coeff' {K : Type*} [Field K]
    (H T : Finset (Fin 2 → ℕ)) (P : MvPolynomial (Fin 2) K)
    (hsupp : ∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 → (w : Fin 2 → ℕ) ∈ T) (u : H) :
    (kroneckerPascalMat K H T).mulVec (fun v => P.coeff (Finsupp.equivFunOnFinite.symm v.1)) u =
      (shift1Poly K P).coeff (Finsupp.equivFunOnFinite.symm u.1) := by
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hrhs_term (w : Fin 2 →₀ ℕ) :
      (shift1Poly K (MvPolynomial.monomial w (P.coeff w))).coeff
          (Finsupp.equivFunOnFinite.symm u.1) =
        (((w 0).choose (u.1 0) : K) * ((w 1).choose (u.1 1) : K)) * P.coeff w := by
    have hsm : MvPolynomial.monomial w (P.coeff w) = P.coeff w • MvPolynomial.monomial w (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul, MvPolynomial.coeff_smul, smul_eq_mul, shift1Poly_monomial]
    change P.coeff w * (((w 0).choose (u.1 0) : K) * ((w 1).choose (u.1 1) : K)) = _
    ring
  simp_rw [hrhs_term]
  have hsub : P.support ⊆ T.image (Finsupp.equivFunOnFinite.symm) := by
    intro w hw
    exact Finset.mem_image.mpr ⟨(w : Fin 2 → ℕ), hsupp w (MvPolynomial.mem_support_iff.mp hw),
      Finsupp.ext fun _ => rfl⟩
  rw [Finset.sum_subset hsub (fun w _ hw => by
    rw [MvPolynomial.notMem_support_iff.mp hw, mul_zero])]
  rw [Finset.sum_image (fun v1 _ v2 _ h => by
    funext i; exact congrFun (congrArg DFunLike.coe h) i)]
  have hkp (v : T) : kroneckerPascalMat K H T u v =
      ((v.1 0).choose (u.1 0) : K) * ((v.1 1).choose (u.1 1) : K) := by
    simp only [kroneckerPascalMat, Fin.prod_univ_two]
  simp_rw [hkp]
  rw [Finset.sum_coe_sort T (fun v =>
    (((v 0).choose (u.1 0) : K) * ((v 1).choose (u.1 1) : K)) *
      P.coeff (Finsupp.equivFunOnFinite.symm v))]
  refine Finset.sum_congr rfl fun v _ => rfl

/-- Five explicit characteristic-free integer factors for `d = 2` `peelSlice`. -/
def facP (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - 1
def facQ (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 0 - MvPolynomial.X 1
def facA (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K :=
  MvPolynomial.X 0 - 2 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2
def facB (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 1 - 1
def facC (K : Type*) [CommRing K] : MvPolynomial (Fin 2) K := MvPolynomial.X 1

/-- Additive lex monomial order `(2*w_0 + w_1, w_0)` on `Fin 2 →₀ ℕ` (via `Prod.Lex`). -/
def peelKey2 (w : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ :=
  toLex (2 * w 0 + w 1, w 0)

private theorem peelKey2_lt_iff (w1 w2 : Fin 2 →₀ ℕ) :
    peelKey2 w1 < peelKey2 w2 ↔
      2 * w1 0 + w1 1 < 2 * w2 0 + w2 1 ∨
        (2 * w1 0 + w1 1 = 2 * w2 0 + w2 1 ∧ w1 0 < w2 0) := by
  simp [peelKey2, Prod.Lex.lt_iff]

private theorem peelKey2_injective : Function.Injective peelKey2 := by
  intro w1 w2 h
  have h1 : 2 * w1 0 + w1 1 = 2 * w2 0 + w2 1 := congrArg (fun x => (ofLex x).1) h
  have h2 : w1 0 = w2 0 := congrArg (fun x => (ofLex x).2) h
  ext i; fin_cases i
  · exact h2
  · change w1 1 = w2 1; omega

private theorem peelKey2_add_lt_add_left (a b c : Fin 2 →₀ ℕ) (h : peelKey2 a < peelKey2 b) :
    peelKey2 (c + a) < peelKey2 (c + b) := by
  rw [peelKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]
  omega

private theorem peelKey2_add_lt_add_right (a b c : Fin 2 →₀ ℕ) (h : peelKey2 a < peelKey2 b) :
    peelKey2 (a + c) < peelKey2 (b + c) := by
  rw [peelKey2_lt_iff] at h ⊢
  simp only [Finsupp.add_apply]
  omega

/-- Monic leading-monomial property under `peelKey2`. -/
private def IsMonicLead2 {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (e : Fin 2 →₀ ℕ) : Prop :=
  P.coeff e = 1 ∧ ∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 → w = e ∨ peelKey2 w < peelKey2 e

private theorem isMonicLead2_one (K : Type*) [CommRing K] :
    IsMonicLead2 (1 : MvPolynomial (Fin 2) K) 0 := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · exact Or.inl h.symm
  · exact absurd rfl hw

private theorem isMonicLead2_mul {K : Type*} [CommRing K]
    {P Q : MvPolynomial (Fin 2) K} {e1 e2 : Fin 2 →₀ ℕ}
    (hP : IsMonicLead2 P e1) (hQ : IsMonicLead2 Q e2) :
    IsMonicLead2 (P * Q) (e1 + e2) := by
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
            · have hlt := peelKey2_add_lt_add_left x.2 e2 e1 hx2
              have h1' : e1 + x.2 = e1 + e2 := by rw [← hsum, hx1]
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
          · rcases hQ.2 x.2 h2 with hx2 | hx2
            · have hlt := peelKey2_add_lt_add_right x.1 e1 e2 hx1
              have h1' : x.1 + e2 = e1 + e2 := by rw [← hsum, hx2]
              rw [h1'] at hlt
              exact lt_irrefl _ hlt
            · have hlt1 := peelKey2_add_lt_add_right x.1 e1 x.2 hx1
              have hlt2 := peelKey2_add_lt_add_left x.2 e2 e1 hx2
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
      · exact Or.inr (by rw [← hsum, hx1]; exact peelKey2_add_lt_add_left x.2 e2 e1 hx2)
    · rcases hQ.2 x.2 (right_ne_zero_of_mul hxne) with hx2 | hx2
      · exact Or.inr (by rw [← hsum, hx2]; exact peelKey2_add_lt_add_right x.1 e1 e2 hx1)
      · exact Or.inr (by
          rw [← hsum]
          exact (peelKey2_add_lt_add_right x.1 e1 x.2 hx1).trans
            (peelKey2_add_lt_add_left x.2 e2 e1 hx2))

private theorem isMonicLead2_pow {K : Type*} [CommRing K]
    {P : MvPolynomial (Fin 2) K} {e : Fin 2 →₀ ℕ} (hP : IsMonicLead2 P e) (n : ℕ) :
    IsMonicLead2 (P ^ n) (n • e) := by
  induction n with
  | zero => simpa using isMonicLead2_one K
  | succ n ih =>
    rw [pow_succ, add_smul, one_smul]
    exact isMonicLead2_mul ih hP

/-- Multiplicative support-bound invariant for `d = 2` `peelSlice` polynomials:
every monomial `w` in `P` satisfies `w_0 + w_1 ≤ Wmax`, `2*w_0 + w_1 ≤ Umax`, `w_0 + 2*w_1 ≥ Vmin`,
and every monomial `u` in `shift1Poly K P` satisfies `2*u_0 + u_1 ≥ Ushift`. -/
private def PeelInv2 {K : Type*} [CommRing K] (P : MvPolynomial (Fin 2) K)
    (Wmax Umax Vmin Ushift : ℕ) : Prop :=
  (∀ w : Fin 2 →₀ ℕ, P.coeff w ≠ 0 →
    w 0 + w 1 ≤ Wmax ∧ 2 * w 0 + w 1 ≤ Umax ∧ Vmin ≤ w 0 + 2 * w 1) ∧
  (∀ u : Fin 2 →₀ ℕ, (shift1Poly K P).coeff u ≠ 0 → Ushift ≤ 2 * u 0 + u 1)

private theorem peelInv2_one (K : Type*) [CommRing K] :
    PeelInv2 (1 : MvPolynomial (Fin 2) K) 0 0 0 0 := by
  refine ⟨fun w hw => ?_, fun u _ => Nat.zero_le _⟩
  rw [MvPolynomial.coeff_one] at hw
  split_ifs at hw with h
  · subst h; simp
  · exact absurd rfl hw

private theorem peelInv2_mul {K : Type*} [CommRing K] {P Q : MvPolynomial (Fin 2) K}
    {W1 U1 V1 S1 W2 U2 V2 S2 : ℕ}
    (hP : PeelInv2 P W1 U1 V1 S1) (hQ : PeelInv2 Q W2 U2 V2 S2) :
    PeelInv2 (P * Q) (W1 + W2) (U1 + U2) (V1 + V2) (S1 + S2) := by
  refine ⟨fun w hw => ?_, fun u hu => ?_⟩
  · rw [MvPolynomial.coeff_mul] at hw
    obtain ⟨x, hxmem, hxne⟩ : ∃ x ∈ Finset.antidiagonal w, P.coeff x.1 * Q.coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hw (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = w := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.1 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.1 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum]; simp only [Finsupp.add_apply]; omega
  · rw [map_mul, MvPolynomial.coeff_mul] at hu
    obtain ⟨x, hxmem, hxne⟩ :
        ∃ x ∈ Finset.antidiagonal u,
          (shift1Poly K P).coeff x.1 * (shift1Poly K Q).coeff x.2 ≠ 0 := by
      by_contra h; push Not at h; exact hu (Finset.sum_eq_zero fun x hx => h x hx)
    have hsum : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hxmem
    have h1 := hP.2 x.1 (left_ne_zero_of_mul hxne)
    have h2 := hQ.2 x.2 (right_ne_zero_of_mul hxne)
    rw [← hsum]; simp only [Finsupp.add_apply]; omega

private theorem peelInv2_pow {K : Type*} [CommRing K] {P : MvPolynomial (Fin 2) K}
    {W U V S : ℕ} (hP : PeelInv2 P W U V S) (n : ℕ) :
    PeelInv2 (P ^ n) (n * W) (n * U) (n * V) (n * S) := by
  induction n with
  | zero => simpa using peelInv2_one K
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact peelInv2_mul ih hP

private def e10 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private def e01 : Fin 2 →₀ ℕ := Finsupp.single 1 1

private theorem coeff_X0_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K).coeff w =
      if e10 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; rfl

private theorem coeff_X1_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) K).coeff w =
      if e01 = w then 1 else 0 := by
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial]; rfl

private theorem coeff_X1_sq_eq {K : Type*} [CommRing K] (w : Fin 2 →₀ ℕ) :
    (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K).coeff w =
      if Finsupp.single 1 2 = w then 1 else 0 := by
  have h : (MvPolynomial.X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (Finsupp.single 1 2) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [h, MvPolynomial.coeff_monomial]

private theorem facP_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facP K) e10 ∧ PeelInv2 (facP K) 1 2 0 2 := by
  have hsh : shift1Poly K (facP K) = MvPolynomial.X 0 := by simp [facP, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facP
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10] at this),
      sub_zero]
  · intro w hw
    unfold facP at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · right; subst h0; rw [peelKey2_lt_iff]; simp [e10]
      · rw [ite_eq_right h0, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facP at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · subst h0; simp
      · simp [h1, h0] at hw
  · intro u hu
    rw [hsh, coeff_X0_eq] at hu
    split_ifs at hu with h1
    · subst h1; simp [e10]
    · exact absurd rfl hu

private theorem facQ_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facQ K) e10 ∧ PeelInv2 (facQ K) 1 2 1 1 := by
  have hsh : shift1Poly K (facQ K) = MvPolynomial.X 0 - MvPolynomial.X 1 := by
    simp [facQ, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facQ
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10, e01] at this),
      sub_zero]
  · intro w hw
    unfold facQ at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h2 : e01 = w
      · right; subst h2; rw [peelKey2_lt_iff]; simp [e10, e01]
      · rw [ite_eq_right h2, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facQ at hw
    rw [MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h2 : e01 = w
      · subst h2; simp [e01]
      · simp [h1, h2] at hw
  · intro u hu
    rw [hsh, MvPolynomial.coeff_sub, coeff_X0_eq, coeff_X1_eq] at hu
    by_cases h1 : e10 = u
    · subst h1; simp [e10]
    · by_cases h2 : e01 = u
      · subst h2; simp [e01]
      · simp [h1, h2] at hu

private theorem facA_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facA K) e10 ∧ PeelInv2 (facA K) 2 2 1 2 := by
  have hsh : shift1Poly K (facA K) = MvPolynomial.X 0 + MvPolynomial.X 1 ^ 2 := by
    simp only [facA, shift1Poly, map_add, map_sub, map_mul, map_ofNat, map_pow, MvPolynomial.aeval_X]
    ring
  have h2X1 (w : Fin 2 →₀ ℕ) :
      ((2 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1).coeff w = if e01 = w then 2 else 0 := by
    have h2 : (2 : MvPolynomial (Fin 2) K) = MvPolynomial.C (2 : K) :=
      (map_ofNat (MvPolynomial.C (R := K)) 2).symm
    rw [h2, MvPolynomial.coeff_C_mul, coeff_X1_eq]
    split_ifs <;> simp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facA
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq,
      ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10, e01] at this),
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 0; simp [e10] at this)]
    ring
  · intro w hw
    unfold facA at hw
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq] at hw
    by_cases h1 : e10 = w
    · exact Or.inl h1.symm
    · by_cases h2 : e01 = w
      · right; subst h2; rw [peelKey2_lt_iff]; simp [e10, e01]
      · by_cases h3 : Finsupp.single 1 2 = w
        · right; subst h3; rw [peelKey2_lt_iff]; simp [e10]
        · simp [h1, h2, h3] at hw
  · intro w hw
    unfold facA at hw
    rw [mv_coeff_add, MvPolynomial.coeff_sub, coeff_X0_eq, h2X1, coeff_X1_sq_eq] at hw
    by_cases h1 : e10 = w
    · subst h1; simp [e10]
    · by_cases h2 : e01 = w
      · subst h2; simp [e01]
      · by_cases h3 : Finsupp.single 1 2 = w
        · subst h3; simp
        · simp [h1, h2, h3] at hw
  · intro u hu
    rw [hsh, mv_coeff_add, coeff_X0_eq, coeff_X1_sq_eq] at hu
    by_cases h1 : e10 = u
    · subst h1; simp [e10]
    · by_cases h3 : Finsupp.single 1 2 = u
      · subst h3; simp
      · simp [h1, h3] at hu

private theorem facB_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facB K) e01 ∧ PeelInv2 (facB K) 1 1 0 1 := by
  have hsh : shift1Poly K (facB K) = MvPolynomial.X 1 := by simp [facB, shift1Poly]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · unfold facB
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one, ite_eq_left rfl,
      ite_eq_right (by intro h; have := congrFun (congrArg DFunLike.coe h) 1; simp [e01] at this),
      sub_zero]
  · intro w hw
    unfold facB at hw
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e01 = w
    · exact Or.inl h1.symm
    · rw [ite_eq_right h1] at hw
      by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · right; subst h0; rw [peelKey2_lt_iff]; simp [e01]
      · rw [ite_eq_right h0, sub_self] at hw; exact absurd rfl hw
  · intro w hw
    unfold facB at hw
    rw [MvPolynomial.coeff_sub, coeff_X1_eq, MvPolynomial.coeff_one] at hw
    by_cases h1 : e01 = w
    · subst h1; simp [e01]
    · by_cases h0 : (0 : Fin 2 →₀ ℕ) = w
      · subst h0; simp
      · simp [h1, h0] at hw
  · intro u hu
    rw [hsh, coeff_X1_eq] at hu
    split_ifs at hu with h1
    · subst h1; simp [e01]
    · exact absurd rfl hu

private theorem facC_spec (K : Type*) [CommRing K] :
    IsMonicLead2 (facC K) e01 ∧ PeelInv2 (facC K) 1 1 2 0 := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ _ => Nat.zero_le _⟩
  · unfold facC; rw [coeff_X1_eq, ite_eq_left rfl]
  · intro w hw; unfold facC at hw; rw [coeff_X1_eq] at hw
    split_ifs at hw with h1
    · exact Or.inl h1.symm
    · exact absurd rfl hw
  · intro w hw; unfold facC at hw; rw [coeff_X1_eq] at hw
    split_ifs at hw with h1
    · subst h1; simp [e01]
    · exact absurd rfl hw

/-- Exact closed-form `shift1` minimum `U`-order achieved by the 5-factor polynomial
at `(v_0, v_1) ∈ peelT 2 s B L`. -/
def valClosedD2 (s L v0 v1 : ℕ) : ℕ :=
  min (2 * v0 + v1)
    (min (v0 + v1 + s - L)
      (min ((3 * v0 + v1 + s - L) / 2)
        (2 * v0 + (v0 + 2 * v1 - L) / 2)))

/-- Subset of `peelT 2 s B L` whose 5-factor polynomial vanishes on `peelH 2 s A`. -/
def peelLeadSet2 (s A B L : ℕ) : Finset (Fin 2 → ℕ) :=
  (peelT 2 s B L).filter fun v => A + 1 ≤ valClosedD2 s L (v 0) (v 1)

private theorem greedy_val_eq_valClosedD2 (s L v0 v1 : ℕ)
    (hW : v0 + v1 ≤ s) (hV : L ≤ v0 + 2 * v1) :
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let b := min v1 ((sV - p) / 2)
    v0 + a + p + b = valClosedD2 s L v0 v1 := by
  dsimp only [valClosedD2]
  by_cases ha : v0 ≤ s - (v0 + v1)
  · have ha' : min v0 (s - (v0 + v1)) = v0 := min_eq_left ha
    rw [ha', Nat.sub_self, Nat.min_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.add_zero]
    omega
  · have ha' : min v0 (s - (v0 + v1)) = s - (v0 + v1) := min_eq_right (by omega)
    rw [ha']
    by_cases hp : v0 - (s - (v0 + v1)) ≤ v0 + 2 * v1 - L
    · have hp' : min (v0 - (s - (v0 + v1))) (v0 + 2 * v1 - L) = v0 - (s - (v0 + v1)) :=
        min_eq_left hp
      rw [hp']
      omega
    · have hp' : min (v0 - (s - (v0 + v1))) (v0 + 2 * v1 - L) = v0 + 2 * v1 - L :=
        min_eq_right (by omega)
      rw [hp', Nat.sub_self, Nat.zero_div, Nat.min_eq_right (Nat.zero_le _), Nat.add_zero]
      omega

/-- **Unitriangular Rank Upper Bound for `d = 2` `peelSlice` (`peelSlice_d2_rank_add_lead_le`):**
For EVERY `s, A, B, L` and EVERY field `K` (including `ZMod 2` and `KoalaBear`),
`rank_K((P^{⊗ 2})_{peelH, peelT}) + |peelLeadSet2| ≤ |peelT|`. -/
theorem peelSlice_d2_rank_add_lead_le (K : Type*) [Field K] (s A B L : ℕ) :
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)).rank + (peelLeadSet2 s A B L).card ≤
      (peelT 2 s B L).card := by
  classical
  let S : Finset (peelT 2 s B L) :=
    Finset.univ.filter fun v : peelT 2 s B L => A + 1 ≤ valClosedD2 s L (v.1 0) (v.1 1)
  have hScard : S.card = (peelLeadSet2 s A B L).card := by
    unfold peelLeadSet2
    refine Finset.card_bij (fun (v : peelT 2 s B L) _ => v.1)
      (fun v hv => Finset.mem_filter.mpr ⟨v.2, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ?_)
    have hv' := Finset.mem_filter.mp hv
    exact ⟨⟨v, hv'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'.2⟩, rfl⟩
  let polyOf (v : peelT 2 s B L) : MvPolynomial (Fin 2) K :=
    let v0 := v.1 0
    let v1 := v.1 1
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let q := v0 - a - p
    let b := min v1 ((sV - p) / 2)
    let c := v1 - b
    facP K ^ p * facQ K ^ q * facA K ^ a * facB K ^ b * facC K ^ c
  have hpoly_spec (v : peelT 2 s B L) :
      IsMonicLead2 (polyOf v) (Finsupp.equivFunOnFinite.symm v.1) ∧
      (∀ w : Fin 2 →₀ ℕ, (polyOf v).coeff w ≠ 0 → (w : Fin 2 → ℕ) ∈ peelT 2 s B L) ∧
      (∀ u : Fin 2 →₀ ℕ, (shift1Poly K (polyOf v)).coeff u ≠ 0 →
        valClosedD2 s L (v.1 0) (v.1 1) ≤ 2 * u 0 + u 1) := by
    have hvT := mem_peelT.mp v.2
    have hW : v.1 0 + v.1 1 ≤ s := by simpa [vecW, Fin.sum_univ_two] using hvT.1
    have hU : 2 * v.1 0 + v.1 1 ≤ B := by simpa [vecU, Fin.sum_univ_two] using hvT.2.1
    have hV : L ≤ v.1 0 + 2 * v.1 1 := by simpa [vecV, Fin.sum_univ_two] using hvT.2.2
    let v0 := v.1 0
    let v1 := v.1 1
    let sV := v0 + 2 * v1 - L
    let sW := s - (v0 + v1)
    let a := min v0 sW
    let p := min (v0 - a) sV
    let q := v0 - a - p
    let b := min v1 ((sV - p) / 2)
    let c := v1 - b
    have hlead_raw : IsMonicLead2 (polyOf v) (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) :=
      isMonicLead2_mul
        (isMonicLead2_mul
          (isMonicLead2_mul
            (isMonicLead2_mul (isMonicLead2_pow (facP_spec K).1 p)
              (isMonicLead2_pow (facQ_spec K).1 q))
            (isMonicLead2_pow (facA_spec K).1 a))
          (isMonicLead2_pow (facB_spec K).1 b))
        (isMonicLead2_pow (facC_spec K).1 c)
    have he_eq : p • e10 + q • e10 + a • e10 + b • e01 + c • e01 =
        Finsupp.equivFunOnFinite.symm v.1 := by
      ext i; fin_cases i
      · change (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) 0 = v.1 0
        simp [e10, e01]
        dsimp only [v0, a, p, q, sW, sV]; omega
      · change (p • e10 + q • e10 + a • e10 + b • e01 + c • e01) 1 = v.1 1
        simp [e10, e01]
        dsimp only [v1, b, c]; omega
    rw [he_eq] at hlead_raw
    have hinv_raw :=
      peelInv2_mul
        (peelInv2_mul
          (peelInv2_mul
            (peelInv2_mul (peelInv2_pow (facP_spec K).2 p)
              (peelInv2_pow (facQ_spec K).2 q))
            (peelInv2_pow (facA_spec K).2 a))
          (peelInv2_pow (facB_spec K).2 b))
        (peelInv2_pow (facC_spec K).2 c)
    have hval := greedy_val_eq_valClosedD2 s L v0 v1 hW hV
    refine ⟨hlead_raw, fun w hw => ?_, fun u hu => ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hinv_raw.1 w hw
      rw [mem_peelT]
      simp only [vecW, vecU, vecV, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero,
        zero_add, one_mul]
      dsimp only [v0, v1, sV, sW, a, p, q, b, c] at h1 h2 h3 ⊢
      refine ⟨by omega, by omega, by omega⟩
    · have hu' := hinv_raw.2 u hu
      dsimp only [v0, v1, sV, sW, a, p, q, b, c] at hu' hval ⊢
      omega
  let vec (v : S) : peelT 2 s B L → K := fun w =>
    (polyOf v.1).coeff (Finsupp.equivFunOnFinite.symm w.1)
  have hker : ∀ v : S, (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)).mulVec (vec v) = 0 := by
    intro v
    funext u
    rw [Pi.zero_apply, kroneckerPascal_mulVec_eq_shift1_coeff' _ _ _ (hpoly_spec v.1).2.1 u]
    by_contra hnz
    have hge := (hpoly_spec v.1).2.2 (Finsupp.equivFunOnFinite.symm u.1) hnz
    have hvalA : A + 1 ≤ valClosedD2 s L (v.1.1 0) (v.1.1 1) := (Finset.mem_filter.mp v.2).2
    have huH := (mem_peelH.mp u.2).2
    have hge' : valClosedD2 s L (v.1.1 0) (v.1.1 1) ≤ 2 * u.1 0 + u.1 1 := hge
    simp only [vecU, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.sub_zero] at huH
    omega
  have hdiag : ∀ v : S, vec v v.1 ≠ 0 := by
    intro v
    dsimp only [vec]
    rw [(hpoly_spec v.1).1.1]
    exact one_ne_zero
  have hsupp_tri : ∀ (v : S) (w : peelT 2 s B L), vec v w ≠ 0 →
      w = v.1 ∨ peelKey2 (Finsupp.equivFunOnFinite.symm w.1) <
        peelKey2 (Finsupp.equivFunOnFinite.symm v.1.1) := by
    intro v w hw
    rcases (hpoly_spec v.1).1.2 (Finsupp.equivFunOnFinite.symm w.1) hw with heq | hlt
    · left; apply Subtype.ext; funext i; exact congrFun (congrArg DFunLike.coe heq) i
    · exact Or.inr hlt
  have hmain := matrix_rank_le_card_sub_of_unitriangular_ker
    (kroneckerPascalMat K (peelH 2 s A) (peelT 2 s B L)) S
    (fun w : peelT 2 s B L => peelKey2 (Finsupp.equivFunOnFinite.symm w.1))
    vec hker hdiag hsupp_tri
  rw [hScard, Fintype.card_coe] at hmain
  exact hmain

end

end ArkLib.ProximityGap.Frontier.JetContact.ExactPeelRankD2
