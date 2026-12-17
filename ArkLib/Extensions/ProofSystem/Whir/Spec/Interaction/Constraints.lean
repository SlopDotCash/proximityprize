/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Data.Finset.QueryCount
public import ArkLib.Data.Probability.Instances
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Soundness

/-! # WHIR encoding, weight constraints and sampled agreement -/

@[expose] public section

namespace Whir.Spec

open Finset MvPolynomial LinearMvExtension ReedSolomon OracleComp
open scoped NNReal ENNReal

variable {F : Type} [Field F] [DecidableEq F]
  {log_order num_vars : ℕ}

omit [DecidableEq F] in
/-- WHIR encoding evaluates the power contraction of a multilinear polynomial. -/
theorem encode_eq_evalOnPoints
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (g : F⦃≤ 1⦄[X Fin num_vars]) :
    encode domain g = evalOnPoints domain (powAlgHom g.val) := by
  funext i
  exact (eval_powAlgHom g.val (domain i)).symm

omit [Field F] in
/-- A check can pass only when the candidate is a codeword and all the sampled positions
agree. If no transcript passes, no property of the code is needed. Otherwise the one
exhibited codeword bounds the agreement fraction. Repeated positions count with multiplicity. -/
theorem prob_queries_of_far
    {ι : Type} [Fintype ι] [Nonempty ι] (t : ℕ) [SampleableType (Fin t → ι)]
    (δ : ℝ≥0) (u v : ι → F) (C : Set (ι → F))
    (P : (Fin t → ι) → Prop)
    (hfar : ¬ δᵣ(u, C) ≤ δ)
    (hP : ∀ rs, P rs → v ∈ C ∧ ∀ i, u (rs i) = v (rs i)) :
    Pr{let rs ← $ᵗ (Fin t → ι)}[P rs] ≤ ↑((1 - δ) ^ t : ℝ≥0) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  by_cases hp : ∃ rs, P rs
  case neg =>
    simp [not_exists.mp hp]
  obtain ⟨rs, hrs⟩ := hp
  have hdist : δ < (Code.relHammingDist u v : ℝ≥0) :=
    ENNReal.coe_lt_coe.mp ((lt_of_not_ge hfar).trans_le
      (Code.relDistFromCode_le_relDist_to_mem u v (hP rs hrs).1))
  let good := univ.filter (fun i ↦ u i = v i)
  have hsplit : good.card + hammingDist u v = Fintype.card ι := by
    exact (card_filter_add_card_filter_not (s := univ) (fun i ↦ u i = v i)).trans card_univ
  have hcard : (univ.filter P).card ≤ good.card ^ t := by
    rw [← card_filter_forall_mem_fin good t]
    refine card_le_card fun s hs ↦ mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, (hP s (mem_filter.mp hs).2).2 i⟩
  have hn : (Fintype.card ι : ℝ≥0) ≠ 0 := by positivity
  have hsum : (good.card : ℝ≥0) / Fintype.card ι + (Code.relHammingDist u v : ℝ≥0) = 1 := by
    rw [Code.relHammingDist, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_natCast,
      ← add_div, ← Nat.cast_add, hsplit, div_self hn]
  have hag : (good.card : ℝ≥0) / Fintype.card ι ≤ 1 - δ := by
    rw [eq_tsub_of_add_eq hsum]
    exact tsub_le_tsub_left hdist.le _
  have hfrac := pow_le_pow_left₀ (by positivity) hag t
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow] at hfrac
  rw [Fintype.card_fun, Fintype.card_fin, ← ENNReal.coe_natCast, ← ENNReal.coe_natCast,
    ← ENNReal.coe_div (by positivity)]
  exact ENNReal.coe_le_coe.mpr ((div_le_div_of_nonneg_right (by exact_mod_cast hcard)
    (by positivity)).trans hfrac)

omit [DecidableEq F] in
/-- Decoding an encoded multilinear polynomial recovers that polynomial when the domain
is large enough. The weight constraint thus transfers to the encoded word. -/
theorem encoded_constraint
    (domain : Domain.SmoothCosetFftDomain log_order F) (hd : num_vars ≤ log_order)
    (g : F⦃≤ 1⦄[X Fin num_vars])
    (w : MvPolynomial (Fin (num_vars + 1)) F) (σ : F)
    (hw : weightConstraint g.val w σ) :
    encode domain g ∈ constrainedCode domain num_vars w σ := by
  classical
  rw [encode_eq_evalOnPoints]
  have hdeg : (powAlgHom g.val).degree < ↑(2 ^ num_vars : ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    exact WithBot.coe_lt_coe.mpr ((natDegree_powAlgHom_le g.property).trans_lt
      (Nat.sub_one_lt (Nat.two_pow_pos _).ne'))
  have hsize : 2 ^ num_vars ≤ Fintype.card (Fin (2 ^ log_order)) := by
    rw [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) hd
  let D : Fin (2 ^ log_order) ↪ F := domain
  have hc : evalOnPoints D (powAlgHom g.val) ∈ ReedSolomon.code D (2 ^ num_vars) :=
    evalOnPoints_mem_code_of_degree_lt (α := D) hdeg
  have hpoly : linearMvExtension (toPolynomialLT ⟨_, hc⟩) = g.val := by
    apply powAlgHom_injOn _ g.property
    · rw [powAlgHom_linearMvExtension]
      exact toPolynomial_evalWord_of_degree_lt hdeg hsize
    · exact (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ ↦
        degreeOf_linearMvExtension_le
  refine ⟨hc, ?_⟩
  dsimp only
  rw [hpoly]
  exact hw

omit [DecidableEq F] in
/-- Folding a weight fixes the coordinates immediately after its first variable. -/
theorem eval_foldWeight
    {k : ℕ} (w : MvPolynomial (Fin (num_vars + 1)) F)
    (α : Fin k → F) (z : F) (x : Fin (num_vars - k) → F) :
    (Utils.foldWeight w α).eval (Fin.cases z x) =
      w.eval (Fin.cases z (fun i ↦ if h : i.val < k then α ⟨i.val, h⟩
        else x ⟨i.val - k, by omega⟩)) := by
  rw [Utils.foldWeight, eval_eval₂]
  have he : (eval (Fin.cases z x)).comp C = RingHom.id F := by ext; simp
  rw [he, eval₂_id]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    simp only [Fin.cases_succ]
    split
    · simp
    · rw [eval_X]
      rfl

omit [DecidableEq F] in
/-- The multilinear extension chosen by the out-of-domain test is multilinear. -/
theorem codewordMle_multilinear
    (D : Domain.SmoothCosetFftDomain log_order F)
    {v : Fin (2 ^ log_order) → F}
    (hv : v ∈ ReedSolomon.code (D : Fin (2 ^ log_order) ↪ F) (2 ^ num_vars)) :
    codewordMle D num_vars v ∈ F⦃≤ 1⦄[X Fin num_vars] := by
  rw [codewordMle, dite_eq_left hv]
  exact (mem_restrictDegree_iff_degreeOf_le _ _).mpr fun _ ↦ degreeOf_linearMvExtension_le

omit [DecidableEq F] in
/-- A codeword meets a WHIR weight constraint exactly when its decoded polynomial does. -/
theorem codewordMle_constraint
    (D : Domain.SmoothCosetFftDomain log_order F)
    {v : Fin (2 ^ log_order) → F}
    (hv : v ∈ ReedSolomon.code (D : Fin (2 ^ log_order) ↪ F) (2 ^ num_vars))
    (w : MvPolynomial (Fin (num_vars + 1)) F) (σ : F) :
    v ∈ constrainedCode D num_vars w σ ↔ weightConstraint (codewordMle D num_vars v) w σ := by
  rw [codewordMle, dite_eq_left hv]
  rw [Subsingleton.elim (fun a b : Fin (2 ^ log_order) ↦ Classical.propDecidable (a = b))
    (inferInstance : DecidableEq (Fin (2 ^ log_order)))]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩

/-- Weighted sum over the Boolean cube, with the first variable set to the polynomial value. -/
noncomputable def checkSum
    (g : MvPolynomial (Fin num_vars) F) (w : MvPolynomial (Fin (num_vars + 1)) F) : F :=
  ∑ b : Fin num_vars → Fin 2, w.eval (toWeightAssignment g b)

omit [DecidableEq F] in
/-- With no challenges, the weight gives the original sum. -/
theorem checkSum_fold_zero
    (g : MvPolynomial (Fin num_vars) F) (w : MvPolynomial (Fin (num_vars + 1)) F) :
    checkSum g (Utils.foldWeight w (Fin.elim0 : Fin 0 → F)) = checkSum g w := by
  refine sum_congr rfl fun b _ ↦ ?_
  have h := eval_foldWeight w (Fin.elim0 : Fin 0 → F) (g.eval (b : Fin num_vars → F))
    (b : Fin num_vars → F)
  simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero] at h
  exact h

end Whir.Spec
