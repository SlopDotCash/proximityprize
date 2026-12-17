/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.ProofSystem.Whir.BatchSchedule
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Constraints
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Collision

/-! # WHIR shift queries and the error polynomial -/

@[expose] public section

namespace Whir.Spec

open Finset MvPolynomial LinearMvExtension ReedSolomon OracleComp
open scoped NNReal ENNReal

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}

omit [SampleableType F] in
private theorem shift_zero_count
    {t : ℕ} (a b : F) (x : Fin t → F)
    (h : ¬ (a = 0 ∧ b = 0 ∧ ∀ i, x i = 0)) :
    (univ.filter fun γ : F ↦
      a + γ * b + ∑ i : Fin t, γ ^ (i.val + 2) * x i = 0).card ≤ t + 1 := by
  let v : Fin (t + 2) → F := Fin.cases a (Fin.cases b x)
  have hne : v ≠ 0 := by
    intro he
    exact h ⟨congrFun he 0,
      congrFun he (Fin.succ 0), fun i ↦ congrFun he i.succ.succ⟩
  have hsum (γ : F) : (∑ i : Fin (t + 2), γ ^ i.val * v i) =
      a + γ * b + ∑ i : Fin t, γ ^ (i.val + 2) * x i := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [v, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
      Nat.zero_add, pow_one, add_assoc]
  have hh := BatchSchedule.power_evasion_le (t + 2) v hne
  rw [show t + 2 - 1 = t + 1 by omega] at hh
  simpa only [hsum] using hh

/-- A passing verifier gives a near word whose weighted error vanishes. For each query
tuple the nonzero error vectors cost at most one polynomial root bound per list member.
A zero vector requires a match to the out-of-domain answer, which determines a unique
candidate. Its ordinary agreement probability is charged just once. -/
theorem shift_prob
    {ι : Type} [Fintype ι] [Nonempty ι] (t : ℕ) [SampleableType (Fin t → ι)]
    (δ ℓ : ℝ≥0) (u : ι → F) (C : Set (ι → F))
    (L : Finset (ι → F)) (a b : (ι → F) → F)
    (P : ((Fin t → ι) × F) → Prop)
    (hfar : ¬ δᵣ(u, C) ≤ δ)
    (hL : (L.card : ℝ≥0) ≤ ℓ)
    (ha : ∀ v ∈ L, a v = 0 → v ∈ C)
    (hb : ∀ v ∈ L, ∀ w ∈ L, b v = 0 → b w = 0 → v = w)
    (hP : ∀ rs γ, P (rs, γ) → ∃ v ∈ L,
      a v + γ * b v + ∑ i : Fin t, γ ^ (i.val + 2) * (v (rs i) - u (rs i)) = 0) :
    Pr{let c ← $ᵗ ((Fin t → ι) × F)}[P c] ≤ ↑(shiftError F t δ ℓ) := by
  classical
  let bad := fun rs : Fin t → ι ↦ ∃ v ∈ L, a v = 0 ∧ b v = 0 ∧ ∀ i, v (rs i) - u (rs i) = 0
  have hbad : Pr{let rs ← $ᵗ (Fin t → ι)}[bad rs] ≤ ↑((1 - δ) ^ t : ℝ≥0) := by
    by_cases hex : ∃ v ∈ L, b v = 0
    · obtain ⟨v, hv, hvb⟩ := hex
      refine prob_queries_of_far t δ u v C bad hfar ?_
      rintro rs ⟨w, hw, hwa, hwb, hwrs⟩
      obtain rfl := hb v hv w hw hvb hwb
      exact ⟨ha _ hv hwa, fun i ↦ (sub_eq_zero.mp (hwrs i)).symm⟩
    · have hn : ∀ rs, ¬ bad rs := by
        rintro rs ⟨w, hw, _, hw', _⟩
        exact hex ⟨w, hw, hw'⟩
      rw [SampleableType.prEvent_uniformSample]
      simp [hn]
  rw [SampleableType.prEvent_uniformSample_prod, shiftError, ENNReal.coe_add]
  refine le_trans ?_ (add_le_add_left hbad _)
  suffices h : ∀ rs, ¬ bad rs → Pr{let γ ← $ᵗ F}[P (rs, γ)] ≤
      ↑(ℓ * (t + 1) / Fintype.card F : ℝ≥0) by
    simpa only [prEvent_norm] using
      prEvent_bind_le_prEvent_add ($ᵗ (Fin t → ι))
        (fun rs ↦ do let γ ← $ᵗ F; return (rs, γ)) bad P
        (ε := ↑(ℓ * (t + 1) / Fintype.card F : ℝ≥0))
        (fun rs hrs ↦ by simpa only [prEvent_norm] using h rs hrs)
  intro rs hrs
  rw [SampleableType.prEvent_uniformSample]
  let event := fun (v : ι → F) (γ : F) ↦
    a v + γ * b v + ∑ i : Fin t, γ ^ (i.val + 2) * (v (rs i) - u (rs i)) = 0
  have hc : (univ.filter (fun γ ↦ P (rs, γ))).card ≤ L.card * (t + 1) := by
    refine le_trans ?_ (card_filter_exists_le L event ?_)
    · refine card_le_card fun γ hγ ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact hP rs γ (mem_filter.mp hγ).2
    · intro v hv
      exact shift_zero_count (a v) (b v) (fun i ↦ v (rs i) - u (rs i))
        (fun h ↦ hrs ⟨v, hv, h⟩)
  rw [← ENNReal.coe_natCast, ← ENNReal.coe_natCast, ← ENNReal.coe_div (by positivity),
    ENNReal.coe_le_coe]
  refine div_le_div_of_nonneg_right ((Nat.cast_le.mpr hc).trans ?_) (by positivity)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

omit [DecidableEq F] [Fintype F] [SampleableType F] in
private theorem sum_eqTilde_mul_eval
    (g : F⦃≤ 1⦄[X Fin num_vars]) (x : Fin num_vars → F) (c : F) :
    ∑ b : Fin num_vars → Fin 2, g.val.eval (b : Fin num_vars → F) *
      (c * eqTilde x (b : Fin num_vars → F)) = c * g.val.eval x := by
  have h := aeval_multilinear_eq_sum_eqTilde g.property x
  rw [aeval_def, Algebra.algebraMap_self, eval₂_id] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have hsym : eqTilde x (b : Fin num_vars → F) = eqTilde (b : Fin num_vars → F) x :=
    eqPolynomial_symm x _
  rw [hsym, RingHom.id_apply]
  ring

omit [DecidableEq F] [Fintype F] [SampleableType F] in
/-- Boolean interpolation evaluates all shifted terms, including the out-of-domain point. -/
theorem sum_shift_terms {t : ℕ}
    (g : F⦃≤ 1⦄[X Fin num_vars]) (z0 : F) (zs : Fin t → F) (γ : F) :
    ∑ b : Fin num_vars → Fin 2, g.val.eval (b : Fin num_vars → F) *
      (∑ i : Fin (t + 1), γ ^ (i.val + 1) *
        ∏ j : Fin num_vars, ((Fin.cases z0 zs i ^ 2 ^ j.val) * (b j).val +
          (1 - Fin.cases z0 zs i ^ 2 ^ j.val) * (1 - ((b j).val : F)))) =
    γ * g.val.eval (powPoint num_vars z0) +
      ∑ j : Fin t, γ ^ (j.val + 2) * g.val.eval (powPoint num_vars (zs j)) := by
  simp only [mul_sum]
  rw [sum_comm]
  have h (i : Fin (t + 1)) := sum_eqTilde_mul_eval g
    (powPoint num_vars (Fin.cases z0 zs i)) (γ ^ (i.val + 1))
  simp only [eqTilde_eq_prod, powPoint] at h
  simp_rw [h]
  rw [Fin.sum_univ_succ]
  simp

omit [SampleableType F] [Fintype F] [DecidableEq F] in
/-- The new weight discrepancy has the old discrepancy as constant coefficient, the
out-of-domain discrepancy as linear coefficient and one discrepancy per queried position. -/
theorem checkSum_shift
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (v : Fin (2 ^ (log_order - k)) → F)
    (hv : v ∈ ReedSolomon.code
      (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F) (2 ^ (num_vars - k)))
    (z0 y0 : F) (rs : Fin t → Fin (2 ^ (log_order - k))) (γ : F) (vals : Fin t → F) :
    let g := codewordMle (domain.subdomain k) (num_vars - k) v
    let next := nextStatement domain k statement statement.target α z0 y0 rs γ vals
    checkSum g next.weightPolynomial.val - next.target =
      (checkSum g (Utils.foldWeight statement.weightPolynomial.val α) - statement.target) +
      γ * (g.eval (powPoint (num_vars - k) z0) - y0) +
      ∑ i : Fin t, γ ^ (i.val + 2) * (v (rs i) - vals i) := by
  let g : F⦃≤ 1⦄[X Fin (num_vars - k)] :=
    ⟨codewordMle (domain.subdomain k) (num_vars - k) v, codewordMle_multilinear _ hv⟩
  have he (i : Fin (2 ^ (log_order - k))) :
      g.val.eval (powPoint (num_vars - k) (domain.subdomain k i)) = v i := by
    rw [show g.val = codewordMle (domain.subdomain k) (num_vars - k) v from rfl,
      eval_codewordMle _ hv]
    exact toPolynomial_eval_at_domain (c := ⟨v, hv⟩) (i := i)
  simp only [nextStatement, checkSum, toWeightAssignment, map_add, map_mul,
    map_sum, map_pow, map_prod, map_sub, map_one, eval_C, eval_X, Fin.cases_zero,
    Fin.cases_succ, sum_add_distrib]
  rw [sum_shift_terms g z0 (domain.subdomain k ∘ rs) γ]
  simp only [Function.comp_apply, he, mul_sub, sum_sub_distrib]
  ring

end Whir.Spec
