/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from NethermindEth/ArkLibFri, branch Ferinko/newWhir,
revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
-/
module

public import ArkLib.Data.CodingTheory.ProximityGap.Folding.Multilinear
public import ArkLib.Data.Fin.Tuple.Lemmas
public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.Interactive.Choreo.Completeness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Soundness

/-! # WHIR perfect completeness from honest round identities

The honest sumcheck round follows from the Boolean sumcheck relation. Folding the encoded
word fixes the corresponding variables of the multilinear polynomial, including the case of
zero folds. Boolean interpolation then supplies the shift terms in the new target. These
identities imply perfect completeness of the scripts for every challenge oracle.
-/

@[expose]
public section Public

namespace Whir

namespace Spec

open Interactive Interactive.Choreo OracleComp MvPolynomial

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` after `k` sumcheck rounds. -/
def roundRelation
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : ℕ) :
    Set
      ((SumcheckStatement F num_vars degZ degX k × (wordSlot F log_order).bundle.Data) ×
        WitnessPreSumcheck F num_vars) :=
  { x | IsHonest domain k x.1.1.1 x.1.1.1.target x.1.1.2 x.1.2 x.2.f_hat }

section Honest

open Finset

omit [DecidableEq F] in
private theorem eval_composed
    (f : F⦃≤ 1⦄[X Fin num_vars])
    (w : WeightPolynomial F num_vars degZ degX)
    (x : Fin num_vars → F) :
    (Witness.composePolynomials f w).val.eval x =
      w.val.eval (Fin.cases (f.val.eval x) x) := by
  simp only [Witness.composePolynomials, MvPolynomial.eval_eval₂]
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id F := by ext; simp
  rw [he, MvPolynomial.eval₂_id]
  congr 2
  funext i
  cases i using Fin.cases <;> simp

omit [DecidableEq F] in
/-- The round relation uses the canonical Boolean sumcheck relation and the WHIR encoding. -/
theorem isHonest_iff_sumcheck
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (i : Fin (num_vars + 1))
    (statement : Statement F num_vars degZ degX)
    (α : Fin i → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars) :
    (((statement, α), f), w) ∈ roundRelation domain i ↔
      f = encode domain w.f_hat ∧
      (((⟨statement.target, α⟩ : Sumcheck.Spec.StatementRound F num_vars i),
        fun _ ↦ Witness.composePolynomials w.f_hat statement.weightPolynomial), ()) ∈
          Sumcheck.Spec.relationRound F num_vars (degZ + degX) (booleanDomain F) i := by
  simp only [roundRelation, Set.mem_ofPred_eq, IsHonest, Sumcheck.Spec.relationRound]
  apply and_congr_right
  intro _
  refine iff_of_eq (congrArg (· = statement.target) ?_)
  refine Finset.sum_bij (fun b _ ↦ (booleanDomain F) ∘ b) ?_ ?_ ?_ ?_
  · intro b _
    exact Fintype.mem_piFinset.mpr fun j ↦ mem_map.mpr ⟨b j, mem_univ _, rfl⟩
  · intro a _ b _ hab
    exact funext fun j ↦ (booleanDomain F).injective (congrFun hab j)
  · intro x hx
    have hx' := Fintype.mem_piFinset.mp hx
    choose b _ hb using fun j ↦ mem_map.mp (hx' j)
    exact ⟨b, mem_univ _, funext hb⟩
  · intro b _
    rw [eval_composed]
    have he : (Fin.append α (booleanDomain F ∘ b) ∘
        Fin.cast (by omega : num_vars = i.val + (num_vars - i.val))) =
        (fun v : Fin num_vars ↦ if h : v.val < i.val then α ⟨v.val, h⟩
          else ((b ⟨v.val - i.val, by omega⟩).val : F)) := by
      funext v
      simp [Function.comp_def, Fin.append, Fin.addCases, booleanDomain]
      split <;> rfl
    rw [he]

omit [DecidableEq F] in
/-- The honest round polynomial passes the sumcheck check and keeps the relation. -/
theorem honest_sumcheckRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k)
    (statement : Statement F num_vars degZ degX)
    (α : Fin j → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain j) :
    letI h :=
      Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) (j.castLE (by omega)) α
        (Witness.composePolynomials w.f_hat statement.weightPolynomial)
    h.val.eval 0 + h.val.eval 1 = statement.target ∧
    ∀ a, ((({ statement with target := h.val.eval a }, Fin.snoc α a), f), w) ∈
      roundRelation domain (j + 1) := by
  let i : Fin num_vars := j.castLE (by omega)
  let p := Witness.composePolynomials w.f_hat statement.weightPolynomial
  let stmt : Sumcheck.Spec.StatementRound F num_vars i.castSucc := ⟨statement.target, α⟩
  obtain ⟨hf, hs⟩ := (isHonest_iff_sumcheck domain i.castSucc statement α f w).mp h_rel
  constructor
  · have he := Sumcheck.Spec.SingleRound.projected_sum_of_relationRound F num_vars
      (degZ + degX) (booleanDomain F) i stmt p hs
    have hlist := Multiset.sum_map_toList (univ.map (booleanDomain F)).1
      (fun x ↦ (Sumcheck.Spec.SingleRound.projectedRoundPolynomial F num_vars (degZ + degX)
        (booleanDomain F) i stmt.challenges p).val.eval x)
    change _ = ∑ a ∈ univ.map (booleanDomain F), _ at hlist
    have hsum := hlist.symm.trans he
    rw [Finset.sum_map, Fin.sum_univ_two] at hsum
    simpa [stmt, booleanDomain] using hsum
  · intro a
    apply (isHonest_iff_sumcheck domain i.succ _ _ _ _).mpr
    exact ⟨hf, Sumcheck.Spec.SingleRound.relationRound_projected_output F num_vars
      (degZ + degX) (booleanDomain F) i stmt p a⟩

open ProximityGap LinearMvExtension ReedSolomon

omit [DecidableEq F] in
private theorem foldMle_eq_subst
    (k : Fin (num_vars + 1)) (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F) :
    (foldMle k g α).val = g.val.aeval (fun i ↦
      if h : i.val < k.val then C (α ⟨i.val, h⟩) else
        MvPolynomial.X (⟨i.val - k.val, by omega⟩ : Fin (num_vars - k.val))) := by
  simp only [foldMle, Fin.vappend_eq_append, aeval_def]
  congr 1
  funext i
  simp [Fin.append, Fin.addCases]
  split <;> rfl

omit [DecidableEq F] in
/-- Evaluating the folded polynomial appends the evaluation point to the challenges. -/
theorem eval_foldMle
    (k : Fin (num_vars + 1)) (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F)
    (b : Fin (num_vars - k) → F) :
    (foldMle k g α).val.eval b =
      g.val.eval fun i ↦ if h : i.val < k.val then α ⟨i.val, h⟩
        else b ⟨i.val - k.val, by omega⟩ := by
  rw [foldMle_eq_subst, aeval_def, eval_eval₂]
  have he : (eval b).comp (algebraMap F (MvPolynomial (Fin (num_vars - k)) F)) = RingHom.id F :=
    by ext; simp
  rw [he, eval₂_id]
  congr 2
  funext i
  split <;> simp

omit [DecidableEq F] in
private theorem encode_eq_evalOnPoints
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (g : F⦃≤ 1⦄[X Fin num_vars]) :
    encode domain g = evalOnPoints domain (powAlgHom g.val) := by
  funext i
  exact (eval_powAlgHom g.val (domain i)).symm

/-- An honest word folds to the encoding of the partial evaluation. With no challenges,
the word and the evaluation domain are unchanged. -/
theorem fold_encode
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (hd : num_vars ≤ log_order)
    (g : F⦃≤ 1⦄[X Fin num_vars]) (α : Fin k → F) :
    iteratedFoldWord domain (encode domain g) k α =
      encode (domain.subdomain k) (foldMle k g α) := by
  by_cases hk : k.val = 0
  · have hk' : k = 0 := Fin.ext hk
    subst k
    simp only [Fin.val_zero, Domain.CosetFftDomain.subdomain_zero_eq_self]
    funext i
    change g.val.eval (powPoint num_vars (domain i)) =
      (foldMle 0 g α).val.eval (powPoint num_vars (domain i))
    have he := eval_foldMle (0 : Fin (num_vars + 1)) g α (powPoint num_vars (domain i))
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero] at he
    exact he.symm
  · let : FoldingContext k.val num_vars log_order :=
      FoldingContext.mk' (by omega) (by omega) hd
    rw [iteratedFoldWord_eq_evalOnPoints_powAlgHom (g := g) (encode_eq_evalOnPoints domain g),
      encode_eq_evalOnPoints, foldMle_eq_subst]

omit [DecidableEq F] in
private theorem eval_foldWeight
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

omit [DecidableEq F] in
/-- The extra equality terms in the weight polynomial contribute exactly the out-of-domain
evaluation and the queried values, with their prescribed powers of the challenge. -/
private theorem sum_shift_terms {t : ℕ}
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

/-- The honest fold keeps the relation (Claim 4.15 of [ACFY24b]). -/
theorem honest_foldRound
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k)
    (z0 : F)
    (c : (Fin t → Fin (2 ^ (log_order - k))) × F) :
    (((nextStatement domain k statement statement.target α z0
          ((foldMle k w.f_hat α).val.eval (powPoint (num_vars - k) z0)) c.1 c.2
          (fun j ↦ ProximityGap.iteratedFoldWord domain f k α (c.1 j)),
        (Fin.elim0 : Fin 0 → F)),
      encode (domain.subdomain k) (foldMle k w.f_hat α)),
      (⟨foldMle k w.f_hat α⟩ : WitnessPreSumcheck F (num_vars - k))) ∈
      roundRelation (domain.subdomain k) 0 := by
  obtain ⟨hf, hs⟩ := h_rel
  simp only at hf hs
  subst f
  rw [fold_encode domain k h_domain]
  refine ⟨rfl, ?_⟩
  simp only [nextStatement, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, map_add, map_mul,
    map_sum, map_pow, map_prod, map_sub, map_one, eval_C, eval_X, Fin.cases_zero,
    Fin.cases_succ, sum_add_distrib]
  rw [sum_shift_terms (foldMle k w.f_hat α) z0 (domain.subdomain k ∘ c.1) c.2]
  simp only [eval_foldWeight, encode, eval_foldMle, Function.comp_apply]
  rw [hs, add_assoc]

/-- The honest final polynomial passes the final checks (Claim 4.15 of [ACFY24b]). -/
theorem honest_finalRound
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    {t : ℕ}
    (h_domain : num_vars ≤ log_order)
    (statement : Statement F num_vars degZ degX)
    (α : Fin k → F)
    (f : Fin (2 ^ log_order) → F)
    (w : WitnessPreSumcheck F num_vars)
    (h_rel : (((statement, α), f), w) ∈ roundRelation domain k)
    (rs : Fin t → Fin (2 ^ (log_order - k))) :
    finalCheck domain k statement statement.target α (foldMle k w.f_hat α) rs
      (fun ℓ ↦ ProximityGap.iteratedFoldWord domain f k α (rs ℓ)) := by
  obtain ⟨hf, hs⟩ := h_rel
  simp only at hf hs
  subst f
  rw [fold_encode domain k h_domain]
  refine ⟨fun _ ↦ rfl, ?_⟩
  simp only [eval_foldMle]
  exact hs

end Honest

section Rounds

/-- Perfect completeness of sumcheck round `j`. -/
theorem sumcheckRound_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    {k : Fin (num_vars + 1)}
    (j : Fin k) :
    PerfectlyComplete (sumcheckRound (degZ := degZ) (degX := degX) (log_order := log_order) j)
      (roundRelation domain j) (roundRelation domain (j + 1)) := by
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  obtain ⟨h_sum, h_next⟩ := honest_sumcheckRound domain j statement α f w h_rel
  simp only [Choreo.jointRun, sumcheckRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_check, Choreo.jointRunAux_challenge, Choreo.jointRunAux_proverUpdate,
    Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal, Set.mem_univ,
    true_and, VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := h_obs
  exact ⟨by simpa using h_sum, h_next a⟩

omit [DecidableEq F] in
/-- Perfect completeness of the fold round. -/
theorem foldRound_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (foldRound (degZ := degZ) (degX := degX) domain k t)
      (roundRelation domain k) (roundRelation (domain.subdomain k) 0) := by
  classical
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, foldRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_sendOracle, Choreo.jointRunAux_challenge,
    Choreo.jointRunAux_proverUpdate, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage,
    Choreo.support_simulateQ_liftChalChallenge, Choreo.support_simulateQ_liftChalOracle,
    Choreo.support_drawRootChal, Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    eval_readFold domain _ (by omega : k.val ≤ log_order), VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨z0, _, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h_obs
  exact ⟨rfl, honest_foldRound domain k h_domain statement α f w h_rel z0 c⟩

/-- Perfect completeness of the final round. -/
theorem finalRound_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (finalRound (degZ := degZ) (degX := degX) domain k t)
      (roundRelation domain k) Set.univ := by
  rintro ⟨⟨statement, α⟩, f⟩ w h_rel obs h_obs
  simp only [Choreo.jointRun, finalRound, withInputOracles, Choreo.jointRunAux_send,
    Choreo.jointRunAux_challenge, Choreo.jointRunAux_finish, Choreo.liftUnif_pure, pure_bind,
    simulateQ_pure, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    exists_prop, Choreo.support_simulateQ_liftChalMessage, Choreo.support_drawRootChal,
    Set.mem_univ, true_and, VerifierComp.eval_monadBind,
    eval_readFold domain _ (by omega : k.val ≤ log_order), VerifierComp.eval_check,
    VerifierComp.eval_monadPure] at h_obs
  obtain ⟨_, ⟨rs, rfl⟩, rfl⟩ := h_obs
  refine ⟨?_, Set.mem_univ _⟩
  simp only [List.append_nil, List.nil_append, List.all_cons, List.all_nil, Bool.and_true,
    Bool.true_and, decide_eq_true_eq, ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
  exact honest_finalRound domain k h_domain statement α f w h_rel rs

end Rounds

section Protocol

/-- Perfect completeness of a WHIR iteration. -/
theorem iteration_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (iteration (degZ := degZ) (degX := degX) domain k t)
      (roundRelation domain 0) (roundRelation (domain.subdomain k) 0) :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x) (tail := fun x ↦ foldRound domain k t x)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    (foldRound_perfectlyComplete domain k t h_domain)

/-- Perfect completeness of the last WHIR iteration. -/
theorem lastIteration_perfectlyComplete
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (lastIteration (degZ := degZ) (degX := degX) domain k t)
      (roundRelation domain 0) Set.univ :=
  PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun j ↦ SumcheckStatement F num_vars degZ degX j)
    (B := fun _ ↦ (wordSlot F log_order).bundle)
    (W := fun _ ↦ WitnessPreSumcheck F num_vars)
    (p := fun _ ↦ sumcheckProtocolSpec F degZ degX)
    k (body := fun j x ↦ sumcheckRound j x) (tail := fun x ↦ finalRound domain k t x)
    (roundRelation domain)
    (fun j ↦ sumcheckRound_perfectlyComplete domain j)
    (finalRound_perfectlyComplete domain k t h_domain)

/-- Perfect completeness of WHIR. -/
theorem whir_perfectlyComplete
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order) :
    PerfectlyComplete (whir (degZ := degZ) (degX := degX) domain params)
      (roundRelation domain 0) Set.univ := by
  have h_round (i : ℕ) :
      numVarsRec num_vars params.num_sumcheck_rounds i ≤
        subdomainRec_aux log_order params.num_sumcheck_rounds i := by
    rw [numVarsRec_eq, subdomainRec_aux_eq]
    exact Nat.sub_le_sub_right h_domain _
  exact PerfectlyComplete.repeatUp (m := .oracle)
    (T := fun i ↦
      SumcheckStatement F (numVarsRec num_vars params.num_sumcheck_rounds i) degZ degX 0)
    (B := fun i ↦ (wordSlot F (subdomainRec_aux log_order params.num_sumcheck_rounds i)).bundle)
    (W := fun i ↦ WitnessPreSumcheck F (numVarsRec num_vars params.num_sumcheck_rounds i))
    (p := fun i ↦
      iterationProtocolSpec F (subdomainRec_aux log_order params.num_sumcheck_rounds i) degZ degX
        (params.num_sumcheck_rounds i) (params.num_queries i))
    params.num_whir_rounds
    (body := fun i x ↦
      iteration (subdomainRec domain params.num_sumcheck_rounds i)
        ⟨params.num_sumcheck_rounds i, params.num_sumcheck_rounds_lt (round := i.castSucc)⟩
        (params.num_queries i) x)
    (tail := fun x ↦
      lastIteration (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
        (params.num_queries params.num_whir_rounds) x)
    (fun i ↦ roundRelation (subdomainRec domain params.num_sumcheck_rounds i) 0)
    (fun i ↦ iteration_perfectlyComplete _ _ _ (h_round i))
    (lastIteration_perfectlyComplete _ _ _ (h_round _))

/-- Completeness of WHIR with error `0`, for every challenge oracle. -/
theorem whir_completeness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order)
    (oracle : StatefulOracle unifSpec
      (challengeSpec oracleRoles (whirProtocolSpec F log_order degZ degX params))) :
    (Choreo.oracleReduction (whir (degZ := degZ) (degX := degX) domain params)).completeness
      oracle (roundRelation domain 0) Set.univ 0 :=
  (whir_perfectlyComplete domain params h_domain).completeness oracle

end Protocol

end Spec

end Whir

end Public
