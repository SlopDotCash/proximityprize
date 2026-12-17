/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

The theorem statements are adapted from NethermindEth/ArkLibFri,
branch Ferinko/newWhir, revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
The proofs are downstream contributions.
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.SumcheckCompleteness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.RoundSoundness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.VerifierCorrectness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Completeness
public import ArkLib.OracleReduction.LiftContext.Purity
public import ArkLib.OracleReduction.Composition.Sequential.OracleCompleteness
public import ArkLib.OracleReduction.LogicStep

/-! # Perfect completeness of the WHIR fold and final checks -/

@[expose] public section

namespace Whir.Spec.Completeness

open OracleComp OracleSpec ProtocolSpec MvPolynomial LinearMvExtension ReedSolomon

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}
  {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

open ProximityGap
variable [Inhabited F]

private theorem fold_support [NeZero degZ] [NeZero degX]
    (oSpec : OracleSpec ι) (D : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ)
    (s : Statement F num_vars degZ degX) (q : Sumcheck.Spec.StatementRound F num_vars k)
    (os : ∀ i, OracleStatementPre D i) (w : WitnessPreSumcheck F num_vars)
    (x : FullTranscript (foldPSpec D k t) ×
      (Statement F (num_vars - k) degZ degX × ∀ i, OracleStatementPre (D.subdomain k) i) ×
      WitnessPreSumcheck F (num_vars - k))
    (hx : x ∈ support ((foldProver oSpec D num_vars k t).run ((s, q), os) w)) :
    let g := foldMle k w.f_hat q.challenges
    let z : F := x.1.challenges foldPSpec.outOfDomainSample
    let y := g.val.eval (powPoint (num_vars - k) z)
    let rs := Challenges.shiftQueries x.1.challenges
    let γ := Challenges.combinationRandomness x.1.challenges
    x.2.2.f_hat = g ∧
    x.1.messages foldPSpec.outOfDomainAnswer = y ∧
    x.2.1.2 .CodeWord = x.1.messages foldPSpec.foldedFunction ∧
    OracleStatement.codewordWord (D.subdomain k) (x.2.1.2 .CodeWord) = encode (D.subdomain k) g ∧
    x.2.1.1 = Soundness.foldOutputStatement D k s q (encode (D.subdomain k) g) z y rs γ := by
  unfold Prover.run at hx
  erw [Prover.runToRound_succ (3 : Fin 4), Prover.runToRound_succ (2 : Fin 4),
    Prover.runToRound_succ (1 : Fin 4), Prover.runToRound_succ (0 : Fin 4),
    Prover.processRound_of_dir_eq_V_to_P (3 : Fin 4) rfl,
    Prover.processRound_of_dir_eq_P_to_V (2 : Fin 4) rfl,
    Prover.processRound_of_dir_eq_V_to_P (1 : Fin 4) rfl,
    Prover.processRound_of_dir_eq_P_to_V (0 : Fin 4) rfl] at hx
  erw [Prover.runToRound_zero_of_prover_first] at hx
  simp only [foldProver, liftM, monadLift,
    MonadLift.monadLift, OracleComp.liftComp_pure, monad_norm, mem_support_bind_iff,
    mem_support_pure_iff] at hx
  obtain ⟨z, _, c, _, rfl⟩ := hx
  have he : (foldMle k w.f_hat q.challenges).val =
      w.f_hat.val.eval₂ C (fun v ↦ if h : v.val < k.val
        then C (q.challenges ⟨v.val, h⟩)
        else MvPolynomial.X (⟨v.val - k.val, by omega⟩ : Fin (num_vars - k.val))) := by
    simp only [foldMle, Fin.vappend_eq_append]
    congr 1
    funext i
    simp [Fin.append, Fin.addCases]
    split <;> rfl
  refine ⟨Subtype.ext he.symm, ?_, rfl, ?_, ?_⟩
  · dsimp only
    rw [he]
    rfl
  · unfold encode
    dsimp only
    rw [he]
    rfl
  · simp only [Soundness.foldOutputStatement, nextStatement, he]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp [Vector.get_eq_getElem, add_assoc, encode, he]
      rfl
    · apply Subtype.ext
      congr 4
      apply Finset.sum_congr rfl
      intro i _
      cases i using Fin.cases <;> rfl

/-- Perfect completeness of the fold step. -/
theorem foldReduction_perfectCompleteness
    [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (h_domain : num_vars ≤ log_order) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).perfectCompleteness
      init impl (relationMid domain num_vars k)
      (relationPre (domain.subdomain k) (num_vars - k)) := by
  apply Reduction.perfectCompleteness_of_guarded_prover_support _
    (Soundness.foldGuarded oSpec domain k t h_domain)
  rintro ⟨⟨s, q⟩, os⟩ w h ⟨tr, ⟨v, vo⟩, wt⟩ hx
  obtain ⟨hg, hy, ho, hw, hv⟩ := fold_support oSpec domain k t s q os w _ hx
  let f := OracleStatement.codewordWord domain (os .CodeWord)
  let g := foldMle k w.f_hat q.challenges
  have he : f = encode domain w.f_hat := h.1
  have hf : iteratedFoldWord domain f k q.challenges = encode (domain.subdomain k) g := by
    rw [he, fold_encode domain k h_domain]
  let z : F := tr.challenges foldPSpec.outOfDomainSample
  let c : (Fin t → Fin (2 ^ (log_order - k))) × F :=
    tr.challenges foldPSpec.shiftQueriesAndCombinationRandomness
  let y := g.val.eval (powPoint (num_vars - k) z)
  have hstep := honest_foldRound domain k h_domain
    {s with target := q.target} q.challenges f w h z c
  change tr.messages foldPSpec.outOfDomainAnswer = y at hy
  change vo .CodeWord = tr.messages foldPSpec.foldedFunction at ho
  change wt.f_hat = g at hg
  change OracleStatement.codewordWord _ (vo .CodeWord) = encode (domain.subdomain k) g at hw
  change v = Soundness.foldOutputStatement domain k s q (encode (domain.subdomain k) g)
    z y c.1 c.2 at hv
  have ha : (v, vo) = (Soundness.foldGuarded (degZ := degZ) (degX := degX)
      oSpec domain k t h_domain).out ((s, q), os) tr := by
    apply Prod.ext
    · change v = Soundness.foldOutputStatement domain k s q
        (iteratedFoldWord domain f k q.challenges) z
        (tr.messages foldPSpec.outOfDomainAnswer) c.1 c.2
      rw [hf, hy, hv]
    · funext i
      fin_cases i
      exact ho
  refine ⟨rfl, ?_, ha⟩
  rw [← ha]
  change IsHonest (domain.subdomain k) 0 v v.target Fin.elim0
    (OracleStatement.codewordWord _ (vo .CodeWord)) wt.f_hat
  rw [hf] at hstep
  rw [hg, hw, hv]
  exact hstep

/-- Perfect completeness of the final step. -/
theorem reductionFinal_perfectCompleteness
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params).perfectCompleteness
      init impl
      (relationMid
        (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
        (numVarsRec num_vars params.num_sumcheck_rounds params.num_whir_rounds)
        ⟨params.num_sumcheck_rounds params.num_whir_rounds,
          params.num_sumcheck_rounds_lt (round := Fin.last _)⟩)
      Set.univ := by
  apply Reduction.perfectCompleteness_of_guarded_prover_support _
    (Soundness.finalGuarded oSpec domain params h_domain)
  rintro ⟨⟨s, q⟩, os⟩ w h x hx
  change x ∈ support ((proverFinal (degZ := degZ) (degX := degX) oSpec domain params).run
    ((s, q), os) w) at hx
  unfold Prover.run at hx
  erw [Prover.runToRound_succ (1 : Fin 2), Prover.runToRound_succ (0 : Fin 2),
    Prover.processRound_of_dir_eq_V_to_P (1 : Fin 2) rfl,
    Prover.processRound_of_dir_eq_P_to_V (0 : Fin 2) rfl,
    Prover.runToRound_zero_of_prover_first] at hx
  simp only [proverFinal, liftM, monadLift,
    MonadLift.monadLift, OracleComp.liftComp_pure, monad_norm, mem_support_bind_iff,
    mem_support_pure_iff] at hx
  obtain ⟨rs, _, rfl⟩ := hx
  refine ⟨?_, Set.mem_univ _, rfl⟩
  simp only [Soundness.finalGuarded, decide_eq_true_eq]
  let i := params.num_whir_rounds
  let m := numVarsRec num_vars params.num_sumcheck_rounds i
  let D := subdomainRec domain params.num_sumcheck_rounds i
  let k : Fin (m + 1) := ⟨params.num_sumcheck_rounds i,
    params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
  have hd : m ≤ subdomainRec_aux log_order params.num_sumcheck_rounds i := by
    unfold m
    rw [numVarsRec_eq, subdomainRec_aux_eq]
    exact Nat.sub_le_sub_right h_domain _
  exact honest_finalRound D k (t := params.num_queries i) hd
    { s with target := q.target } q.challenges
    (OracleStatement.codewordWord D (os .CodeWord)) w h rs

end Whir.Spec.Completeness
