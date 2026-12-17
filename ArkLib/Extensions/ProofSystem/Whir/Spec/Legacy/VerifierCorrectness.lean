/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.RoundSoundness
public import ArkLib.OracleReduction.Security.Guarded
import VCVio.OracleComp.SimSemantics.OptionT.Basic

/-!
# Deterministic oracle queries in the legacy WHIR verifiers

The transcript fixes all messages and challenges. The verifier reads the codeword
from the supplied oracle statement, so the external implementation is arbitrary.
-/

@[expose]
public section

namespace Whir.Spec.Soundness

open OracleComp OracleSpec ProtocolSpec

section Simulation

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
  (so : QueryImpl spec (OracleComp spec'))
  {F : Type} [Field F] {n : ℕ}

private theorem simulate_fold (domain : Domain.SmoothCosetFftDomain n F)
    (f : Fin (2 ^ n) → OracleComp spec F) (w : Fin (2 ^ n) → F)
    (hf : ∀ i, simulateQ so (f i) = pure (w i)) {k : ℕ} (α : Fin k → F)
    (j : Fin (2 ^ (n - k))) :
    simulateQ so (foldAtPointRec domain f α j) =
      pure (foldAtPointRec (m := Id) domain w α j) := by
  induction k with
  | zero => exact hf j
  | succ k ih =>
    rw [foldAtPointRec, foldAtPointRec]
    simp only [foldAtPoint, simulateQ_bind, ih, pure_bind, simulateQ_pure]
    rfl

private theorem simulate_fold_option (domain : Domain.SmoothCosetFftDomain n F)
    (f : Fin (2 ^ n) → OptionT (OracleComp spec) F) (w : Fin (2 ^ n) → F)
    (hf : ∀ i, simulateQ so (f i).run = pure (some (w i))) {k : ℕ} (α : Fin k → F)
    (j : Fin (2 ^ (n - k))) :
    simulateQ so (foldAtPointRec domain f α j).run =
      pure (some (foldAtPointRec (m := Id) domain w α j)) := by
  induction k with
  | zero => exact hf j
  | succ k ih =>
    rw [foldAtPointRec, foldAtPointRec]
    simp only [foldAtPoint, simulateQ_optionT_bind_elimM, ih, Option.elimM, pure_bind,
      Option.elim_some, OptionT.run_pure, simulateQ_pure]
    rfl

private theorem simulate_checks {α : Type}
    (p q : Prop) [Decidable p] [Decidable q] (ok : α) :
    simulateQ so ((do guard p; guard q; pure ok) : OptionT (OracleComp spec) α).run =
      pure (if p ∧ q then some ok else none) := by
  simp only [guard]
  split_ifs <;> simp_all

end Simulation

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

private theorem zero_of_support {α : Type} (run : OptionT (OracleComp oSpec) α) (bad : α → Prop)
    (h : ∀ x, some x ∈ support run.run → ¬ bad x) :
    Pr{let x ← (OptionT.mk do (simulateQ impl run).run' (← init))}[bad x] = 0 := by
  rw [OptionT.prEvent_mk, OracleComp.prEvent_eq_zero_iff]
  rintro (_ | x) hx
  · exact id
  obtain ⟨s, _, hrun⟩ := (mem_support_bind_iff _ _ _).mp hx
  exact h x (support_simulateQ_run'_subset impl _ s hrun)

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F] [Inhabited F]
  {log_order num_vars degZ degX : ℕ}

omit [Inhabited F] in
/-- The fold phase deterministically updates the statement and forwards the
prover's folded word. It has no rejection guard. -/
noncomputable def foldGuarded (oSpec : OracleSpec ι) [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (h_domain : num_vars ≤ log_order) :
    (foldVerifier oSpec domain num_vars (degZ := degZ) (degX := degX) k t).toVerifier
      |>.GuardedForm where
  check _ _ := true
  out input transcript :=
    let ((statement, sumcheckStatement), oracleStatement) := input
    (foldOutputStatement domain k statement sumcheckStatement
          (ProximityGap.iteratedFoldWord domain
            (OracleStatement.codewordWord domain (oracleStatement .CodeWord))
            k sumcheckStatement.challenges)
          (transcript.challenges foldPSpec.outOfDomainSample)
          (transcript.messages foldPSpec.outOfDomainAnswer)
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).1
          (transcript.challenges foldPSpec.shiftQueriesAndCombinationRandomness).2,
        (fun i : OracleIdxPre ↦ match i with
          | .CodeWord => transcript.messages foldPSpec.foldedFunction :
          ∀ i, OracleStatementPre (domain.subdomain k) i))
  verify_eq := by
    rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ transcript
    apply OptionT.ext
    simp only [OracleVerifier.toVerifier, ite_true, OptionT.run_mk]
    let so := OracleInterface.simOracle2 oSpec oracleStatement transcript.messages
    let w := OracleStatement.codewordWord domain (oracleStatement .CodeWord)
    let f : Fin (2 ^ log_order) → Oracle oSpec domain k t F := fun i =>
      Oracle.codeWord ⟨domain i, Domain.CosetFftDomain.mem_toFinset_self⟩
    let rs := Challenges.shiftQueries transcript.challenges
    let g := ProximityGap.iteratedFoldWord domain w k sumcheckStatement.challenges
    have hfold : ∀ i, simulateQ so (foldAtPointRec domain f sumcheckStatement.challenges (rs i)) =
        pure (g (rs i)) := by
      intro i
      rw [simulate_fold so domain f w (fun _ => rfl),
        foldAtPointRec_eq_iteratedFoldWord _ _ _ (by omega)]
    have hvec := simulateQ_optionT_vector_mapM_pure so
      (fun i => liftM (foldAtPointRec domain f sumcheckStatement.challenges (rs i)))
      (g ∘ rs) (Vector.finRange t) (by
        intro i
        change simulateQ so (liftM (foldAtPointRec domain f sumcheckStatement.challenges
          (rs i)) : OptionT (Oracle oSpec domain k t) F).run = _
        erw [OptionT.run_monadLift, simulateQ_map, hfold, map_pure]
        rfl)
    have hy : simulateQ so (Oracle.outOfDomainAnswer : Oracle oSpec domain k t F) =
        pure (transcript.messages foldPSpec.outOfDomainAnswer) := rfl
    have hanswer : simulateQ so (liftM (Oracle.outOfDomainAnswer : Oracle oSpec domain k t F) :
        OptionT (Oracle oSpec domain k t) F).run =
        pure (some (transcript.messages foldPSpec.outOfDomainAnswer)) := by
      erw [OptionT.run_monadLift, simulateQ_map, hy, map_pure]
      rfl
    simp only [foldVerifier]
    erw [simulateQ_optionT_bind_elimM, hvec, Option.elimM, pure_bind,
      Option.elim_some, simulateQ_optionT_bind_elimM, hanswer,
      Option.elimM, pure_bind, Option.elim_some,
      OptionT.run_pure, simulateQ_pure, map_pure]
    have hget : ((Vector.finRange t).map (g ∘ rs)).get = g ∘ rs := by
      funext i
      simp [Vector.get_eq_getElem]
    rw [hget]
    rfl

/-- The simulated fold verifier always produces the updated statement and the
codeword supplied by the prover. -/
theorem foldVerifier_spec [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) :
    FoldVerifierSpec (degZ := degZ) (degX := degX) init impl domain k t := by
  intro h_domain statement sumcheckStatement oracleStatement transcript
  apply zero_of_support
  intro out h
  rw [Verifier.run, (foldGuarded oSpec domain k t h_domain).verify_eq] at h
  simp only [foldGuarded, ite_true, OptionT.run_pure, support_pure, Set.mem_singleton_iff,
    Option.some.injEq] at h
  exact not_not.mpr h

/-- The final phase tests the sampled values and Boolean sum, returning the
original statement and oracle exactly when both checks succeed. -/
noncomputable def finalGuarded (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars) (h_domain : num_vars ≤ log_order) :
    (verifierFinal (degZ := degZ) (degX := degX) oSpec domain params).toVerifier.GuardedForm where
  out input _ := input
  check input transcript :=
    let ((statement, sumcheckStatement), oracleStatement) := input
    decide (finalChecks
          (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
          ⟨params.num_sumcheck_rounds params.num_whir_rounds,
            params.num_sumcheck_rounds_lt (round := Fin.last _)⟩
          statement sumcheckStatement
          (ProximityGap.iteratedFoldWord
            (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
            (OracleStatement.codewordWord
              (subdomainRec domain params.num_sumcheck_rounds params.num_whir_rounds)
              (oracleStatement .CodeWord))
            (params.num_sumcheck_rounds params.num_whir_rounds)
            sumcheckStatement.challenges)
          (transcript.messages ⟨0, rfl⟩)
          (transcript.challenges ⟨1, rfl⟩))
  verify_eq := by
    rintro ⟨⟨statement, sumcheckStatement⟩, oracleStatement⟩ transcript
    apply OptionT.ext
    simp only [OracleVerifier.toVerifier, OptionT.run_mk, decide_eq_true_eq]
    let r := params.num_whir_rounds
    let d := subdomainRec domain params.num_sumcheck_rounds r
    let m := numVarsRec num_vars params.num_sumcheck_rounds r
    let k := params.num_sumcheck_rounds r
    let t := params.num_queries r
    let so := OracleInterface.simOracle2 oSpec oracleStatement transcript.messages
    let w := OracleStatement.codewordWord d (oracleStatement .CodeWord)
    let f : Fin (2 ^ (subdomainRec_aux log_order params.num_sumcheck_rounds r)) →
        OptionT (OracleComp (oSpec + ([OracleStatementPre d]ₒ +
          [(pSpecFinal F (m - k) t k d).Message]ₒ))) F := fun i => OptionT.mk (OracleComp.queryBind
          (Sum.inr (Sum.inl ⟨.CodeWord, ⟨d i, Domain.CosetFftDomain.mem_toFinset_self⟩⟩))
          (fun y => pure (some y)))
    let rs := transcript.challenges ⟨1, rfl⟩
    let g := ProximityGap.iteratedFoldWord d w k sumcheckStatement.challenges
    have hk : k ≤ subdomainRec_aux log_order params.num_sumcheck_rounds r := by
      have h1 : k < m + 1 := params.num_sumcheck_rounds_lt (round := Fin.last _)
      have h2 : m ≤ subdomainRec_aux log_order params.num_sumcheck_rounds r := by
        unfold m
        rw [numVarsRec_eq, subdomainRec_aux_eq]
        exact Nat.sub_le_sub_right h_domain _
      omega
    have hfold : ∀ i, simulateQ so (foldAtPointRec d f sumcheckStatement.challenges (rs i)).run =
        pure (some (g (rs i))) := by
      intro i
      rw [simulate_fold_option so d f w (fun _ => rfl),
        foldAtPointRec_eq_iteratedFoldWord _ _ _ hk]
    have hvec := simulateQ_optionT_vector_mapM_pure so
      (fun i => foldAtPointRec d f sumcheckStatement.challenges (rs i)) (g ∘ rs)
      (Vector.finRange t) hfold
    have hhat : simulateQ so (OracleComp.queryBind
        (Sum.inr (Sum.inr ⟨⟨0, rfl⟩, ()⟩)) (fun x => pure (some x))) =
        pure (some (transcript.messages ⟨0, rfl⟩)) := rfl
    simp only [verifierFinal]
    erw [simulateQ_optionT_bind_elimM, hhat, Option.elimM, pure_bind, Option.elim_some,
      simulateQ_optionT_bind_elimM, hvec, Option.elimM, pure_bind, Option.elim_some]
    have hget : ((Vector.finRange t).map (g ∘ rs)).get = g ∘ rs := by
      funext i
      simp [Vector.get_eq_getElem]
    erw [hget]
    erw [simulate_checks, map_pure]
    split <;> split
    · rfl
    · rename_i h hn
      exact (hn h).elim
    · rename_i hn h
      exact (hn h).elim
    · rfl

/-- The final verifier accepts only if both final checks hold. Its
output is exactly the input statement and oracle. -/
theorem verifierFinal_spec (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars) :
    FinalVerifierSpec (degZ := degZ) (degX := degX) init impl domain params := by
  intro h_domain statement sumcheckStatement oracleStatement transcript
  apply zero_of_support
  intro out h
  rw [Verifier.run, (finalGuarded oSpec domain params h_domain).verify_eq] at h
  split at h
  · rename_i hcheck
    simp only [finalGuarded, decide_eq_true_eq] at hcheck
    simp only [OptionT.run_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
    exact not_not.mpr ⟨hcheck, h⟩
  · simp only [OptionT.run_failure, support_pure, Set.mem_singleton_iff, reduceCtorEq] at h

end Whir.Spec.Soundness

end
