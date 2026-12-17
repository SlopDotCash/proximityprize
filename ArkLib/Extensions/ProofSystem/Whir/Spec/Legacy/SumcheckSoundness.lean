/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors

Legacy challenge statement adapted from NethermindEth/ArkLibFri, Ferinko/newWhir,
revision 20d8b00d1aa47d366829a6a5281b9de9fda4dbd3.
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.ChallengeBounds
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.Composition

/-! # Legacy WHIR sumcheck challenges -/

@[expose]
public section

namespace Whir.Spec.Soundness

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}

/-- The legacy sumcheck challenge obeys the interaction estimate whenever the
prover's polynomial passes the Boolean sum test. -/
theorem sumcheck_challenge_spec [Fintype F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : Fin num_vars)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (statement : Statement F num_vars degZ degX)
    (oracleStatement : ∀ i, OracleStatementPre domain i)
    (sumcheckStatement : Sumcheck.Spec.StatementRound F num_vars j.castSucc)
    (h : Polynomial.degreeLE F (degZ + degX : ℕ))
    (h_valid : ∑ x ∈ Finset.univ.map (booleanDomain F), h.val.eval x = sumcheckStatement.target)
    (h_state : ((statement, sumcheckStatement), oracleStatement) ∉
      (relationMid domain num_vars j.castSucc δ).language) :
    Pr{let α ← $ᵗ F}[
      ((statement,
          (⟨h.val.eval α, Fin.snoc sumcheckStatement.challenges α⟩ :
            Sumcheck.Spec.StatementRound F num_vars j.succ)),
        oracleStatement) ∈ (relationMid domain num_vars j.succ δ).language] ≤
      (sumcheckError F degZ degX ℓ err : ℝ≥0) := by
  refine le_trans (prEvent_mono _ _ _ ?_)
    (Whir.Spec.sumcheck_challenge_spec (d := degZ) (e := degX)
      domain j δ ℓ err h_domain j.isLt h_list h_mca h_rate
      { statement with target := sumcheckStatement.target } sumcheckStatement.challenges
      (OracleStatement.codewordWord domain (oracleStatement .CodeWord)) h
      (mt (relationMid_iff_roundLanguage domain j.castSucc δ statement sumcheckStatement
        oracleStatement).mpr h_state))
  intro α hα
  refine ⟨?_, (relationMid_iff_roundLanguage _ _ _ _ _ _).mp hα⟩
  rw [Finset.sum_map, Fin.sum_univ_two] at h_valid
  simpa [booleanDomain] using h_valid


variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-- The inner language keeps the outer WHIR weight and word fixed, independently
of the polynomial oracle used by the honest prover. -/
private def innerLang (domain : Domain.SmoothCosetFftDomain log_order F)
    (stmt : Statement F num_vars degZ degX) (o : ∀ i, OracleStatementPre domain i)
    (δ : ℝ≥0) (i : Fin (num_vars + 1)) :
    Set (Sumcheck.Spec.StatementRound F num_vars i ×
      ∀ j, Sumcheck.Spec.OracleStatement F num_vars (degZ + degX) j) :=
  {x | ((stmt, x.1), o) ∈ (relationMid domain num_vars i δ).language}

open Sumcheck.Spec.SingleRound in
private theorem singleRound [Fintype F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (j : Fin num_vars)
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F) (2 ^ (num_vars - j)) :
        Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0))
    (stmt : Statement F num_vars degZ degX)
    (o : ∀ i, OracleStatementPre domain i) :
    (verifier F num_vars (degZ + degX) (booleanDomain F) oSpec j).rbrSoundness
      init impl (innerLang domain stmt o δ j.castSucc) (innerLang domain stmt o δ j.succ)
      (fun _ => sumcheckError F degZ degX ℓ err) := by
  refine Verifier.rbrSoundness_of_badEvents (pSpec := pSpec F (degZ + degX))
    (innerLang domain stmt o δ j.castSucc)
    (fun i x tr => ∃ hi : i.val.val = 1,
      let h : Polynomial.degreeLE F (degZ + degX) := tr.read 0 (by simp [hi])
      (∑ a ∈ Finset.univ.map (booleanDomain F), h.val.eval a = x.1.target) ∧
      ((stmt, (⟨h.val.eval (tr.read 1 (by simp [hi])), Fin.snoc x.1.challenges
        (tr.read 1 (by simp [hi]))⟩ : Sumcheck.Spec.StatementRound F num_vars j.succ)), o)
        ∈ (relationMid domain num_vars j.succ δ).language)
    init impl _ _ ?_ _ ?_
  · intro x tr _ hn
    rw [OptionT.prEvent_mk_eq_zero_iff]
    intro y hy
    obtain ⟨s, _, hs⟩ := (mem_support_bind_iff _ _ _).mp hy
    have hrun : some y ∈ support
        ((verifier F num_vars (degZ + degX) (booleanDomain F) oSpec j).run x tr).run :=
      support_simulateQ_run'_subset impl _ s hs
    by_cases hv : ∑ a ∈ Finset.univ.map (booleanDomain F), (tr 0).val.eval a = x.1.target
    · simp only [Verifier.run, verifier, Verifier.liftContext, Simple.verifier, guard, oStmtLens,
        Statement.Lens.proj, Statement.Lens.lift, hv, ite_true, pure_bind, OptionT.run_pure,
        support_pure, Set.mem_singleton_iff, Option.some.injEq] at hrun
      subst y
      exact fun hm => hn ⟨1, rfl⟩ ⟨rfl, hv, hm⟩
    · simp only [Verifier.run, verifier, Verifier.liftContext, Simple.verifier, guard, oStmtLens,
        Statement.Lens.proj, Statement.Lens.lift, hv, ite_false, failure_bind, OptionT.run_failure,
        support_pure, Set.mem_singleton_iff, reduceCtorEq] at hrun
  · rintro x hx ⟨⟨i, hi⟩, hd⟩ tr _
    interval_cases i
    · exact nomatch hd
    · let h : Polynomial.degreeLE F (degZ + degX) := tr.read 0 (by simp)
      by_cases hv : ∑ a ∈ Finset.univ.map (booleanDomain F), h.val.eval a = x.1.target
      · refine le_trans (prEvent_mono _ _ _ ?_)
          (sumcheck_challenge_spec domain j δ ℓ err h_domain h_list h_mca h_rate
            stmt o x.1 h hv hx)
        rintro c ⟨_, _, hm⟩
        simpa [h] using hm
      · refine le_trans (prEvent_mono _ _ (fun _ => False) ?_) ?_
        · rintro c ⟨_, heq, _⟩
          exact hv (by simpa [h] using heq)
        · simp

open Sumcheck.Spec.SingleRound in
/-- Each partial sumcheck verifier runs only message queries and pure checks. -/
noncomputable def sumcheckGuarded (oSpec : OracleSpec ι)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) :
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).verifier
      |>.toVerifier.GuardedForm := by
  simp only [sumcheckReduction, OracleReduction.liftContext]
  erw [OracleVerifier.liftContext_toVerifier_comm]
  simp only [sumcheckRounds, OracleReduction.seqCompose]
  erw [OracleVerifier.seqCompose_toVerifier]
  simp only [oracleReduction_verifier_eq_verifier]
  apply Verifier.GuardedForm.liftContext
  apply Verifier.GuardedForm.seqCompose
  intro i
  erw [oracleVerifier_eq_verifier]
  exact verifierGuardedForm F num_vars (degZ + degX) (booleanDomain F) oSpec
    (i.castLE (by omega))

open Sumcheck.Spec.SingleRound in
/-- Round-by-round soundness of the sumcheck step (Theorem 5.2 items 1 and 4 of [ACFY24b]). -/
theorem sumcheckReduction_rbrSoundness [Fintype F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (δ ℓ err : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : ∀ j < k.val, Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain j : Fin (2 ^ (log_order - j)) ↪ F)
        (2 ^ (num_vars - j)) : Set (Fin (2 ^ (log_order - j)) → F)) δ ℓ)
    (h_mca : ∀ j < k.val, CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) δ ≤ err)
    (h_rate : ∀ j < k.val, δ < 1 - (LinearCode.rate
      (ReedSolomon.code (domain.subdomain (j + 1) : Fin (2 ^ (log_order - (j + 1))) ↪ F)
        (2 ^ (num_vars - (j + 1)))) : ℝ≥0)) :
    (sumcheckReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k).verifier.rbrSoundness
      init impl
      (relationPre domain num_vars δ).language
      (relationMid domain num_vars k δ).language
      (fun _ ↦ sumcheckError F degZ degX ℓ err) := by
  simp only [sumcheckReduction, OracleReduction.liftContext, OracleVerifier.rbrSoundness]
  erw [OracleVerifier.liftContext_toVerifier_comm]
  simp only [sumcheckRounds, OracleReduction.seqCompose]
  erw [OracleVerifier.seqCompose_toVerifier]
  simp only [oracleReduction_verifier_eq_verifier]
  refine lift_indexed (OracleStatement.sumcheckExecutableLens domain num_vars
    (degZ := degZ) (degX := degX) k).toLens _
    (fun x => innerLang domain x.1 x.2 δ 0)
    (fun x => innerLang domain x.1 x.2 δ k) ?_ ?_ ?_
  · rintro ⟨stmt, o⟩ h
    apply (relationPre_iff_roundLanguage domain δ stmt o).mpr
    have hzero := (relationMid_iff_roundLanguage domain 0 δ stmt
      ⟨stmt.target, !v[]⟩ o).mp h
    rw [show (Fin.elim0 : Fin 0 → F) = !v[] from Subsingleton.elim _ _]
    exact hzero
  · rintro ⟨stmt, o⟩ ⟨sc, _⟩ h
    have ho : (fun i : OracleIdxPre => match i with
      | .CodeWord => o .CodeWord : ∀ i, OracleStatementPre domain i) = o := by
      funext i
      fin_cases i
      rfl
    change ((stmt, sc), (fun i : OracleIdxPre => match i with
      | .CodeWord => o .CodeWord : ∀ i, OracleStatementPre domain i)) ∈
        (relationMid domain num_vars k δ).language at h
    rw [ho] at h
    exact h
  · rintro ⟨stmt, o⟩
    refine chain_guarded (init := init) (impl := impl)
      (P := fun _ : Fin k => pSpec F (degZ + degX))
      (fun i => Sumcheck.Spec.StatementRound F num_vars (i.castLE (by omega)) ×
        ∀ j, Sumcheck.Spec.OracleStatement F num_vars (degZ + degX) j)
      (fun i => innerLang domain stmt o δ (i.castLE (by omega)))
      (fun i => (oracleVerifier F num_vars (degZ + degX) (booleanDomain F) oSpec
        (i.castLE (by omega))).toVerifier) ?_
      (fun _ _ => sumcheckError F degZ degX ℓ err) ?_
    · intro i
      erw [oracleVerifier_eq_verifier]
      exact verifierGuardedForm F num_vars (degZ + degX) (booleanDomain F) oSpec
        (i.castLE (by omega))
    intro i
    erw [oracleVerifier_eq_verifier]
    exact singleRound init impl domain (i.castLE (by omega)) δ ℓ err h_domain
      (h_list i i.isLt) (h_mca i i.isLt) (h_rate i i.isLt) stmt o

end Whir.Spec.Soundness

end
