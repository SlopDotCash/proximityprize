/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.VerifierCorrectness
public import ArkLib.Extensions.ProofSystem.Whir.Spec.OutOfDomain

/-!
# Soundness of the legacy WHIR fold and final rounds

The shift bound and the final query bound both transfer from the interaction model.
For the final round,
the interaction proof applies to the same oracle word with the current sumcheck
target substituted for the target at the beginning of the round.
-/

@[expose]
public section

namespace Whir.Spec.Soundness

open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

variable {ι : Type} {oSpec : OracleSpec ι} {σ : Type}
  (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))
  {F : Type} [Field F] [DecidableEq F] [SampleableType F]
  {log_order num_vars degZ degX : ℕ}

open MvPolynomial in
omit [DecidableEq F] [SampleableType F] in
private theorem foldWeight_zero (ω : MvPolynomial (Fin (num_vars + 1)) F)
    (α : Fin 0 → F) : Utils.foldWeight ω α = ω := by
  unfold Utils.foldWeight
  refine Eq.trans ?_ (eval₂_eta ω)
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [Fin.cases_succ, Nat.not_lt_zero, ↓reduceDIte]; rfl

omit [SampleableType F] in
/-- Before any sumcheck challenge, the legacy proximity condition agrees with
the interaction language on the same codeword. -/
theorem relationPre_iff_roundLanguage (domain : Domain.SmoothCosetFftDomain log_order F)
    (δ : ℝ≥0) (stmt : Statement F num_vars degZ degX)
    (o : ∀ i, OracleStatementPre domain i) :
    (stmt, o) ∈ (relationPre domain num_vars δ).language ↔
      ((stmt, Fin.elim0), OracleStatement.codewordWord domain (o .CodeWord)) ∈
        roundLanguage domain δ 0 := by
  simp only [Set.mem_language_iff, relationPre, Set.mem_ofPred_eq, roundLanguage,
    ProximityGap.iteratedFoldWord_zero, Domain.CosetFftDomain.subdomain_zero_eq_self,
    foldWeight_zero]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0⟩, h⟩⟩

omit [SampleableType F] in
/-- After the sumcheck challenges the updated target, together with the original
weight polynomial and oracle word, determines the same language in both models. -/
theorem relationMid_iff_roundLanguage (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (δ : ℝ≥0) (stmt : Statement F num_vars degZ degX)
    (sc : Sumcheck.Spec.StatementRound F num_vars k) (o : ∀ i, OracleStatementPre domain i) :
    ((stmt, sc), o) ∈ (relationMid domain num_vars k δ).language ↔
      (({ stmt with target := sc.target }, sc.challenges),
        OracleStatement.codewordWord domain (o .CodeWord)) ∈ roundLanguage domain δ k := by
  rw [Set.mem_language_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0⟩, h⟩⟩

/-- A bound on shift challenges in the interaction model also controls the
legacy verifier, by using the current sumcheck target as the interaction target. -/
theorem shiftBound_of_interaction [Fintype F] [NeZero degZ] [NeZero degX]
    (h : ShiftChallengeBound F degZ degX)
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (δ δ' ℓ : ℝ≥0) :
    ShiftBound (degZ := degZ) (degX := degX) domain k t δ δ' ℓ := by
  intro hd hl stmt sc o o' z y hs ho
  refine le_trans (prEvent_mono _ _ _ ?_)
    (h domain k t δ δ' ℓ hd hl { stmt with target := sc.target } sc.challenges
      (OracleStatement.codewordWord domain (o .CodeWord))
      (OracleStatement.codewordWord (domain.subdomain k) (o' .CodeWord)) z y
      (mt (relationMid_iff_roundLanguage domain k δ stmt sc o).mpr hs) ho)
  intro c hc
  exact (relationPre_iff_roundLanguage _ _ _ _).mp hc

/-- The collision count and verifier simulation discharge the out-of-domain
challenge and deterministic checks. -/
theorem foldReduction_rbrSoundness_of_shift_bound
    [Fintype F] [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_shift : ShiftBound (degZ := degZ) (degX := degX) domain k t δ δ' ℓ)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationMid domain num_vars k δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (fun i ↦
        if i = foldPSpec.outOfDomainSample
        then outOfDomainError F (num_vars - k) ℓ
        else shiftError F t δ ℓ) := by
  exact foldReduction_rbrSoundness_of_bounds init impl domain k t δ δ' ℓ
    (legacy_outOfDomainBound _ _ _ _)
    h_shift (foldVerifier_spec init impl domain k t) h_domain h_list

/-- Soundness of one fold given the size and list-decodability conditions.
The shift estimate transfers from the interaction model. -/
theorem foldReduction_rbrSoundness
    [Fintype F] [Inhabited F] [NeZero degZ] [NeZero degX]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1))
    (t : ℕ)
    (δ δ' ℓ : ℝ≥0)
    (h_domain : num_vars ≤ log_order)
    (h_list : Code.IsListDecodable
      (ReedSolomon.code (domain.subdomain k : Fin (2 ^ (log_order - k)) ↪ F)
        (2 ^ (num_vars - k)) : Set (Fin (2 ^ (log_order - k)) → F)) δ' ℓ) :
    (foldReduction oSpec domain num_vars (degZ := degZ) (degX := degX) k t).verifier.rbrSoundness
      init impl
      (relationMid domain num_vars k δ).language
      (relationPre (domain.subdomain k) (num_vars - k) δ').language
      (fun i ↦
        if i = foldPSpec.outOfDomainSample
        then outOfDomainError F (num_vars - k) ℓ
        else shiftError F t δ ℓ) := by
  exact foldReduction_rbrSoundness_of_shift_bound init impl domain k t δ δ' ℓ
    (shiftBound_of_interaction shift_challenge_spec domain k t δ δ' ℓ) h_domain h_list

omit [SampleableType F] in
/-- The final interaction bound applies at every intermediate WHIR state. -/
theorem finalBound (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (δ : ℝ≥0) :
    FinalBound (degZ := degZ) (degX := degX) domain k t δ := by
  intro h_domain stmt sc o f_hat h_state
  exact final_challenge_spec (degZ := degZ) (degX := degX)
    domain k t δ h_domain { stmt with target := sc.target }
    sc.challenges (OracleStatement.codewordWord domain (o .CodeWord)) f_hat
    (mt (relationMid_iff_roundLanguage domain k δ stmt sc o).mpr h_state)

/-- Soundness of the final verifier with the scheduled number of queries. -/
theorem reductionFinal_rbrSoundness
    [Inhabited F]
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (params : FoldingParams num_vars)
    (δ : ℕ → ℝ≥0)
    (h_domain : num_vars ≤ log_order) :
    (reductionFinal (degZ := degZ) (degX := degX) oSpec domain params).verifier.rbrSoundness
      init impl
      (relationLastRound domain params δ).language
      (relationFinal domain params).language
      (fun _ ↦
        finalError (params.num_queries params.num_whir_rounds) (δ params.num_whir_rounds)) := by
  exact reductionFinal_rbrSoundness_of_bounds init impl domain params δ
    (finalBound _ _ _ _) (verifierFinal_spec init impl domain params) h_domain

end Whir.Spec.Soundness

end
