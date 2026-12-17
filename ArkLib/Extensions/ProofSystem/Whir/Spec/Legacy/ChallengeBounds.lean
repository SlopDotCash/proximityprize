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

The fold proof needs a bound for the shift challenge. For the final round,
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

omit [SampleableType F] in
/-- The final interaction bound applies at every intermediate WHIR state. -/
theorem finalBound (domain : Domain.SmoothCosetFftDomain log_order F)
    (k : Fin (num_vars + 1)) (t : ℕ) (δ : ℝ≥0) :
    FinalBound (degZ := degZ) (degX := degX) domain k t δ := by
  intro h_domain stmt sc o f_hat h_state
  exact final_challenge_spec (degZ := degZ) (degX := degX)
    domain k t δ h_domain { stmt with target := sc.target }
    sc.challenges (OracleStatement.codewordWord domain (o .CodeWord)) f_hat
    (fun h => h_state ⟨(((stmt, sc), o), ⟨0⟩), h, rfl⟩)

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
