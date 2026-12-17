/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Extensions.ProofSystem.Whir.Spec.Interaction.Completeness

/-! # Acceptance tests for WHIR as a Choreo script -/

namespace Whir.Spec.InteractionTest

open Interactive Interactive.Choreo

variable {F : Type} [Field F] [DecidableEq F]

/-- A false sum claim fails on every verifier challenge. -/
example (statement : Statement F 2 2 1) (f : Fin (2 ^ 3) → F)
    (h : Polynomial.degreeLE F (2 + 1 : ℕ)) (a : F)
    (hne : h.val.eval 0 + h.val.eval 1 ≠ statement.target) :
    ((sumcheckRound (log_order := 3) (k := (1 : Fin 3)) ⟨0, by decide⟩
      (statement, Fin.elim0)).eval f ⟨h, a, ⟨⟩⟩).1 = [⟨"sum", false⟩] := by
  rw [eval_sumcheckRound]
  simp [hne]

private def schedule : FoldingParams 3 where
  num_whir_rounds := 1
  num_sumcheck_rounds _ := 1
  sum_num_sumcheck_rounds_le := by
    rw [Fin.sum_univ_two]
    decide
  num_queries _ := 2

/-- An ordinary iteration followed by a final one, with distinct degree bounds. -/
example (domain : Domain.SmoothCosetFftDomain 3 F) :
    PerfectlyComplete (whir (degZ := 2) (degX := 1) domain schedule)
      (roundRelation domain 0) Set.univ :=
  whir_perfectlyComplete domain schedule le_rfl

/-- Zero folds are allowed even on a singleton domain. -/
example (domain : Domain.SmoothCosetFftDomain 0 F) :
    PerfectlyComplete (finalRound (num_vars := 0) (degZ := 2) (degX := 1) domain 0 0)
      (roundRelation domain 0) Set.univ :=
  finalRound_perfectlyComplete domain 0 0 le_rfl

/-- The sumcheck challenge requires no positive lower bound on either degree. -/
example [Fintype F] [SampleableType F] : SumcheckChallengeBound F 0 0 :=
  sumcheck_challenge_spec

/--
info: 'Whir.Spec.sumcheck_challenge_spec' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.sumcheck_challenge_spec

#print axioms Whir.Spec.sumcheckRound_rbrSoundness
#print axioms Whir.Spec.eval_foldAtPoint
#print axioms Whir.Spec.eval_foldAtPointRec
#print axioms Whir.Spec.eval_readFold
#print axioms Whir.Spec.eval_sumcheckRound
#print axioms Whir.Spec.honest_sumcheckRound
#print axioms Whir.Spec.sumcheckRound_perfectlyComplete
#print axioms Whir.Spec.fold_encode
#print axioms Whir.Spec.honest_foldRound
#print axioms Whir.Spec.honest_finalRound
#print axioms Whir.Spec.eval_foldRound
#print axioms Whir.Spec.eval_finalRound
#print axioms Whir.Spec.prob_queries_of_far
#print axioms Whir.Spec.encoded_constraint
#print axioms Whir.Spec.final_challenge_spec
#print axioms Whir.Spec.finalRound_rbrSoundness
#print axioms Whir.Spec.checkSum_shift
#print axioms Whir.Spec.shift_prob
#print axioms Whir.Spec.shift_challenge_spec
#print axioms Whir.Spec.foldRound_rbrSoundness
/--
info: 'Whir.Spec.whir_rbrSoundness' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Whir.Spec.whir_rbrSoundness
#print axioms Whir.Spec.whir_perfectlyComplete
#print axioms Whir.Spec.whir_completeness

end Whir.Spec.InteractionTest
