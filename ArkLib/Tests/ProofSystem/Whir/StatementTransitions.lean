/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Lean.Util.CollectAxioms
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.HonestStates
import ArkLib.Extensions.ProofSystem.Whir.Spec.Legacy.RoundSoundness

/-!
# WHIR statement and round soundness clients

Check the different exponents of the out-of-domain answer and the first shift.
With zero queries the final error is one, even at distance one.
-/

namespace Whir.Spec.Test

open MvPolynomial
open scoped NNReal

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  (domain : Domain.SmoothCosetFftDomain n F)

example (stmt : Statement F 3 2 1) (target : F) (α : Fin 1 → F) (z y : F)
    (r : Fin 1 → Fin (2 ^ (n - 1))) (γ : F) (vals : Fin 1 → F) :
    (nextStatement domain (num_vars := 3) 1 stmt target α z y r γ vals).target =
      target + γ * y + γ ^ 2 * vals 0 := by
  simp [nextStatement]

example (f : F⦃≤ 1⦄[X Fin 3]) (α : Fin 3 → F) :
    (foldMle (num_vars := 3) 3 f α).val ∈ F⦃≤ 1⦄[X Fin 0] :=
  (foldMle (num_vars := 3) 3 f α).property

example (s : Statement F 3 2 1) (o : ∀ i, OracleStatementPre domain i)
    (w : WitnessPreSumcheck F 3) :
    ((s, o), w) ∈ Completeness.relationPre domain 3 ↔
      IsHonest domain 0 s s.target Fin.elim0
        (OracleStatement.codewordWord domain (o .CodeWord)) w.f_hat := Iff.rfl

example : finalError 0 1 = 1 := pow_zero _

example {t : ℕ} (ht : t ≠ 0) : finalError t 1 = 0 := by
  simp [finalError, zero_pow ht]

run_cmd do
  for decl in [``Whir.Spec.Witness.composePolynomials, ``Whir.Spec.encode,
      ``Whir.Spec.IsHonest, ``Whir.Spec.foldMle, ``Whir.Spec.nextStatement,
      ``Whir.Spec.finalCheck, ``Whir.Spec.codewordMle, ``Whir.Spec.OodCollision,
      ``Whir.Spec.Completeness.relationPre, ``Whir.Spec.Completeness.relationMid,
      ``Whir.Spec.Soundness.foldReduction_rbrSoundness_of_bounds,
      ``Whir.Spec.Soundness.reductionFinal_rbrSoundness_of_bounds,
      ``Whir.Spec.Soundness.fullError] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"

end Whir.Spec.Test
