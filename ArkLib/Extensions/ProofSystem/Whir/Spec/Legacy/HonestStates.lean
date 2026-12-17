/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dom Henderson, František Silváši, Julian Sutherland

Adapted from Ferinko/newWhir (20d8b00d1aa47d366829a6a5281b9de9fda4dbd3).
-/
module

public import ArkLib.Extensions.ProofSystem.Whir.Spec.General.Reduction
public import ArkLib.Extensions.ProofSystem.Whir.Spec.Shared.Transition

/-! # Honest states before and after the legacy WHIR sumcheck -/

@[expose]
public section

namespace Whir

namespace Spec

namespace Completeness

variable {F : Type} [Field F] [DecidableEq F]
  {log_order : ℕ}
  {num_vars degZ degX : ℕ}

/-- `IsHonest` before the sumcheck. -/
def relationPre
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ) :
    Set
      (
        (Statement F num_vars degZ degX × ∀ i, OracleStatementPre domain i) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { x |
    IsHonest domain 0 x.1.1 x.1.1.target Fin.elim0
      (OracleStatement.codewordWord domain (x.1.2 .CodeWord)) x.2.f_hat }

/-- `IsHonest` after the sumcheck. -/
def relationMid
    (domain : Domain.SmoothCosetFftDomain log_order F)
    (num_vars : ℕ)
    (num_sumcheck_rounds : Fin (num_vars + 1)) :
    Set
      (
        (
          (Statement F num_vars degZ degX ×
            Sumcheck.Spec.StatementRound F num_vars num_sumcheck_rounds) ×
          ∀ i, OracleStatementPre domain i
        ) ×
        WitnessPreSumcheck F num_vars
      ) :=
  { x |
    IsHonest domain num_sumcheck_rounds x.1.1.1 x.1.1.2.target x.1.1.2.challenges
      (OracleStatement.codewordWord domain (x.1.2 .CodeWord)) x.2.f_hat }

end Completeness

end Spec

end Whir

end
