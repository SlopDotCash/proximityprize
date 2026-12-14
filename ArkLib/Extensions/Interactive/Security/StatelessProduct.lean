/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao, Mizar-107

Adapted from Verified-zkEVM/ArkLib PR #1697 (073989cad52c4e2258247c76d23bad5ffccef15d).
-/
module

public import ArkLib.Interactive.Security.Model

/-! # Private coins in a product experiment with one stateless factor -/

@[expose] public section

namespace Interactive

open Interaction

open PFunctor FreeM Interaction.TwoParty.Lens OracleComp OracleSpec MeasureTheory
open scoped ENNReal

section stages

variable {ι κ α : Type} {spec : OracleSpec ι}

/-- Running a coin-enabled program against a product with a stateless handler updates only the
first factor's state and leaves the unit state unchanged. Private coin queries use the uniform
handler on the left of the combined public handler. -/
theorem run_simulateQ_withImports_prod_ofStateless {other : OracleSpec κ}
    (world : StatefulOracle unifSpec spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (unifSpec + (spec + other)) α) (state : world.State) (u : PUnit) :
    (simulateQ (world.prod (.ofStateless answers)).withImports.impl program).run (state, u) =
      (fun z => (z.1, z.2, u)) <$>
        (simulateQ (unifSpec.passthrough +
          (world.impl.addLift answers : QueryImpl _ (StateT world.State ProbComp))) program).run
          state := by
  refine (map_run_simulateQ_eq_of_query_map_eq _ _ (·, u) (fun t s => ?_) program state).symm
  rcases t with t | t | t
  · simp [QueryImpl.passthrough_add, Functor.map_map]
  · rfl
  · simp [QueryImpl.passthrough_add, QueryImpl.parallelStateT_apply,
      QueryImpl.Stateful.ofStateless, QueryImpl.addLift_def, Functor.map_map]

/-- A product with a stateless handler runs a coin-enabled program in the first factor's state
alone. Private coin queries use the uniform handler on the left of the combined public handler. -/
theorem experiment_prod_ofStateless {other : OracleSpec κ}
    (world : StatefulOracle unifSpec spec) (answers : QueryImpl other ProbComp)
    (program : OracleComp (unifSpec + (spec + other)) α) :
    (world.prod (.ofStateless answers)).experiment program =
      world.runGame (simulateQ (unifSpec.passthrough +
        (world.impl.addLift answers : QueryImpl _ (StateT world.State ProbComp))) program) := by
  simp only [StatefulOracle.experiment, StatefulOracle.runGame, StatefulOracle.prod,
    StatefulOracle.ofStateless, StatefulOracle.ofHandler, bind_assoc]
  refine bind_congr fun state => ?_
  exact (congrArg (Prod.fst <$> ·)
    (run_simulateQ_withImports_prod_ofStateless world answers program state PUnit.unit)).trans
    (Functor.map_map _ _ _)

end stages

end Interactive
