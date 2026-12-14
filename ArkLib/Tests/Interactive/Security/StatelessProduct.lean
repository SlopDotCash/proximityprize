/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors, Mizar-107

Adapted from Verified-zkEVM/ArkLib PR #1697 (073989cad52c4e2258247c76d23bad5ffccef15d).
-/

import Lean.Util.CollectAxioms
import ArkLib.Extensions.Interactive.Security.StatelessProduct
import ArkLib.Tests.Interactive.Security.PrivateCoins

/-! # Product oracle state and private-coin regression tests -/

open PFunctor PFunctor.FreeM Interactive Interaction OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace Interactive.PrivateCoinTests

/-- A stateful world that counts calls to the Boolean service and echoes natural-number queries. -/
abbrev countingWorld : StatefulOracle unifSpec world where
  State := Nat
  init := pure 0
  impl := ⟨fun
    | .inl () => fun count => pure (true, count + 1)
    | .inr n => fun count => pure (n, count)⟩

/-- A stateless challenge handler for `tree`, which has no challenge moves. -/
def emptyChallenges : QueryImpl (challengeSpec plainRoles tree) ProbComp where
  toFun c := nomatch c

/-- A coin-enabled verifier run eliminates the dummy unit state of a stateless challenge factor
while keeping the stateful world counter and uniform coin handler. -/
example :
    (countingWorld.prod (.ofStateless emptyChallenges)).experiment
        (verifier.runWithCoins () prover) =
      countingWorld.runGame (simulateQ (unifSpec.passthrough +
        (countingWorld.impl.addLift emptyChallenges :
          QueryImpl _ (StateT countingWorld.State ProbComp)))
        (verifier.runWithCoins () prover)) :=
  Interactive.experiment_prod_ofStateless countingWorld emptyChallenges _

/-- A coin-enabled program that draws a private coin, updates the stateful world, and draws a
stateless challenge runs in the world's state alone. -/
def coinWorldChallengeProgram :
    OracleComp (unifSpec + (world + (Unit →ₒ Bool))) (Bool × Bool × Bool) := do
  let coin ← samplePrivateUniform Bool
  let enabled ← liftM ((unifSpec + (world + (Unit →ₒ Bool))).query (.inr (.inl (.inl ()))))
  let challenge ← liftM ((unifSpec + (world + (Unit →ₒ Bool))).query (.inr (.inr ())))
  pure (coin, enabled, challenge)

/-- Uniform stateless Boolean challenge handler. -/
def boolChallenge : QueryImpl (Unit →ₒ Bool) ProbComp where
  toFun _ := $ᵗ Bool

/-- State projection eliminates the unit state on a coin-enabled program while keeping the world
state. -/
example (n : Nat) :
    (simulateQ (countingWorld.prod (.ofStateless boolChallenge)).withImports.impl
        coinWorldChallengeProgram).run (n, PUnit.unit) =
      (fun z => (z.1, z.2, PUnit.unit)) <$>
        (simulateQ (unifSpec.passthrough +
          (countingWorld.impl.addLift boolChallenge :
            QueryImpl _ (StateT countingWorld.State ProbComp)))
          coinWorldChallengeProgram).run n :=
  Interactive.run_simulateQ_withImports_prod_ofStateless countingWorld boolChallenge _ n PUnit.unit

/-- Evaluating the coin-enabled product experiment via `experiment_prod_ofStateless` yields the
exact joint coin-and-challenge distribution. -/
example :
    (countingWorld.prod (.ofStateless boolChallenge)).experiment coinWorldChallengeProgram =
      (($ᵗ Bool : ProbComp Bool) >>= fun coin =>
        ($ᵗ Bool : ProbComp Bool) >>= fun challenge =>
          pure (coin, true, challenge)) := by
  rw [Interactive.experiment_prod_ofStateless]
  rfl

/-- Running the coin-enabled program from count `0` increments the world counter to `1` and keeps
the stateless factor's unit state unchanged. -/
example :
    (simulateQ (countingWorld.prod (.ofStateless boolChallenge)).withImports.impl
        coinWorldChallengeProgram).run (0, PUnit.unit) =
      (($ᵗ Bool : ProbComp Bool) >>= fun coin =>
        ($ᵗ Bool : ProbComp Bool) >>= fun challenge =>
          pure ((coin, true, challenge), (1, PUnit.unit))) := by
  rw [Interactive.run_simulateQ_withImports_prod_ofStateless]
  rfl

end Interactive.PrivateCoinTests

/-! The coin-enabled product-oracle projection lemmas use only the permitted kernel axioms. -/
run_cmd do
  for decl in [``Interactive.run_simulateQ_withImports_prod_ofStateless,
      ``Interactive.experiment_prod_ofStateless] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {decl}"
