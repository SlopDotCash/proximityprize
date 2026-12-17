/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Query logging adapted from ArkLib/Tests/ProofSystem/Sumcheck/FinalEval.lean.
-/
import ArkLib.Tests.ProofSystem.Sumcheck.Checked
import ArkLib.Extensions.ProofSystem.Sumcheck.Frame

/-! # Two rounds and the final check with a second oracle bundle -/

open Interactive Sumcheck

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ}
  (S : Summand R deg) (P : Type) (B : OracleBundle)

example (r : Fin 2 → R) (x : S.Stmt 2) (p : P) :
    (S.frame P B).fixStmts r (x, p) = (S.fixStmts r x, p) := rfl

example (r : Fin 2 → R) (o : (S.Oracle 2).Data) (b : B.Data) :
    ((S.frame P B).fixOracles r).f (o, b) = ((S.fixOracles r).f o, b) := rfl

example (E : S.FinalEval) (x : S.Stmt 0) (p : P) (o : (S.Oracle 0).Data) (b : B.Data) :
    ((E.frame P B).eval (x, p)).eval (c := .base ((S.Oracle 0).sum B)) (o, b) =
      (E.eval x).eval (c := .base (S.Oracle 0)) o :=
  ((E.frame P B).eval_eq (x, p) (o, b)).trans (E.eval_eq x o).symm

namespace Sumcheck.FrameTest

open CPoly Interaction OracleComp OracleSpec Sumcheck.Summand Sumcheck.FinalEvalTest
  Sumcheck.CheckedTest

/-- Carry a public flag and the untouched polynomial h through the two rounds. -/
abbrev framed : Summand F 1 := FinalEvalTest.S.frame Bool (input F 1 2)

/-- The program reads the folded polynomial and ignores h. -/
abbrev program : framed.FinalEval := FinalEvalTest.E.frame Bool (input F 1 2)

/-- info: true -/
#guard_msgs in
#eval runCheckedBlock program 15 ((), true) (f, h) && !runCheckedBlock program 14 ((), true) (f, h)

/-- Log queries to the folded polynomial (left) and the extra oracle (right). -/
def queryLog : Option Unit × List (Unit ⊕ Unit) :=
  let tr : OracleTranscript OracleProtocolSpec.done := ⟨⟩
  let data : (pathBundle (framed.Oracle 0) OracleProtocolSpec.done (toView _ tr).path).Data :=
    ((mulFinal.1, h), viewMessages _ tr)
  let log : QueryImpl (pathBundle (framed.Oracle 0) OracleProtocolSpec.done (toView _ tr).path).spec
      (StateM (List (Unit ⊕ Unit))) := ⟨fun q => do
    match q with
    | .inl (.inl _) => modify (· ++ [.inl ()])
    | .inl (.inr _) => modify (· ++ [.inr ()])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log
    ((Choreo.oracleVerifier program.finalCheck).verify (6, ((), true)) (toView _ tr)).run).run []

/-- info: true -/
#guard_msgs in
#eval queryLog.1.isSome && queryLog.2 == [.inl ()]

end Sumcheck.FrameTest
