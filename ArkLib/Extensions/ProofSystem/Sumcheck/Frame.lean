/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from commit c0fbaf2075e1f4190eca3c214e3536fa8098fdad,
ArkLib/ProofSystem/Sumcheck/Relative/{Summand,FinalEval}.lean.
-/
module

public import ArkLib.ProofSystem.Sumcheck.FinalEval

/-!
# Carrying public data and extra oracles through Sum-check

A frame preserves both components while the summand and its final evaluator
continue to use only their original inputs.
-/

@[expose] public section

namespace Sumcheck.Summand

open CPoly Interactive

section

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} (S : Summand R deg)
  {d : ℕ} (D : Fin d → R)

/-- **The summand `S` inside a larger protocol, with extra data that the rounds carry.** The
statement with `k` variables left is a statement of `S` with extra public data of type `P`, and the
oracle bundle is that of `S` with the extra oracles `B` on the right (`OracleBundle.sum`). The
summand is `S.poly` of the parts about `S`, and it reads neither the extra data nor the extra
oracles. Fixing the first variable fixes it in the parts about `S` and keeps the extra data. The
extra oracles pass through the identity map (`OracleMap.par` with `OracleMap.id B`). A protocol
that commits to a witness, draws a point `τ` and then runs Sum-check uses this summand to bring
`τ` and the committed oracle to the stage after the Sum-check. -/
def frame (P : Type) (B : OracleBundle) : Summand R deg where
  Stmt k := S.Stmt k × P
  Oracle k := (S.Oracle k).sum B
  poly x o := S.poly x.1 o.1
  fixStmt r x := (S.fixStmt r x.1, x.2)
  fixOracle r := (S.fixOracle r).par (OracleMap.id B)
  poly_fix r x o := S.poly_fix r x.1 o.1

variable (P : Type) (B : OracleBundle)

/-- A claim `((t, (x, p)), (o, b))` about `S.frame P B` holds exactly when its part `((t, x), o)`
about `S` holds. The extra data `p` and `b` play no role. -/
@[simp]
theorem mem_frame_language {k : ℕ} (t : R) (x : S.Stmt k) (p : P) (o : (S.Oracle k).Data)
    (b : B.Data) :
    ((t, (x, p)), (o, b)) ∈ (S.frame P B).language D k ↔ ((t, x), o) ∈ S.language D k :=
  Iff.rfl

/-- Fixing the first variable of a statement of `S.frame P B` fixes it in the statement of `S` and
keeps the extra data. -/
@[simp]
theorem frame_fixStmt {k : ℕ} (r : R) (x : S.Stmt (k + 1)) (p : P) :
    (S.frame P B).fixStmt r (x, p) = (S.fixStmt r x, p) :=
  rfl

/-- Fixing the first variable of the oracle data of `S.frame P B` fixes it in the data of `S` and
keeps the data of the extra oracles. -/
@[simp]
theorem frame_fixOracle_f {k : ℕ} (r : R) (o : (S.Oracle (k + 1)).Data) (b : B.Data) :
    ((S.frame P B).fixOracle r).f (o, b) = ((S.fixOracle r).f o, b) :=
  rfl

/-- **The extra oracles stay as they are.** After a round, a query `q` to the extra oracles `B`
runs as the same query `q` to the extra oracles before the round. Over a chain of rounds, a query
to `B` about the final claim therefore runs as the same query to `B` about the first claim. -/
theorem frame_fixOracle_impl_inr {k : ℕ} (r : R) (q : B.Query) :
    ((S.frame P B).fixOracle (k := k) r).impl (.inr q) =
      liftM (((S.frame P B).Oracle (k + 1)).spec.query
        (Sum.inr q : (S.Oracle (k + 1)).Query ⊕ B.Query)) :=
  simulateQ_spec_query _ q

/-- After a round, a query `q` to the oracles of `S` runs as the queries of `S.fixOracle r` to the
oracles of `S` before the round, and makes no query to `B`. -/
theorem frame_fixOracle_impl_inl {k : ℕ} (r : R) (q : (S.Oracle k).Query) :
    ((S.frame P B).fixOracle r).impl (.inl q) =
      simulateQ (OracleMap.fst (S.Oracle (k + 1)) B).impl ((S.fixOracle r).impl q) :=
  rfl

end

namespace FinalEval

open Interaction OracleComp Choreo

variable {R : Type} [CommSemiring R] [DecidableEq R] {deg : ℕ} {S : Summand R deg}

/-- **The program of `S.frame P B`.** The summand reads only the oracles of `S`, the left part of
the bundle, and the program is that of `S` with its queries sent to that part
(`VerifierComp.mapBundle` along `OracleMap.fst`). It makes no query to the extra oracles `B`. -/
def frame (E : S.FinalEval) (P : Type) (B : OracleBundle) : (S.frame P B).FinalEval where
  eval x := (E.eval x.1).mapBundle (c' := .base ((S.Oracle 0).sum B)) (OracleMap.fst _ _)
  eval_eq x o := (VerifierComp.eval_mapBundle (c := .base (S.Oracle 0))
    (c' := .base ((S.Oracle 0).sum B)) _ o _).trans (E.eval_eq x.1 o.1)

end FinalEval

end Sumcheck.Summand
