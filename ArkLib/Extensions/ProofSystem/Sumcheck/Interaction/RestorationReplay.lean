/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 7cd7828303ca4077dcad586709e604a062d9b57e.
-/
module

public import ArkLib.Extensions.Interaction.Oracle.Restoration.Execution
public import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
public import ArkLib.Data.Probability.Instances
public import VCVio.EvalDist.ProbabilityBounds

/-!
# The aborting Sumcheck verifier and its local error

Apply the canonical round projection identities and the uniform polynomial collision bound
directly to the restoration certificate. The native verifier queries each committed polynomial
and exposes the original virtual oracle upon successful termination.
-/

@[expose] public section

namespace Sumcheck.Interaction.SingleRound

open OracleComp OracleSpec Polynomial
open _root_.Interaction.Oracle

noncomputable section

variable (R : Type) [CommSemiring R] (deg : ℕ)

/-- A degree-bounded polynomial message. -/
abbrev Message := R⦃≤ deg⦄[X]

/-- Evaluation is the entire observable interface of the refined polynomial. -/
@[reducible]
def polynomialInterface : OracleInterface (Message R deg) where
  Query := R
  spec := R →ₒ R
  answer p x := p.val.eval x

end
end Sumcheck.Interaction.SingleRound

namespace Sumcheck.Spec

open _root_.Interaction.Oracle

variable (R : Type) [CommSemiring R] (n deg : ℕ)

/-- The multivariate polynomial oracle with evaluation queries. The original polynomial remains
available at every round boundary.

It is noncomputable because the legacy evaluation interface of multivariate polynomials is. A
verifier that uses only its types stays executable. -/
noncomputable def polynomialFamily : OracleFamily Unit (OracleStatement R n deg) :=
  ⟨fun _ => inferInstance⟩

end Sumcheck.Spec

namespace Sumcheck.Interaction.MultivariateRound

variable (R : Type) [CommSemiring R] (n deg : ℕ)

noncomputable abbrev polynomialFamily := Spec.polynomialFamily R n deg

end Sumcheck.Interaction.MultivariateRound

namespace Sumcheck.Interaction.MultivariateRound

open OracleComp OracleSpec Polynomial
open _root_.Interaction.Oracle
open SingleRound

noncomputable section

variable (R : Type) [CommSemiring R] (n deg : ℕ)

/-- A closed round relation observes the retained multivariate behavior only. -/
def closedRelation {m : ℕ} (D : Fin m ↪ R) (i : Fin (n + 1))
    (claim : ClosedClaim (Spec.StatementRound R n i) (polynomialFamily R n deg)) : Prop :=
  (∑ x ∈ (Finset.univ.map D) ^ᶠ (n - i),
    claim.oracles ⟨(), Fin.append claim.stmt.challenges x ∘ Fin.cast (by omega)⟩) =
      claim.stmt.target

/-- The final closed round is precisely evaluation at the full challenge vector. -/
theorem closedRelation_last_iff {m : ℕ} (D : Fin m ↪ R)
    (claim : ClosedClaim (Spec.StatementRound R n (Fin.last n)) (polynomialFamily R n deg)) :
    closedRelation R n deg D (Fin.last n) claim ↔
      claim.oracles ⟨(), claim.stmt.challenges⟩ = claim.stmt.target := by
  unfold closedRelation
  have : IsEmpty (Fin (n - (Fin.last n).val)) := ⟨fun j => by
    have hj := j.isLt
    simp only [Fin.val_last, Nat.sub_self] at hj
    omega⟩
  erw [Fintype.piFinset_of_isEmpty]
  erw [Finset.univ_unique, Finset.sum_singleton]
  have heq : Fin.append claim.stmt.challenges
      (default : Fin (n - (Fin.last n).val) → R) ∘ Fin.cast (by simp) =
        claim.stmt.challenges := by
    funext j
    simp only [Fin.append, Function.comp_apply, Fin.addCases, Fin.val_cast,
      show j.val < (Fin.last n).val from j.isLt, dite_true]
    congr 1
  erw [heq]
  rfl

end
end Sumcheck.Interaction.MultivariateRound

namespace Sumcheck.Interaction.MultivariateRound

open OracleComp OracleSpec
open _root_.Interaction.Oracle
open SingleRound

noncomputable section

variable (R : Type) [CommSemiring R] (n deg : ℕ)

/-- A true accepted successor is precisely a collision with the honest round projection. -/
theorem acceptedRun_closedRelation_iff {m : ℕ} (D : Fin m ↪ R) (i : Fin n)
    (stmt : Spec.StatementRound R n i.castSucc) (p : Spec.OracleStatement R n deg ())
    (q : Message R deg) (r : R) :
    closedRelation R n deg D i.succ
      ⟨⟨q.val.eval r, Fin.snoc stmt.challenges r⟩,
        (polynomialFamily R n deg).behaviorOfRealizations (fun _ => p)⟩ ↔
      (Spec.SingleRound.projectedRoundPolynomial R n deg D i stmt.challenges p).val.eval r =
        q.val.eval r :=
  Spec.SingleRound.relationRound_output_iff R n deg D i stmt p r (q.val.eval r)

/-- False current relation gives the exact false univariate projected input claim. -/
theorem projected_sum_iff_closedRelation {m : ℕ} (D : Fin m ↪ R) (i : Fin n)
    (stmt : Spec.StatementRound R n i.castSucc) (p : Spec.OracleStatement R n deg ()) :
    ((Finset.univ.map D).toList.map (fun x =>
      (Spec.SingleRound.projectedRoundPolynomial R n deg D i stmt.challenges p).val.eval x)).sum =
        stmt.target ↔ closedRelation R n deg D i.castSucc
          ⟨stmt, (polynomialFamily R n deg).behaviorOfRealizations (fun _ => p)⟩ :=
  Spec.SingleRound.projected_sum_iff_relationRound R n deg D i stmt p

end
end Sumcheck.Interaction.MultivariateRound

open Interaction.Oracle

namespace Sumcheck.Interaction.MultivariateRound

open OracleComp OracleSpec
open SingleRound
open scoped ENNReal

noncomputable section

variable (n deg : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

omit [DecidableEq F] in
/-- When the sent sum passes, the true-successor event of the fresh challenge is bounded by
the existing actual single-round soundness theorem. -/
theorem uniform_successor_soundness {m : ℕ} (D : Fin m ↪ F) (i : Fin n)
    (stmt : Spec.StatementRound F n i.castSucc) (p : Spec.OracleStatement F n deg ())
    (q : Message F deg)
    (hfalse : ¬ closedRelation F n deg D i.castSucc
      ⟨stmt, (polynomialFamily F n deg).behaviorOfRealizations (fun _ => p)⟩)
    (hcheck : ((Finset.univ.map D).toList.map (fun x => q.val.eval x)).sum = stmt.target) :
    Pr{let r ← ($ᵗ F)}[closedRelation F n deg D i.succ
      ⟨⟨q.val.eval r, Fin.snoc stmt.challenges r⟩,
        (polynomialFamily F n deg).behaviorOfRealizations (fun _ => p)⟩] ≤
      (deg : ENNReal) / Fintype.card F := by
  let projected := Spec.SingleRound.projectedRoundPolynomial F n deg D i stmt.challenges p
  have hsum : ((Finset.univ.map D).toList.map (fun x => projected.val.eval x)).sum ≠
      stmt.target := fun h => hfalse ((projected_sum_iff_closedRelation F n deg D i stmt p).mp h)
  have hne : projected.val ≠ q.val := fun h => hsum (h ▸ hcheck)
  rw [prEvent_congr ($ᵗ F) _ _ (fun r => acceptedRun_closedRelation_iff F n deg D i stmt p q r)]
  exact Probability.prob_polynomial_eval_eq_le hne
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp projected.property))
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp q.property))

end
end Sumcheck.Interaction.MultivariateRound

open Interaction Interaction.Oracle

namespace Sumcheck.Interaction.Native.Core

open OracleComp OracleSpec
open SingleRound MultivariateRound

variable (R : Type) [CommSemiring R] (n deg : ℕ) (M : Type) (evaluate : M → R → R)

/-- Evaluation-only access to the actual round message. -/
@[reducible]
def messageInterface : OracleInterface M where
  Query := R
  spec := R →ₒ R
  answer message x := evaluate message x

/-- Each failed sum check takes a terminal public abort branch. -/
def protocol : ℕ → Protocol
  | 0 => .done
  | count + 1 => .oracleWith M (messageInterface R M evaluate)
      (.public .receiver (Option R) fun choice =>
        match choice with
        | none => .done
        | some _ => protocol count)

/-- The final claim has the full challenge vector and the claimed evaluation. -/
abbrev FinalStatement := Spec.StatementRound R n (Fin.last n)

variable {ι : Type} (ambient : OracleSpec ι)

/-- Query the latest message, leaving all earlier source slots available. -/
def latest (A : PFunctor) (x : R) :
    OracleComp
      (ambient + OracleSpec.ofPFunctor (Access.extend A (messageInterface R M evaluate))) R :=
  liftM ((ambient + OracleSpec.ofPFunctor (Access.extend A (messageInterface R M evaluate))).query
    (.inr (.inr x)))

/-- Sum the latest message over the declared domain. -/
def latestSum (A : PFunctor) : List R →
    OracleComp (ambient + OracleSpec.ofPFunctor (Access.extend A (messageInterface R M evaluate))) R
  | [] => pure 0
  | x :: xs => do
      let value ← latest R M evaluate ambient A x
      let rest ← latestSum A xs
      return value + rest

variable [DecidableEq R]

/-- The verifier uses only declared answers. Its original-oracle view is exported, never queried
to decide final acceptance. Aborting still runs the ordinary prover's response to the move. -/
def verifier (challenge : OracleComp ambient R) (domain : List R) :
    (count start : ℕ) → (finish : start + count = n) → (A : PFunctor) →
    VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg) →
    Spec.StatementRound R n ⟨start, by omega⟩ →
    Verifier.Strategy ambient (protocol R M evaluate count).tree (protocol R M evaluate count).roles
      (protocol R M evaluate count).oracles A
      (TerminalClaim (protocol R M evaluate count) A (fun _ => FinalStatement R n)
        (fun _ => polynomialFamily R n deg))
  | 0, start, finish, A, originalOracle, stmt =>
      pure (some ⟨⟨stmt.target, stmt.challenges ∘ Fin.cast (by simp; omega)⟩,
        originalOracle⟩)
  | count + 1, start, finish, A, originalOracle, stmt => do
      let total ← latestSum R M evaluate ambient A domain
      return do
        if total = stmt.target then
          let r ← OracleComp.liftComp challenge
            (ambient + OracleSpec.ofPFunctor (Access.extend A (messageInterface R M evaluate)))
          let value ← latest R M evaluate ambient A r
          return ⟨some r, verifier challenge domain count (start + 1) (by omega)
            (Access.extend A (messageInterface R M evaluate))
            (originalOracle.sumWeaken (messageInterface R M evaluate).spec)
            ⟨value, Fin.snoc stmt.challenges r⟩⟩
        else return ⟨none, pure none⟩

/-- Execute and close the full interaction, retaining its actual paired source handler. -/
def execute (challenge : OracleComp ambient R) (domain : List R)
    (count start : ℕ) (finish : start + count = n) (A : PFunctor)
    (originalOracle : VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg))
    (stmt : Spec.StatementRound R n ⟨start, by omega⟩)
    (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (prover : Prover.Strategy ambient (protocol R M evaluate count).tree
      (protocol R M evaluate count).roles (fun _ => Unit)) :
    OracleComp ambient (Option (ClosedClaim (FinalStatement R n) (polynomialFamily R n deg))) :=
  (fun run => CoreRun.closed run) <$>
    executeStrategiesCore (protocol := protocol R M evaluate count)
    impl prover
    (verifier R n deg M evaluate ambient challenge domain count start finish A originalOracle stmt)

/-- Truth at the final leaf is evaluation of the retained original behavior at the full prefix. -/
def outputRelation (claim : ClosedClaim (FinalStatement R n) (polynomialFamily R n deg)) : Prop :=
  claim.oracles ⟨(), claim.stmt.challenges⟩ = claim.stmt.target

omit [DecidableEq R] [CommSemiring R] in
/-- Pure resource interpretation of the newest message's evaluation. -/
theorem simulate_latest (A : PFunctor) (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (q : M) (x : R) :
    simulateQ (Verifier.liftAccessImpl ambient (Access.extend A (messageInterface R M evaluate))
      (Access.extendImpl A (messageInterface R M evaluate) impl q))
      (latest R M evaluate ambient A x) =
      pure (evaluate q x) := by
  rfl

omit [DecidableEq R] in
/-- Pure resource interpretation of the entire newest-message sum. -/
theorem simulate_latestSum (A : PFunctor) (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (q : M) (domain : List R) :
    simulateQ (Verifier.liftAccessImpl ambient (Access.extend A (messageInterface R M evaluate))
      (Access.extendImpl A (messageInterface R M evaluate) impl q))
      (latestSum R M evaluate ambient A domain) =
      pure (domain.map (fun x => evaluate q x)).sum := by
  induction domain with
  | nil => rfl
  | cons x xs ih =>
      simp only [latestSum, simulateQ_bind, simulate_latest, pure_bind, ih, simulateQ_pure]
      rfl

/-- With no rounds left, the terminal verifier exports the original view without querying it. -/
theorem execute_zero (challenge : OracleComp ambient R) (domain : List R)
    (start : ℕ) (finish : start + 0 = n) (A : PFunctor)
    (originalOracle : VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg))
    (stmt : Spec.StatementRound R n ⟨start, by omega⟩)
    (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (prover : Prover.Strategy ambient (protocol R M evaluate 0).tree
      (protocol R M evaluate 0).roles (fun _ => Unit)) :
    execute R n deg M evaluate ambient challenge domain 0 start finish A originalOracle stmt impl
      prover =
      pure (some ⟨⟨stmt.target, stmt.challenges ∘ Fin.cast (by simp; omega)⟩,
        originalOracle.eval impl⟩) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Decompose actual execution for every ordinary prover strategy. The response to a
successful challenge remains effectful; so does the prover's response to public abort. -/
theorem execute_succ (challenge : OracleComp ambient R) (domain : List R)
    (count start : ℕ) (finish : start + (count + 1) = n) (A : PFunctor)
    (originalOracle : VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg))
    (stmt : Spec.StatementRound R n ⟨start, by omega⟩)
    (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (prover : Prover.Strategy ambient (protocol R M evaluate (count + 1)).tree
      (protocol R M evaluate (count + 1)).roles (fun _ => Unit)) :
    execute R n deg M evaluate ambient challenge domain (count + 1) start finish A originalOracle
      stmt impl prover =
      (do
        let chosen ← prover
        if (domain.map (fun x => evaluate chosen.1 x)).sum = stmt.target then
          let r ← challenge
          let next ← chosen.2 (some r)
          execute R n deg M evaluate ambient challenge domain count (start + 1) (by omega)
            (Access.extend A (messageInterface R M evaluate))
            (originalOracle.sumWeaken (messageInterface R M evaluate).spec)
            ⟨evaluate chosen.1 r, Fin.snoc stmt.challenges r⟩
            (Access.extendImpl A (messageInterface R M evaluate) impl chosen.1) next
        else
          let _ ← chosen.2 none
          return none) := by
  simp only [execute, executeStrategiesCore, executeStrategies,
    map_eq_bind_pure_comp, bind_assoc, pure_bind]
  simp only [protocol, verifier, Protocol.oracleWith_tree, Protocol.oracleWith_roles,
    Protocol.oracleWith_oracles, Protocol.public_tree, Protocol.public_roles,
    Protocol.public_oracles, Protocol.done_tree, Protocol.done_roles,
    Verifier.toCounterpart, Verifier.toCounterpartWith,
    TypeTree.toTypeTree_oracle, TypeTree.toTypeTree_public,
    TypeTree.RoleDecoration.toTypeTreeRoles_oracle,
    TypeTree.RoleDecoration.toTypeTreeRoles_public, TypeTree.RoleDecoration.toTypeTreeRoles_done]
  dsimp only [TwoParty.run,
    InteractionOver.runTypeTree,
    InteractionOver.TwoParty.pairedTypeTree,
    InteractionOver.TwoParty.paired,
    TwoParty.participantProfile,
    TwoParty.collectParticipantOutputs]
  simp only [simulateQ_bind, simulateQ_pure, simulate_latestSum, pure_bind, bind_assoc]
  congr 1
  funext chosen
  split
  · simp only [simulateQ_bind, simulateQ_pure]
    rw [QueryImpl.simulateQ_liftComp_left_eq_of_apply _ (QueryImpl.id' ambient)
      (fun _ => rfl), simulateQ_id']
    simp only [simulate_latest, pure_bind, bind_assoc]
    rfl
  · rfl

end Sumcheck.Interaction.Native.Core

namespace Sumcheck.Interaction.Native

open OracleSpec SingleRound MultivariateRound

variable (R : Type) [CommSemiring R] (n deg : ℕ)

/-- The mathematical message specialization of the shared protocol. -/
def protocol := Core.protocol R (Message R deg) (fun q x => q.val.eval x)

/-- Final interaction-layer Sumcheck statement. -/
abbrev FinalStatement := Core.FinalStatement R n

variable {ι : Type} (ambient : OracleSpec ι)

/-- Close execution of the mathematical specialization. -/
def execute [DecidableEq R] := Core.execute R n deg (Message R deg)
  (fun q x => q.val.eval x) ambient
/-- Truth of the exported original-oracle evaluation claim. -/
def outputRelation := Core.outputRelation R n deg

/-- Mathematical specialization of the shared execution law. -/
theorem execute_zero [DecidableEq R] (challenge : OracleComp ambient R) (domain : List R)
    (start : ℕ) (finish : start + 0 = n) (A : PFunctor)
    (originalOracle : VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg))
    (stmt : Spec.StatementRound R n ⟨start, by omega⟩)
    (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (prover : Prover.Strategy ambient (protocol R deg 0).tree
      (protocol R deg 0).roles (fun _ => Unit)) :
    execute R n deg ambient challenge domain 0 start finish A originalOracle stmt impl prover =
      pure (some ⟨⟨stmt.target, stmt.challenges ∘ Fin.cast (by simp; omega)⟩,
        originalOracle.eval impl⟩) := by
  exact Core.execute_zero R n deg (Message R deg) (fun q x => q.val.eval x) ambient
    challenge domain start finish A originalOracle stmt impl prover

/-- Mathematical specialization of the shared execution law. -/
theorem execute_succ [DecidableEq R] (challenge : OracleComp ambient R) (domain : List R)
    (count start : ℕ) (finish : start + (count + 1) = n) (A : PFunctor)
    (originalOracle : VirtualOracle (OracleSpec.ofPFunctor A) (polynomialFamily R n deg))
    (stmt : Spec.StatementRound R n ⟨start, by omega⟩)
    (impl : QueryImpl (OracleSpec.ofPFunctor A) Id)
    (prover : Prover.Strategy ambient (protocol R deg (count + 1)).tree
      (protocol R deg (count + 1)).roles (fun _ => Unit)) :
    execute R n deg ambient challenge domain (count + 1) start finish A originalOracle
      stmt impl prover =
      (do
        let chosen ← prover
        if (domain.map (fun x => chosen.1.val.eval x)).sum = stmt.target then
          let r ← challenge
          let next ← chosen.2 (some r)
          execute R n deg ambient challenge domain count (start + 1) (by omega)
            (Access.extend A (polynomialInterface R deg))
            (originalOracle.sumWeaken (polynomialInterface R deg).spec)
            ⟨chosen.1.val.eval r, Fin.snoc stmt.challenges r⟩
            (Access.extendImpl A (polynomialInterface R deg) impl chosen.1) next
        else
          let _ ← chosen.2 none
          return none) := by
  exact Core.execute_succ R n deg (Message R deg) (fun q x => q.val.eval x) ambient
    challenge domain count start finish A originalOracle stmt impl prover

end Sumcheck.Interaction.Native
