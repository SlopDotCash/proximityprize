/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 7cd7828303ca4077dcad586709e604a062d9b57e.
-/
module

import all PolyFun.Interaction.Basic.StrategyOver
import all PolyFun.Interaction.TwoParty.Strategy
public import PolyFun.Interaction.TwoParty.Compose
public import ArkLib.Extensions.Interaction.Oracle.Restoration.Path

/-!
# Paired replay with restricted oracle access

The verifier can observe an oracle payload only through the declared interface. PolyFun's
runner retains the actual path so that the closed output uses exactly that execution's answers.
-/

@[expose] public section

namespace Interaction.Oracle

open OracleComp OracleSpec TwoParty
open PFunctor.FreeM.Displayed (Decoration)

namespace Verifier

/-- Role, interface, and pre-move query signature at a structural node. The interface describes
post-receive access; the context contains no concrete oracle payload or source handler. -/
@[reducible]
def Context : Oracle.Position.{0} → Type 1 :=
  fun position => TypeTree.RoleContext position ×
    TypeTree.OracleInterfaceContext position × PFunctor.{0, 0}

/-- The canonical combined role/access decoration. Access grows only in the continuation of an
oracle send; callers do not supply an arbitrary access annotation to the strategy package. -/
def decorate :
    (tree : Oracle.TypeTree.{0}) → tree.RoleDecoration → tree.OracleDecoration →
    PFunctor.{0, 0} → Decoration Context tree
  | .done, _, _, _ => ⟨⟩
  | .public _ rest, roles, oracles, initial =>
      ⟨⟨roles.1, PUnit.unit, initial⟩, fun move =>
        decorate (rest move) (roles.2 move) (oracles.2 move) initial⟩
  | .oracle _ rest, roles, oracles, initial =>
      ⟨⟨PUnit.unit, oracles.1, initial⟩, fun marker =>
        decorate (rest marker) (roles.2 marker) (oracles.2 marker)
          (Access.extend initial oracles.1)⟩

/-- Verifier-local syntax over the structural, not runtime, lens. Oracle-receive effects run over
the extended signature, but their continuation is indexed by `PUnit`, never the concrete payload.
Public-sender effects run after receipt; public-receiver effects run before the selected move. -/
def localSyntax {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    SyntaxOver (PFunctor.Lens.id TypeTree.basePFunctor) PUnit.{1} Context where
  Node := fun _ position data (Cont : position.Branch → Type) =>
    match position with
    | .public Moves =>
        match data.1 with
        | .sender => (move : Moves) →
            OracleComp (ambient + OracleSpec.ofPFunctor data.2.2) (Cont move)
        | .receiver =>
            OracleComp (ambient + OracleSpec.ofPFunctor data.2.2) ((move : Moves) × Cont move)
    | .oracle _ =>
        OracleComp (ambient + OracleSpec.ofPFunctor (Access.extend data.2.2 data.2.1))
          (Cont PUnit.unit)

/-- Functorial continuation maps for the restricted local syntax. They preserve the query
signature, public role, and oracle payload visibility at every node. -/
def localShape {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    ShapeOver (PFunctor.Lens.id TypeTree.basePFunctor) PUnit.{1} Context where
  toSyntaxOver := localSyntax ambient
  map := fun {_} {position} {data} {_} {_} f node =>
    match position, data with
    | .public _, ⟨.sender, _, _⟩ => fun move => f move <$> node move
    | .public _, ⟨.receiver, _, _⟩ => (fun ⟨move, next⟩ => ⟨move, f move next⟩) <$> node
    | .oracle _, _ => f PUnit.unit <$> node

/-- A restricted verifier fragment with ordinary leaf values. Its node effects and authoring
visibility are the same as completed verifiers; leaf values have no implicit terminal execution. -/
abbrev Fragment {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (Out : tree.BranchPath → Type) :=
  StrategyOver (localSyntax ambient) PUnit.unit tree (decorate tree roles oracles initial) Out

/-- Map ordinary fragment leaves while retaining every existing node effect. -/
def Fragment.mapOutput {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    {tree : Oracle.TypeTree.{0}} {roles : tree.RoleDecoration} {oracles : tree.OracleDecoration}
    {initial : PFunctor.{0, 0}} {A B : tree.BranchPath → Type}
    (f : (path : tree.BranchPath) → A path → B path)
    (verifier : Fragment ambient tree roles oracles initial A) :
    Fragment ambient tree roles oracles initial B :=
  ShapeOver.mapOutput (localShape ambient) (decorate tree roles oracles initial) f verifier

/-- A completed verifier is a fragment whose leaf returns the final query action. The executor
runs that action exactly once after the paired interaction has terminated. -/
abbrev Strategy {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (Out : tree.BranchPath → Type) :=
  Fragment ambient tree roles oracles initial (fun path => OracleComp
    (ambient + OracleSpec.ofPFunctor (TypeTree.accessAfter tree oracles initial path)) (Out path))

/-- Supply arbitrary input/earlier-message behavior while leaving ambient effects uninterpreted. -/
def liftAccessImpl {ι : Type} (ambient : OracleSpec.{0, 0} ι) (access : PFunctor.{0, 0})
    (impl : QueryImpl (OracleSpec.ofPFunctor access) Id) :
    QueryImpl (ambient + OracleSpec.ofPFunctor access) (OracleComp ambient) :=
  QueryImpl.add (QueryImpl.id' ambient)
    (show QueryImpl (OracleSpec.ofPFunctor access) (OracleComp ambient) from
      ⟨fun q => pure (impl q)⟩)

@[simp]
theorem liftAccessImpl_ambient {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (access : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor access) Id)
    (q : ambient.Domain) :
    liftAccessImpl ambient access impl (.inl q) = QueryImpl.id' ambient q :=
  rfl

@[simp]
theorem liftAccessImpl_source {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (access : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor access) Id)
    (q : access.A) :
    liftAccessImpl ambient access impl (.inr q) = pure (impl q) :=
  rfl

/-- The shared interpreter for restricted fragments. Only this adapter sees concrete oracle
messages. `finish` interprets a leaf using the actual accumulated handler; it is interpreter data,
never a parameter available to verifier authoring. Node effects keep their existing schedule. -/
def toCounterpartWith {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    (oracles : tree.OracleDecoration) → (initial : PFunctor.{0, 0}) →
    QueryImpl (OracleSpec.ofPFunctor initial) Id →
    (Leaf Out : tree.BranchPath → Type) →
    ((path : tree.BranchPath) →
      QueryImpl (OracleSpec.ofPFunctor (TypeTree.accessAfter tree oracles initial path)) Id →
      Leaf path → Out path) → Fragment ambient tree roles oracles initial Leaf →
    StrategyOver (SyntaxOver.TwoParty.pairedTypeTree (OracleComp ambient)) Participant.counterpart
      tree.toTypeTree (TypeTree.RoleDecoration.toTypeTreeRoles tree roles)
      (fun path => Out (TypeTree.ExecutionPath.ofTypeTreePath path).toBranchPath)
  | .done, _, _, _, impl, _, _, finish, verifier => finish PUnit.unit impl verifier
  | .public _ rest, ⟨.sender, roles⟩, oracles, initial, impl, Leaf, Out, finish, verifier =>
      fun move => do
        let next ← simulateQ (liftAccessImpl ambient initial impl) (verifier move)
        return toCounterpartWith ambient (rest move) (roles move) (oracles.2 move) initial impl
          (fun path => Leaf ⟨move, path⟩) (fun path => Out ⟨move, path⟩)
          (fun path => finish ⟨move, path⟩) next
  | .public _ rest, ⟨.receiver, roles⟩, oracles, initial, impl, Leaf, Out, finish, verifier => do
      let ⟨move, next⟩ ← simulateQ (liftAccessImpl ambient initial impl) verifier
      return ⟨move, toCounterpartWith ambient (rest move) (roles move) (oracles.2 move)
        initial impl (fun path => Leaf ⟨move, path⟩) (fun path => Out ⟨move, path⟩)
        (fun path => finish ⟨move, path⟩) next⟩
  | .oracle _ rest, roles, oracles, initial, impl, Leaf, Out, finish, verifier =>
      fun message => do
        let extended := Access.extend initial oracles.1
        let extendedImpl := Access.extendImpl initial oracles.1 impl message
        let next ← simulateQ (liftAccessImpl ambient extended extendedImpl) verifier
        return toCounterpartWith ambient (rest PUnit.unit) (roles.2 PUnit.unit)
          (oracles.2 PUnit.unit) extended extendedImpl
          (fun path => Leaf ⟨PUnit.unit, path⟩) (fun path => Out ⟨PUnit.unit, path⟩)
          (fun path => finish ⟨PUnit.unit, path⟩) next

set_option backward.isDefEq.respectTransparency false in
/-- Mapping fragment leaves changes only the interpreter's finish handler. Every node keeps
its original query program and ownership boundary. -/
theorem toCounterpartWith_mapOutput {ι : Type} (ambient : OracleSpec.{0, 0} ι) :
    (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    (oracles : tree.OracleDecoration) → (initial : PFunctor.{0, 0}) →
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) →
    (A B Out : tree.BranchPath → Type) →
    (f : (path : tree.BranchPath) → A path → B path) →
    (finish : (path : tree.BranchPath) →
      QueryImpl (OracleSpec.ofPFunctor (TypeTree.accessAfter tree oracles initial path)) Id →
      B path → Out path) → (verifier : Fragment ambient tree roles oracles initial A) →
    toCounterpartWith ambient tree roles oracles initial impl B Out finish
      (Fragment.mapOutput ambient f verifier) =
    toCounterpartWith ambient tree roles oracles initial impl A Out
      (fun path impl out => finish path impl (f path out)) verifier
  | .done, _, _, _, _, _, _, _, _, _, _ => rfl
  | .public Moves rest, ⟨.sender, roles⟩, oracles, initial, impl, A, B, Out, f, finish,
      verifier => by
      funext move
      change Moves at move
      simp only [Fragment.mapOutput, ShapeOver.mapOutput, localShape, decorate,
        toCounterpartWith]
      rw [simulateQ_map, bind_map_left]
      apply bind_congr
      intro next
      congr 1
      exact toCounterpartWith_mapOutput ambient (rest move) (roles move) (oracles.2 move)
        initial impl (fun path => A ⟨move, path⟩) (fun path => B ⟨move, path⟩)
        (fun path => Out ⟨move, path⟩) (fun path => f ⟨move, path⟩)
        (fun path => finish ⟨move, path⟩) next
  | .public Moves rest, ⟨.receiver, roles⟩, oracles, initial, impl, A, B, Out, f, finish,
      verifier => by
      let resultType := (move : Moves) ×
        StrategyOver (SyntaxOver.TwoParty.pairedTypeTree (OracleComp ambient))
          Participant.counterpart (rest move).toTypeTree
          (TypeTree.RoleDecoration.toTypeTreeRoles (rest move) (roles move))
          (fun path => Out ⟨move, (TypeTree.ExecutionPath.ofTypeTreePath path).toBranchPath⟩)
      let step : ((move : Moves) × Fragment ambient (rest move) (roles move)
          (oracles.2 move) initial (fun path => A ⟨move, path⟩)) →
          ((move : Moves) × Fragment ambient (rest move) (roles move)
          (oracles.2 move) initial (fun path => B ⟨move, path⟩)) := fun next =>
        ⟨next.1, Fragment.mapOutput ambient (fun path => f ⟨next.1, path⟩) next.2⟩
      change (simulateQ (liftAccessImpl ambient initial impl) (step <$> verifier) >>= fun next =>
        pure (⟨next.1, toCounterpartWith ambient (rest next.1) (roles next.1)
          (oracles.2 next.1) initial impl (fun path => B ⟨next.1, path⟩)
          (fun path => Out ⟨next.1, path⟩) (fun path => finish ⟨next.1, path⟩)
          next.2⟩ : resultType)) = _
      rw [simulateQ_map, bind_map_left]
      apply bind_congr
      intro ⟨move, next⟩
      apply congrArg pure
      apply congrArg (Sigma.mk move)
      exact toCounterpartWith_mapOutput ambient (rest move) (roles move) (oracles.2 move)
        initial impl (fun path => A ⟨move, path⟩) (fun path => B ⟨move, path⟩)
        (fun path => Out ⟨move, path⟩) (fun path => f ⟨move, path⟩)
        (fun path => finish ⟨move, path⟩) next
  | .oracle Messages rest, roles, oracles, initial, impl, A, B, Out, f, finish, verifier => by
      funext message
      change Messages at message
      let step := Fragment.mapOutput ambient (fun path => f ⟨PUnit.unit, path⟩)
        (roles := roles.2 PUnit.unit) (oracles := oracles.2 PUnit.unit)
        (initial := Access.extend initial oracles.1)
      change (simulateQ (liftAccessImpl ambient (Access.extend initial oracles.1)
          (Access.extendImpl initial oracles.1 impl message)) (step <$> verifier) >>= fun next =>
        pure (toCounterpartWith ambient (rest PUnit.unit) (roles.2 PUnit.unit)
          (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
          (Access.extendImpl initial oracles.1 impl message)
          (fun path => B ⟨PUnit.unit, path⟩) (fun path => Out ⟨PUnit.unit, path⟩)
          (fun path => finish ⟨PUnit.unit, path⟩) next)) = _
      rw [simulateQ_map, bind_map_left]
      apply bind_congr
      intro next
      apply congrArg pure
      exact toCounterpartWith_mapOutput ambient (rest PUnit.unit) (roles.2 PUnit.unit)
        (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
        (Access.extendImpl initial oracles.1 impl message)
        (fun path => A ⟨PUnit.unit, path⟩) (fun path => B ⟨PUnit.unit, path⟩)
        (fun path => Out ⟨PUnit.unit, path⟩) (fun path => f ⟨PUnit.unit, path⟩)
        (fun path => finish ⟨PUnit.unit, path⟩) next

/-- Interpret a value fragment as an ordinary counterpart, returning its boundary value directly. -/
def toCounterpartValue {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id)
    (Out : tree.BranchPath → Type) (verifier : Fragment ambient tree roles oracles initial Out) :=
  toCounterpartWith ambient tree roles oracles initial impl Out Out (fun _ _ out => out) verifier

/-- A finish handler uses precisely the source handler extracted from the runtime path.
This is an ordinary output map of the value interpreter, so it adds no node effects. -/
theorem toCounterpartWith_finish_eq_mapOutput {ι : Type}
    (ambient : OracleSpec.{0, 0} ι) :
    (tree : Oracle.TypeTree.{0}) → (roles : tree.RoleDecoration) →
    (oracles : tree.OracleDecoration) → (initial : PFunctor.{0, 0}) →
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) →
    (Leaf Out : tree.BranchPath → Type) →
    (finish : (path : tree.BranchPath) →
      QueryImpl (OracleSpec.ofPFunctor (TypeTree.accessAfter tree oracles initial path)) Id →
      Leaf path → Out path) → (verifier : Fragment ambient tree roles oracles initial Leaf) →
    toCounterpartWith ambient tree roles oracles initial impl Leaf Out finish verifier =
      StrategyOver.TwoParty.Counterpart.mapOutput (fun path leaf =>
        finish (TypeTree.ExecutionPath.ofTypeTreePath path).toBranchPath
          ((TypeTree.ExecutionPath.ofTypeTreePath path).closingImpl oracles initial impl) leaf)
        (toCounterpartValue ambient tree roles oracles initial impl Leaf verifier)
  | .done, _, _, _, _, _, _, _, _ => rfl
  | .public Moves rest, ⟨.sender, roles⟩, oracles, initial, impl, Leaf, Out, finish, verifier => by
      apply funext
      intro move
      change Moves at move
      change (do
        let next ← simulateQ (liftAccessImpl ambient initial impl) (verifier move)
        pure (toCounterpartWith ambient (rest move) (roles move) (oracles.2 move) initial impl
          (fun p => Leaf ⟨move, p⟩) (fun p => Out ⟨move, p⟩)
          (fun p => finish ⟨move, p⟩) next)) =
        StrategyOver.TwoParty.Counterpart.mapOutput (fun p leaf =>
          finish ⟨move, (TypeTree.ExecutionPath.ofTypeTreePath p).toBranchPath⟩
            ((TypeTree.ExecutionPath.ofTypeTreePath p).closingImpl (oracles.2 move) initial impl)
            leaf) <$> (do
          let next ← simulateQ (liftAccessImpl ambient initial impl) (verifier move)
          pure (toCounterpartValue ambient (rest move) (roles move) (oracles.2 move) initial impl
            (fun p => Leaf ⟨move, p⟩) next))
      rw [map_bind]
      simp only [map_pure]
      congr 1
      funext next
      congr 1
      exact toCounterpartWith_finish_eq_mapOutput ambient (rest move) (roles move)
        (oracles.2 move) initial impl (fun p => Leaf ⟨move, p⟩) (fun p => Out ⟨move, p⟩)
        (fun p => finish ⟨move, p⟩) next
  | .public Moves rest, ⟨.receiver, roles⟩, oracles, initial, impl, Leaf, Out, finish,
      verifier => by
      let resultType (Result : (TypeTree.public Moves rest).BranchPath → Type) :=
        (move : Moves) × StrategyOver (SyntaxOver.TwoParty.pairedTypeTree (OracleComp ambient))
          Participant.counterpart (rest move).toTypeTree
          (TypeTree.RoleDecoration.toTypeTreeRoles (rest move) (roles move))
          (fun p => Result ⟨move, (TypeTree.ExecutionPath.ofTypeTreePath p).toBranchPath⟩)
      change (do
        let ⟨move, next⟩ ← simulateQ (liftAccessImpl ambient initial impl) verifier
        pure (⟨move, toCounterpartWith ambient (rest move) (roles move) (oracles.2 move)
          initial impl (fun p => Leaf ⟨move, p⟩) (fun p => Out ⟨move, p⟩)
          (fun p => finish ⟨move, p⟩) next⟩ : resultType Out)) =
        (fun (result : resultType Leaf) => (⟨result.1,
          StrategyOver.TwoParty.Counterpart.mapOutput (fun p leaf =>
          finish ⟨result.1, (TypeTree.ExecutionPath.ofTypeTreePath p).toBranchPath⟩
            ((TypeTree.ExecutionPath.ofTypeTreePath p).closingImpl (oracles.2 result.1)
              initial impl) leaf) result.2⟩ : resultType Out)) <$> (do
          let ⟨move, next⟩ ← simulateQ (liftAccessImpl ambient initial impl) verifier
          pure (⟨move, toCounterpartValue ambient (rest move) (roles move) (oracles.2 move)
            initial impl (fun p => Leaf ⟨move, p⟩) next⟩ : resultType Leaf))
      rw [map_bind]
      simp only [map_pure]
      congr 1
      funext next
      rcases next with ⟨move, next⟩
      congr 2
      exact toCounterpartWith_finish_eq_mapOutput ambient (rest move) (roles move)
        (oracles.2 move) initial impl (fun p => Leaf ⟨move, p⟩) (fun p => Out ⟨move, p⟩)
        (fun p => finish ⟨move, p⟩) next
  | .oracle Messages rest, roles, oracles, initial, impl, Leaf, Out, finish, verifier => by
      apply funext
      intro message
      change Messages at message
      change (do
        let next ← simulateQ (liftAccessImpl ambient (Access.extend initial oracles.1)
          (Access.extendImpl initial oracles.1 impl message)) verifier
        pure (toCounterpartWith ambient (rest PUnit.unit) (roles.2 PUnit.unit)
          (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
          (Access.extendImpl initial oracles.1 impl message)
          (fun p => Leaf ⟨PUnit.unit, p⟩) (fun p => Out ⟨PUnit.unit, p⟩)
          (fun p => finish ⟨PUnit.unit, p⟩) next)) =
        StrategyOver.TwoParty.Counterpart.mapOutput (fun p leaf =>
          finish ⟨PUnit.unit, (TypeTree.ExecutionPath.ofTypeTreePath p).toBranchPath⟩
            ((TypeTree.ExecutionPath.ofTypeTreePath p).closingImpl (oracles.2 PUnit.unit)
              (Access.extend initial oracles.1) (Access.extendImpl initial oracles.1 impl message))
            leaf) <$> (do
          let next ← simulateQ (liftAccessImpl ambient (Access.extend initial oracles.1)
            (Access.extendImpl initial oracles.1 impl message)) verifier
          pure (toCounterpartValue ambient (rest PUnit.unit) (roles.2 PUnit.unit)
            (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
            (Access.extendImpl initial oracles.1 impl message)
            (fun p => Leaf ⟨PUnit.unit, p⟩) next))
      rw [map_bind]
      simp only [map_pure]
      congr 1
      funext next
      congr 1
      exact toCounterpartWith_finish_eq_mapOutput ambient (rest PUnit.unit) (roles.2 PUnit.unit)
        (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
        (Access.extendImpl initial oracles.1 impl message)
        (fun p => Leaf ⟨PUnit.unit, p⟩) (fun p => Out ⟨PUnit.unit, p⟩)
        (fun p => finish ⟨PUnit.unit, p⟩) next

/-- Interpret a completed verifier with the shared adapter. Its leaf is a terminal action;
translation neither executes the action nor inserts an extra protocol round. -/
def toCounterpart {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id)
    (Out : tree.BranchPath → Type) (verifier : Strategy ambient tree roles oracles initial Out) :=
  toCounterpartWith ambient tree roles oracles initial impl _ (fun path => OracleComp ambient
    (Out path)) (fun path impl action => simulateQ
      (liftAccessImpl ambient (TypeTree.accessAfter tree oracles initial path) impl) action)
    verifier

end Verifier

namespace Prover

/-- A prover is an ordinary PolyFun focal strategy on the runtime tree. Unlike the verifier, it
may remember concrete oracle messages; its private terminal output may depend on the full path. -/
abbrev Strategy {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration)
    (Out : tree.ExecutionPath → Type) :=
  StrategyOver (SyntaxOver.TwoParty.pairedTypeTree (OracleComp ambient)) Participant.focal
    tree.toTypeTree (TypeTree.RoleDecoration.toTypeTreeRoles tree roles)
    (fun path => Out (TypeTree.ExecutionPath.ofTypeTreePath path))

end Prover

/-- Execute the ordinary paired runner, then the terminal verifier action exactly once. All
ambient queries remain in the returned open program; stateful interpreters preserve their order. -/
def executeStrategies {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id)
    {OutP : tree.ExecutionPath → Type} {OutV : tree.BranchPath → Type}
    (prover : Prover.Strategy ambient tree roles OutP)
    (verifier : Verifier.Strategy ambient tree roles oracles initial OutV) :
    OracleComp ambient ((path : tree.ExecutionPath) × OutP path × OutV path.toBranchPath) := do
  let result ← TwoParty.run tree.toTypeTree (TypeTree.RoleDecoration.toTypeTreeRoles tree roles)
    prover (Verifier.toCounterpart ambient tree roles oracles initial impl OutV verifier)
  let out ← result.2.2
  return ⟨TypeTree.ExecutionPath.ofTypeTreePath result.1, result.2.1, out⟩

/-- Erasure of the actual exported executor to the existing runner and one terminal bind. This is
an open-program equation, not an equality obtained only after choosing a commutative handler. -/
theorem executeStrategies_eq_run {ι : Type} (ambient : OracleSpec.{0, 0} ι)
    (tree : Oracle.TypeTree.{0}) (roles : tree.RoleDecoration) (oracles : tree.OracleDecoration)
    (initial : PFunctor.{0, 0}) (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id)
    {OutP : tree.ExecutionPath → Type} {OutV : tree.BranchPath → Type}
    (prover : Prover.Strategy ambient tree roles OutP)
    (verifier : Verifier.Strategy ambient tree roles oracles initial OutV) :
    executeStrategies ambient tree roles oracles initial impl prover verifier = (do
      let result ← TwoParty.run tree.toTypeTree
        (TypeTree.RoleDecoration.toTypeTreeRoles tree roles) prover
        (Verifier.toCounterpart ambient tree roles oracles initial impl OutV verifier)
      let out ← result.2.2
      return ⟨TypeTree.ExecutionPath.ofTypeTreePath result.1, result.2.1, out⟩) :=
  rfl

end Interaction.Oracle

namespace Interaction.Oracle

/-- An optional terminal claim over the final branch signature.
`none` denotes verifier rejection. -/
abbrev TerminalClaim (protocol : Oracle.Protocol) (initial : PFunctor.{0, 0})
    (Stmt : protocol.tree.BranchPath → Type)
    {Idx : protocol.tree.BranchPath → Type}
    {Obj : (path : protocol.tree.BranchPath) → Idx path → Type}
    (Out : (path : protocol.tree.BranchPath) → OracleFamily (Idx path) (Obj path))
    (path : protocol.tree.BranchPath) :=
  Option (OpenClaim
    (OracleSpec.ofPFunctor (TypeTree.accessAfter protocol.tree protocol.oracles initial path))
    (Stmt path) (Out path))

/-- Data for closing a completed interaction. The carrier is public; executor equations or support
membership establish that its fields arose together. -/
structure CoreRun (protocol : Oracle.Protocol) (initial : PFunctor.{0, 0})
    (Stmt : protocol.tree.BranchPath → Type)
    {Idx : protocol.tree.BranchPath → Type}
    {Obj : (path : protocol.tree.BranchPath) → Idx path → Type}
    (Out : (path : protocol.tree.BranchPath) → OracleFamily (Idx path) (Obj path))
    (OutP : protocol.tree.ExecutionPath → Type) where
  /-- Concrete path, including hidden prover messages. -/
  path : protocol.tree.ExecutionPath
  /-- Input behavior used to interpret the final access signature. -/
  inputImpl : QueryImpl (OracleSpec.ofPFunctor initial) Id
  /-- Private prover output may depend on the concrete path. -/
  proverOut : OutP path
  /-- Optional verifier output at the recorded structural branch. -/
  outcome : TerminalClaim protocol initial Stmt Out path.toBranchPath

namespace CoreRun

variable {protocol : Oracle.Protocol} {initial : PFunctor.{0, 0}}
    {Stmt : protocol.tree.BranchPath → Type}
    {Idx : protocol.tree.BranchPath → Type}
    {Obj : (path : protocol.tree.BranchPath) → Idx path → Type}
    {Out : (path : protocol.tree.BranchPath) → OracleFamily (Idx path) (Obj path)}
    {OutP : protocol.tree.ExecutionPath → Type}

/-- Close using only this run's input and sent messages. Compiler inlining keeps the output
realization interface out of execution, while retaining the path's actual paired handler. -/
@[macro_inline]
def closed (run : CoreRun protocol initial Stmt Out OutP) :
    Option (ClosedClaim (Stmt run.path.toBranchPath) (Out run.path.toBranchPath)) :=
  run.outcome.map fun claim =>
    claim.closeWith (run.path.closingImpl protocol.oracles initial run.inputImpl)

end CoreRun

/-- Execute strategies and retain their actual outputs together with the input behavior
used by the same run. The ordinary strategy executor runs the terminal verifier action once. -/
@[macro_inline]
def executeStrategiesCore {ι : Type} {ambient : OracleSpec.{0, 0} ι}
    {protocol : Oracle.Protocol} {initial : PFunctor.{0, 0}}
    {Stmt : protocol.tree.BranchPath → Type}
    {Idx : protocol.tree.BranchPath → Type}
    {Obj : (path : protocol.tree.BranchPath) → Idx path → Type}
    {Out : (path : protocol.tree.BranchPath) → OracleFamily (Idx path) (Obj path)}
    {OutP : protocol.tree.ExecutionPath → Type}
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id)
    (prover : Prover.Strategy ambient protocol.tree protocol.roles OutP)
    (verifier : Verifier.Strategy ambient protocol.tree protocol.roles protocol.oracles initial
      (TerminalClaim protocol initial Stmt Out)) :
    OracleComp ambient (CoreRun protocol initial Stmt Out OutP) := do
  let result ← executeStrategies ambient protocol.tree protocol.roles protocol.oracles initial
    impl prover verifier
  return ⟨result.1, impl, result.2.1, result.2.2⟩

end Interaction.Oracle
