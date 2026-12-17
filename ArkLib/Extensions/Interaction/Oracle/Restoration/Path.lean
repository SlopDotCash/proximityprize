/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 7cd7828303ca4077dcad586709e604a062d9b57e.
-/
module

public import ArkLib.Relation.OracleInterface
public import PolyFun.Interaction.Basic.TypeTree
public import PolyFun.PFunctor.Free.Path.Execution
public import PolyFun.Interaction.TwoParty.Decoration
public import PolyFun.PFunctor.Free.Displayed.Cursor
public import PolyFun.PFunctor.Free.Displayed.Append
public import PolyFun.PFunctor.Free.Cursor.Append
public import VCVio.OracleComp.SimSemantics.Append

/-!
# Structural paths and oracle access for restoration replay

Retain the distinction between an executed message and its public structural branch for the
downstream fixed-round experiment. Message access uses the current Type-valued
`OracleInterface` and VCVio query handlers.
-/

@[expose] public section

universe u v

namespace Interaction.Oracle

/-! ## Polynomial substrate -/

/-- The two node positions in an oracle interaction tree.

A public move controls the continuation. An oracle message is retained at runtime, but its
structural branch is the unique `PUnit` value. -/
inductive Position : Type (u + 1) where
  | «public» : (Moves : Type u) → Position
  | «oracle» : (Messages : Type u) → Position

namespace Position

/-- The structural branch type selected by an oracle-tree position. -/
@[reducible]
def Branch : Position.{u} → Type u
  | .public Moves => Moves
  | .oracle _ => PUnit

end Position

namespace TypeTree

/-- The polynomial generating oracle interaction type trees. -/
@[reducible]
def basePFunctor : PFunctor.{u + 1, u} where
  A := Position
  B := Position.Branch

end TypeTree

/-- A dependent interaction tree distinguishing public moves from opaque oracle messages. -/
abbrev TypeTree : Type (u + 1) :=
  PFunctor.FreeM TypeTree.basePFunctor.{u} PUnit.{u + 1}

namespace TypeTree

/-! ## Constructors and elimination -/

/-- Terminal oracle interaction tree. -/
@[match_pattern, reducible]
def done : TypeTree := PFunctor.FreeM.pure PUnit.unit

/-- Public node whose concrete move selects the continuation. -/
@[match_pattern, reducible]
def «public» (Moves : Type u) (rest : Moves → TypeTree) : TypeTree :=
  PFunctor.FreeM.liftBind (.public Moves) rest

/-- Oracle node whose concrete message cannot affect the structural continuation. -/
@[match_pattern, reducible]
def «oracle» (Messages : Type u) (rest : PUnit.{u + 1} → TypeTree) : TypeTree :=
  PFunctor.FreeM.liftBind (.oracle Messages) rest

/-- Cases eliminator exposing the `done`, `public`, and `oracle` tree shapes. -/
@[elab_as_elim, cases_eliminator]
def casesOn {motive : TypeTree.{u} → Sort v}
    (tree : TypeTree)
    (done : motive TypeTree.done)
    («public» : (Moves : Type u) → (rest : Moves → TypeTree) →
      motive (TypeTree.public Moves rest))
    («oracle» : (Messages : Type u) → (rest : PUnit.{u + 1} → TypeTree) →
      motive (TypeTree.oracle Messages rest)) :
    motive tree :=
  match tree with
  | .done => done
  | .public Moves rest => «public» Moves rest
  | .oracle Messages rest => «oracle» Messages rest

/-- Structural recursor exposing induction hypotheses for every continuation. -/
@[elab_as_elim, induction_eliminator]
def recOn {motive : TypeTree.{u} → Sort v}
    (tree : TypeTree)
    (done : motive TypeTree.done)
    («public» : (Moves : Type u) → (rest : Moves → TypeTree) →
      ((move : Moves) → motive (rest move)) → motive (TypeTree.public Moves rest))
    («oracle» : (Messages : Type u) → (rest : PUnit.{u + 1} → TypeTree) →
      motive (rest PUnit.unit) → motive (TypeTree.oracle Messages rest)) :
    motive tree :=
  match tree with
  | .done => done
  | .public Moves rest =>
      «public» Moves rest (fun move => recOn (rest move) done «public» «oracle»)
  | .oracle Messages rest =>
      «oracle» Messages rest (recOn (rest PUnit.unit) done «public» «oracle»)

/-! ## Runtime lens -/

/-- Expose an oracle interaction tree as a generic runtime `Interaction.TypeTree`.

Both positions carry their concrete message type at runtime. The backwards direction is identity
at public nodes and forgets an oracle payload to the unique structural branch. -/
def runtimeLens : PFunctor.Lens basePFunctor _root_.Interaction.TypeTree.basePFunctor where
  toFunA
    | .public Moves => Moves
    | .oracle Messages => Messages
  toFunB
    | .public _, move => move
    | .oracle _, _ => PUnit.unit

@[simp]
theorem runtimeLens_toFunA_public (Moves : Type u) :
    runtimeLens.toFunA (.public Moves) = Moves :=
  rfl

@[simp]
theorem runtimeLens_toFunA_oracle (Messages : Type u) :
    runtimeLens.toFunA (.oracle Messages) = Messages :=
  rfl

@[simp]
theorem runtimeLens_toFunB_public (Moves : Type u) (move : Moves) :
    runtimeLens.toFunB (.public Moves) move = move :=
  rfl

@[simp]
theorem runtimeLens_toFunB_oracle (Messages : Type u) (message : Messages) :
    runtimeLens.toFunB (.oracle Messages) message = PUnit.unit :=
  rfl

/-- Erase the public/oracle distinction to the generic runtime type tree. -/
def toTypeTree (tree : TypeTree) : _root_.Interaction.TypeTree :=
  tree.mapLens runtimeLens

@[simp]
theorem toTypeTree_done : TypeTree.done.toTypeTree = _root_.Interaction.TypeTree.done :=
  rfl

@[simp]
theorem toTypeTree_public (Moves : Type u) (rest : Moves → TypeTree) :
    (TypeTree.public Moves rest).toTypeTree =
      _root_.Interaction.TypeTree.node Moves (fun move => (rest move).toTypeTree) :=
  rfl

@[simp]
theorem toTypeTree_oracle (Messages : Type u) (rest : PUnit.{u + 1} → TypeTree) :
    (TypeTree.oracle Messages rest).toTypeTree =
      _root_.Interaction.TypeTree.node Messages (fun _ => (rest PUnit.unit).toTypeTree) :=
  rfl

/-! ## Structural and runtime paths -/

/-- Complete structural choices through an oracle interaction tree. -/
abbrev BranchPath (tree : TypeTree.{u}) : Type u :=
  PFunctor.FreeM.Path tree

/-- Complete concrete runtime messages through an oracle interaction tree. -/
abbrev ExecutionPath (tree : TypeTree.{u}) : Type u :=
  PFunctor.FreeM.PathAlong runtimeLens tree

namespace ExecutionPath

/-- View an execution path as a path through the erased runtime type tree. -/
def toTypeTreePath {tree : TypeTree.{u}} (path : ExecutionPath tree) :
    _root_.Interaction.TypeTree.Path tree.toTypeTree :=
  PFunctor.FreeM.PathAlong.toMapLensPath runtimeLens tree path

/-- The number of authored nodes visited by an execution path. -/
def length {tree : TypeTree.{u}} (path : ExecutionPath tree) : Nat :=
  PFunctor.FreeM.Path.length tree.toTypeTree path.toTypeTreePath

@[simp] theorem length_done (path : ExecutionPath TypeTree.done) : path.length = 0 := rfl

/-- A path through a public move visits that node and then its continuation's nodes. -/
@[simp] theorem length_public {Moves : Type u} {next : Moves → TypeTree.{u}}
    (path : ExecutionPath (TypeTree.public Moves next)) :
    path.length = length path.2 + 1 := rfl

/-- A path through an oracle message visits that node and then its continuation's nodes. -/
@[simp] theorem length_oracle {Messages : Type u} {next : PUnit → TypeTree.{u}}
    (path : ExecutionPath (TypeTree.oracle Messages next)) :
    path.length = length path.2 + 1 := rfl

/-- Recover an execution path from a path through the erased runtime type tree. -/
def ofTypeTreePath {tree : TypeTree.{u}}
    (path : _root_.Interaction.TypeTree.Path tree.toTypeTree) : ExecutionPath tree :=
  PFunctor.FreeM.PathAlong.ofMapLensPath runtimeLens tree path

/-- Forget opaque oracle payloads while preserving public structural choices. -/
def toBranchPath {tree : TypeTree.{u}} (path : ExecutionPath tree) : BranchPath tree :=
  PFunctor.FreeM.projectPathAlong runtimeLens tree path

@[simp]
theorem toTypeTreePath_ofTypeTreePath {tree : TypeTree.{u}}
    (path : _root_.Interaction.TypeTree.Path tree.toTypeTree) :
    (ofTypeTreePath path).toTypeTreePath = path :=
  PFunctor.FreeM.PathAlong.toMapLensPath_ofMapLensPath runtimeLens tree path

@[simp]
theorem ofTypeTreePath_toTypeTreePath {tree : TypeTree.{u}} (path : ExecutionPath tree) :
    ofTypeTreePath path.toTypeTreePath = path :=
  PFunctor.FreeM.PathAlong.ofMapLensPath_toMapLensPath runtimeLens tree path

@[simp]
theorem toBranchPath_done (path : ExecutionPath TypeTree.done) :
    path.toBranchPath = PUnit.unit :=
  rfl

@[simp]
theorem toBranchPath_public (Moves : Type u) (rest : Moves → TypeTree)
    (path : ExecutionPath (TypeTree.public Moves rest)) :
    path.toBranchPath = ⟨path.1, ExecutionPath.toBranchPath path.2⟩ :=
  rfl

@[simp]
theorem toBranchPath_oracle (Messages : Type u) (rest : PUnit.{u + 1} → TypeTree)
    (path : ExecutionPath (TypeTree.oracle Messages rest)) :
    path.toBranchPath = ⟨PUnit.unit, ExecutionPath.toBranchPath path.2⟩ :=
  rfl

end ExecutionPath

end TypeTree
end Interaction.Oracle

namespace Interaction.Oracle.TypeTree

open Interaction.TwoParty
open PFunctor.FreeM.Displayed (Decoration)

/-! ## Node contexts -/

/-- Node-local role data. Oracle messages are always sender-owned, so their role is implicit. -/
@[reducible]
def RoleContext : Oracle.Position.{0} → Type
  | .public _ => Role
  | .oracle _ => PUnit

namespace RoleContext

/-- Expose every oracle-tree node as a runtime role, making oracle ownership explicitly sender. -/
def toRuntime : (position : Oracle.Position.{0}) → RoleContext position → Role
  | .public _, role => role
  | .oracle _, _ => .sender

@[simp]
theorem toRuntime_public (Moves : Type) (role : Role) :
    toRuntime (.public Moves) role = role :=
  rfl

@[simp]
theorem toRuntime_oracle (Messages : Type) (marker : PUnit) :
    toRuntime (.oracle Messages) marker = .sender :=
  rfl

end RoleContext

/-- Node-local oracle-interface data. Public nodes carry no oracle interface. -/
@[reducible]
def OracleInterfaceContext : Oracle.Position.{0} → Type 1
  | .public _ => PUnit
  | .oracle Messages => OracleInterface Messages

/-! ## Decorations -/

/-- Public-node roles over an oracle interaction tree. Oracle nodes carry the unique unit marker. -/
abbrev RoleDecoration (tree : Oracle.TypeTree.{0}) :=
  Decoration (P := basePFunctor) (α := PUnit.{1}) RoleContext tree

/-- Oracle interfaces over an oracle interaction tree. Public nodes carry the unique unit marker. -/
abbrev OracleDecoration (tree : Oracle.TypeTree.{0}) : Type 1 :=
  Decoration (P := basePFunctor) (α := PUnit.{1}) OracleInterfaceContext tree

namespace RoleDecoration

/-- Project roles to the erased generic runtime type tree. -/
def toTypeTreeRoles : (tree : Oracle.TypeTree.{0}) → RoleDecoration tree →
    TwoParty.RoleDecoration tree.toTypeTree
  | .done, _ => ⟨⟩
  | .public _ rest, ⟨role, roles⟩ =>
      ⟨role, fun move => toTypeTreeRoles (rest move) (roles move)⟩
  | .oracle _ rest, ⟨_, roles⟩ =>
      ⟨.sender, fun _ => toTypeTreeRoles (rest PUnit.unit) (roles PUnit.unit)⟩

@[simp]
theorem toTypeTreeRoles_done
    (roles : RoleDecoration (Oracle.TypeTree.done : Oracle.TypeTree.{0})) :
    toTypeTreeRoles .done roles = ⟨⟩ :=
  rfl

@[simp]
theorem toTypeTreeRoles_public (Moves : Type) (rest : Moves → Oracle.TypeTree.{0})
    (roles : RoleDecoration (Oracle.TypeTree.public Moves rest)) :
    toTypeTreeRoles (.public Moves rest) roles =
      ⟨roles.1, fun move => toTypeTreeRoles (rest move) (roles.2 move)⟩ :=
  rfl

@[simp]
theorem toTypeTreeRoles_oracle (Messages : Type)
    (rest : PUnit.{1} → Oracle.TypeTree.{0})
    (roles : RoleDecoration (Oracle.TypeTree.oracle Messages rest)) :
    toTypeTreeRoles (.oracle Messages rest) roles =
      ⟨.sender, fun _ => toTypeTreeRoles (rest PUnit.unit) (roles.2 PUnit.unit)⟩ :=
  rfl

end RoleDecoration

end Interaction.Oracle.TypeTree

namespace Interaction.Oracle

open Interaction.TwoParty

/-- An oracle interaction tree together with its role and oracle-interface decorations. -/
abbrev Protocol :=
  Σ tree : Oracle.TypeTree.{0}, tree.RoleDecoration × tree.OracleDecoration

namespace Protocol

/-- The underlying public/oracle interaction tree. -/
abbrev tree (protocol : Protocol) : Oracle.TypeTree.{0} :=
  protocol.1

/-- Roles at public nodes; oracle nodes are implicitly sender-owned. -/
abbrev roles (protocol : Protocol) : protocol.tree.RoleDecoration :=
  protocol.2.1

/-- Interfaces at oracle nodes; public nodes carry no interface. -/
abbrev oracles (protocol : Protocol) : protocol.tree.OracleDecoration :=
  protocol.2.2

/-- Terminal decorated protocol. -/
def done : Protocol :=
  ⟨.done, ⟨⟩, ⟨⟩⟩

/-- Public move with an explicit sender/receiver role. -/
def «public» (role : Role) (Moves : Type) (rest : Moves → Protocol) :
    Protocol :=
  ⟨.public Moves (fun move => (rest move).tree),
    ⟨role, fun move => (rest move).roles⟩,
    ⟨PUnit.unit, fun move => (rest move).oracles⟩⟩

/-- Oracle message with an explicit oracle interface. -/
def oracleWith (Messages : Type) (interface : OracleInterface Messages)
    (rest : Protocol) : Protocol :=
  ⟨.oracle Messages (fun _ => rest.tree),
    ⟨PUnit.unit, fun _ => rest.roles⟩,
    ⟨interface, fun _ => rest.oracles⟩⟩

/-- Oracle message using typeclass synthesis for its interface. -/
def «oracle» (Messages : Type) [OracleInterface Messages]
    (rest : Protocol) : Protocol :=
  oracleWith Messages inferInstance rest

@[simp]
theorem done_tree : (done : Protocol).tree = .done :=
  rfl

@[simp]
theorem done_roles : (done : Protocol).roles = ⟨⟩ :=
  rfl

@[simp]
theorem done_oracles : (done : Protocol).oracles = ⟨⟩ :=
  rfl

@[simp]
theorem public_tree (role : Role) (Moves : Type) (rest : Moves → Protocol) :
    (Protocol.public role Moves rest).tree = .public Moves (fun move => (rest move).tree) :=
  rfl

@[simp]
theorem public_roles (role : Role) (Moves : Type) (rest : Moves → Protocol) :
    (Protocol.public role Moves rest).roles = ⟨role, fun move => (rest move).roles⟩ :=
  rfl

@[simp]
theorem public_oracles (role : Role) (Moves : Type) (rest : Moves → Protocol) :
    (Protocol.public role Moves rest).oracles =
      ⟨PUnit.unit, fun move => (rest move).oracles⟩ :=
  rfl

@[simp]
theorem oracleWith_tree (Messages : Type) (interface : OracleInterface Messages)
    (rest : Protocol) :
    (oracleWith Messages interface rest).tree = .oracle Messages (fun _ => rest.tree) :=
  rfl

@[simp]
theorem oracleWith_roles (Messages : Type) (interface : OracleInterface Messages)
    (rest : Protocol) :
    (oracleWith Messages interface rest).roles =
      ⟨PUnit.unit, fun _ => rest.roles⟩ :=
  rfl

@[simp]
theorem oracleWith_oracles (Messages : Type) (interface : OracleInterface Messages)
    (rest : Protocol) :
    (oracleWith Messages interface rest).oracles = ⟨interface, fun _ => rest.oracles⟩ :=
  rfl

end Protocol
end Interaction.Oracle

namespace Interaction.Oracle

/-- An indexed family of realization types with explicitly selected oracle interfaces. -/
structure OracleFamily (Index : Type) (Realization : Index → Type) where
  /-- Observable interface, supplied as data rather than inferred. -/
  interface : ∀ i, OracleInterface (Realization i)

namespace OracleFamily

variable {I : Type} {Data : I → Type}

/-- Index carrier of the interface family. -/
abbrev Index (_ : OracleFamily I Data) := I

/-- The admissible realization type at each index. -/
abbrev Realization (O : OracleFamily I Data) : O.Index → Type := Data

/-- The dependent query signature of the explicit interfaces. -/
abbrev spec (O : OracleFamily I Data) := [O.Realization]ₒ' O.interface

/-- Arbitrary deterministic answers, without a representability assumption. -/
abbrev Behavior (O : OracleFamily I Data) := QueryImpl O.spec Id

/-- Interpret a family of admissible realizations through its declared interfaces. -/
def behaviorOfRealizations (O : OracleFamily I Data)
    (data : ∀ i, O.Realization i) : O.Behavior :=
  OracleInterface.simOracle0 O.Realization (O := O.interface) data

end OracleFamily

end Interaction.Oracle

namespace Interaction.Oracle

/-- A derived oracle is precisely a program for each output query. -/
structure VirtualOracle {I : Type} (srcSpec : OracleSpec.{0, 0} I)
    {OutIdx : Type} {OutRealization : OutIdx → Type}
    (Out : OracleFamily OutIdx OutRealization) where
  /-- The query program, interpreted by the upstream interpreter. -/
  query : QueryImpl Out.spec (OracleComp srcSpec)

namespace VirtualOracle

variable {I : Type} {J : Type} {K : Type}
  {srcSpec : OracleSpec.{0, 0} I}
  {AI : Type} {AO : AI → Type} {BI : Type} {BO : BI → Type}
  {A : OracleFamily AI AO} {B : OracleFamily BI BO}

/-- Expose an existing query implementation as a virtual oracle. -/
def ofQuery (query : QueryImpl A.spec (OracleComp srcSpec)) : VirtualOracle srcSpec A :=
  ⟨query⟩

/-- Evaluate each query using a deterministic source handler. Compiler inlining erases the
realization interface: interpreting an abstract query program needs only its source handler. -/
@[macro_inline]
def eval (a : VirtualOracle srcSpec A) (impl : QueryImpl srcSpec Id) : A.Behavior :=
  QueryImpl.compose impl a.query

/-- Substitute query programs for every source query. -/
@[macro_inline]
def substSource (a : VirtualOracle srcSpec A)
    {L : Type} {targetSpec : OracleSpec.{0, 0} L}
    (route : QueryImpl srcSpec (OracleComp targetSpec)) : VirtualOracle targetSpec A :=
  ⟨QueryImpl.compose route a.query⟩

@[simp]
theorem eval_substSource (a : VirtualOracle srcSpec A)
    {L : Type} {targetSpec : OracleSpec.{0, 0} L}
    (route : QueryImpl srcSpec (OracleComp targetSpec)) (impl : QueryImpl targetSpec Id) :
    (a.substSource route).eval impl = a.eval (QueryImpl.compose impl route) := by
  apply QueryImpl.ext
  intro q
  exact (QueryImpl.simulateQ_compose impl route (a.query q)).symm

/-- Add unused sources on the right. -/
@[macro_inline]
def sumWeaken (a : VirtualOracle srcSpec A) {L : Type} (extra : OracleSpec.{0, 0} L) :
    VirtualOracle (srcSpec + extra) A :=
  a.substSource ⟨fun q => liftM ((srcSpec + extra).query (.inl q))⟩

@[simp]
theorem eval_sumWeaken (a : VirtualOracle srcSpec A) {L : Type} (extra : OracleSpec.{0, 0} L)
    (impl : QueryImpl srcSpec Id) (other : QueryImpl extra Id) :
    (a.sumWeaken extra).eval (QueryImpl.add impl other) = a.eval impl := by
  rw [sumWeaken, eval_substSource]
  congr 1

end VirtualOracle

end Interaction.Oracle

namespace Interaction.Oracle

variable {OutIdx : Type} {OutRealization : OutIdx → Type}

/-- A statement and its oracles, with an explicit choice of representation. -/
structure ClaimWith {OutIdx : Type} {OutRealization : OutIdx → Type}
    (Rep : OracleFamily OutIdx OutRealization → Type) (Stmt : Type)
    (Out : OracleFamily OutIdx OutRealization) where
  /-- Public statement, including scalar results computed by the verifier. -/
  stmt : Stmt
  /-- Oracle component in the chosen representation. -/
  oracles : Rep Out

/-- An open claim carries programs over a source signature. -/
abbrev OpenClaim {I : Type} (srcSpec : OracleSpec.{0, 0} I)
    (Stmt : Type) (Out : OracleFamily OutIdx OutRealization) :=
  ClaimWith (VirtualOracle srcSpec) Stmt Out

/-- The relation boundary: only a statement and arbitrary deterministic behavior. -/
abbrev ClosedClaim (Stmt : Type)
    (Out : OracleFamily OutIdx OutRealization) :=
  ClaimWith OracleFamily.Behavior Stmt Out

namespace OpenClaim

variable {I : Type} {srcSpec : OracleSpec.{0, 0} I}
  {Stmt : Type} {Out : OracleFamily OutIdx OutRealization}

/-- Interpret the oracle component while retaining the run-determined statement. -/
@[macro_inline]
def closeWith (c : OpenClaim srcSpec Stmt Out) (impl : QueryImpl srcSpec Id) :
    ClosedClaim Stmt Out := ⟨c.stmt, c.oracles.eval impl⟩

end OpenClaim

end Interaction.Oracle

open OracleComp OracleSpec

namespace Interaction.Oracle

/-! Access uses the existing `PFunctor` carrier through `OracleSpec.ofPFunctor` / `toPFunctor`.
There is no second packed-signature record. Oracle payloads and queries are both in Type. -/

namespace Access

/-- Add a disjoint query slot for a newly sent oracle message. This is signature extension, not a
claim that two same-signature resources have the same identity. The signature's query domain must
reduce at implicit transparency when checking dependent query arguments in interpreter laws. -/
@[implicit_reducible]
def extend {Messages : Type} (access : PFunctor.{0, 0})
    (interface : OracleInterface Messages) : PFunctor.{0, 0} :=
  ((OracleSpec.ofPFunctor access) + @OracleInterface.spec _ interface).toPFunctor

/-- Extend a pure handler with the observable behavior of the concrete message just sent. -/
def extendImpl {Messages : Type} (access : PFunctor.{0, 0})
    (interface : OracleInterface Messages)
    (prior : QueryImpl (OracleSpec.ofPFunctor access) Id) (message : Messages) :
    QueryImpl (OracleSpec.ofPFunctor (Access.extend access interface)) Id :=
  QueryImpl.add prior
    (show QueryImpl (@OracleInterface.spec _ interface) Id from
      ⟨fun q => @OracleInterface.answer _ interface message q⟩)

@[simp]
theorem extendImpl_prior {Messages : Type} (access : PFunctor.{0, 0})
    (interface : OracleInterface Messages)
    (prior : QueryImpl (OracleSpec.ofPFunctor access) Id) (message : Messages) (q : access.A) :
    Access.extendImpl access interface prior message (.inl q) = prior q :=
  rfl

@[simp]
theorem extendImpl_latest {Messages : Type} (access : PFunctor.{0, 0})
    (interface : OracleInterface Messages)
    (prior : QueryImpl (OracleSpec.ofPFunctor access) Id) (message : Messages)
    (q : interface.Query) :
    Access.extendImpl access interface prior message (.inr q) =
      @OracleInterface.answer _ interface message q :=
  rfl

end Access

/-- Adding a sent message preserves every previously available virtual oracle's behavior. -/
@[simp]
theorem VirtualOracle.eval_sumWeaken_extendImpl {I : Type} {Data : I → Type}
    {family : OracleFamily I Data} {Messages : Type}
    (access : PFunctor.{0, 0})
    (view : VirtualOracle (OracleSpec.ofPFunctor access) family)
    (interface : OracleInterface Messages)
    (impl : QueryImpl (OracleSpec.ofPFunctor access) Id) (message : Messages) :
    (view.sumWeaken interface.spec).eval (Access.extendImpl access interface impl message) =
      view.eval impl :=
  VirtualOracle.eval_sumWeaken view interface.spec impl _

namespace TypeTree

open PFunctor.FreeM.Displayed (Decoration)

/-- Signature accumulated along a structural spine, including spines ending at a leaf. The
signature depends on public choices and interfaces, never on concrete oracle payloads. -/
def accessAlong :
    {tree residual : Oracle.TypeTree.{0}} →
    PFunctor.FreeM.Cursor.Spine tree residual → OracleDecoration tree →
    PFunctor.{0, 0} → PFunctor.{0, 0}
  | _, _, .root _, _, access => access
  | _, _, .down (a := Oracle.Position.public _) move tail, oracles, access =>
      accessAlong tail (oracles.2 move) access
  | _, _, .down (a := Oracle.Position.oracle _) marker tail, oracles, access =>
      accessAlong tail (oracles.2 marker) (Access.extend access oracles.1)

/-- Canonical available signature at a syntactic protocol prefix. A terminal cursor still retains
all earlier slots; a node-only decoration would lose that information at its unit-valued leaf. -/
def accessAt {tree : Oracle.TypeTree.{0}} (cursor : PFunctor.FreeM.Cursor tree)
    (oracles : OracleDecoration tree) (initial : PFunctor.{0, 0}) :
    PFunctor.{0, 0} :=
  accessAlong cursor.spine oracles initial

@[simp]
theorem accessAt_root (tree : Oracle.TypeTree.{0}) (oracles : OracleDecoration tree)
    (initial : PFunctor.{0, 0}) :
    accessAt (PFunctor.FreeM.Cursor.root tree) oracles initial = initial :=
  rfl

@[simp]
theorem accessAt_public {Moves : Type} {rest : Moves → Oracle.TypeTree.{0}}
    (move : Moves) (tail : PFunctor.FreeM.Cursor (rest move))
    (oracles : OracleDecoration (.public Moves rest)) (initial : PFunctor.{0, 0}) :
    accessAt (PFunctor.FreeM.Cursor.down move tail) oracles initial =
      accessAt tail (oracles.2 move) initial :=
  rfl

@[simp]
theorem accessAt_oracle {Messages : Type} {rest : PUnit.{1} → Oracle.TypeTree.{0}}
    (marker : PUnit.{1}) (tail : PFunctor.FreeM.Cursor (rest marker))
    (oracles : OracleDecoration (.oracle Messages rest)) (initial : PFunctor.{0, 0}) :
    accessAt (PFunctor.FreeM.Cursor.down marker tail) oracles initial =
      accessAt tail (oracles.2 marker) (Access.extend initial oracles.1) :=
  rfl

/-- Available signature after a complete structural path, derived from the terminal cursor. -/
def accessAfter (tree : Oracle.TypeTree.{0}) (oracles : OracleDecoration tree)
    (initial : PFunctor.{0, 0}) (path : BranchPath tree) : PFunctor.{0, 0} :=
  accessAt (PFunctor.FreeM.Cursor.ofPath tree path) oracles initial

@[simp]
theorem accessAfter_done (oracles : OracleDecoration (.done : Oracle.TypeTree.{0}))
    (initial : PFunctor.{0, 0}) (path : BranchPath .done) :
    accessAfter .done oracles initial path = initial :=
  rfl

@[simp]
theorem accessAfter_public (Moves : Type) (rest : Moves → Oracle.TypeTree.{0})
    (oracles : OracleDecoration (.public Moves rest)) (initial : PFunctor.{0, 0})
    (path : BranchPath (.public Moves rest)) :
    accessAfter (.public Moves rest) oracles initial path =
      accessAfter (rest path.1) (oracles.2 path.1) initial path.2 :=
  rfl

@[simp]
theorem accessAfter_oracle (Messages : Type) (rest : PUnit.{1} → Oracle.TypeTree.{0})
    (oracles : OracleDecoration (.oracle Messages rest)) (initial : PFunctor.{0, 0})
    (path : BranchPath (.oracle Messages rest)) :
    accessAfter (.oracle Messages rest) oracles initial path =
      accessAfter (rest path.1) (oracles.2 path.1) (Access.extend initial oracles.1) path.2 :=
  rfl

end TypeTree
end Interaction.Oracle

namespace Interaction.Oracle.TypeTree

/-- Concrete oracle messages along a structural path; public moves are already in the index. -/
def OracleMessagesAt : (tree : Oracle.TypeTree.{0}) → tree.BranchPath → Type
  | .done, _ => PUnit
  | .public _ rest, path => OracleMessagesAt (rest path.1) path.2
  | .oracle Messages rest, path => Messages × OracleMessagesAt (rest path.1) path.2

/-- A realized execution provides messages even when arbitrary message types may be empty. -/
def ExecutionPath.oracleMessages : {tree : Oracle.TypeTree.{0}} →
    (path : tree.ExecutionPath) → OracleMessagesAt tree path.toBranchPath
  | .done, _ => PUnit.unit
  | .public _ _, path => ExecutionPath.oracleMessages path.2
  | .oracle _ _, path => ⟨path.1, ExecutionPath.oracleMessages path.2⟩

/-- Interpret final access by extending the input handler with each actual oracle message. -/
def answerAfter : (tree : Oracle.TypeTree.{0}) → (oracles : tree.OracleDecoration) →
    (initial : PFunctor.{0, 0}) → (path : tree.BranchPath) →
    QueryImpl (OracleSpec.ofPFunctor initial) Id → OracleMessagesAt tree path →
    QueryImpl (OracleSpec.ofPFunctor (accessAfter tree oracles initial path)) Id
  | .done, _, _, _, impl, _ => impl
  | .public _ rest, oracles, initial, path, impl, messages =>
      answerAfter (rest path.1) (oracles.2 path.1) initial path.2 impl messages
  | .oracle _ rest, oracles, initial, path, impl, messages =>
      answerAfter (rest path.1) (oracles.2 path.1) (Access.extend initial oracles.1) path.2
        (Access.extendImpl initial oracles.1 impl messages.1) messages.2

/-- Final source behavior canonically extracted from one concrete path and its input behavior. -/
def ExecutionPath.closingImpl {tree : Oracle.TypeTree.{0}} (path : tree.ExecutionPath)
    (oracles : tree.OracleDecoration) (initial : PFunctor.{0, 0})
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) :
    QueryImpl (OracleSpec.ofPFunctor (accessAfter tree oracles initial path.toBranchPath)) Id :=
  answerAfter tree oracles initial path.toBranchPath impl path.oracleMessages

@[simp]
theorem ExecutionPath.closingImpl_done (path : ExecutionPath (.done : Oracle.TypeTree.{0}))
    (oracles : OracleDecoration .done) (initial : PFunctor.{0, 0})
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) :
    path.closingImpl oracles initial impl = impl := rfl

@[simp]
theorem ExecutionPath.closingImpl_public (Moves : Type) (rest : Moves → Oracle.TypeTree.{0})
    (path : ExecutionPath (.public Moves rest))
    (oracles : OracleDecoration (.public Moves rest)) (initial : PFunctor.{0, 0})
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) :
    path.closingImpl oracles initial impl =
      ExecutionPath.closingImpl path.2 (oracles.2 path.1) initial impl := rfl

@[simp]
theorem ExecutionPath.closingImpl_oracle (Messages : Type)
    (rest : PUnit.{1} → Oracle.TypeTree.{0}) (path : ExecutionPath (.oracle Messages rest))
    (oracles : OracleDecoration (.oracle Messages rest)) (initial : PFunctor.{0, 0})
    (impl : QueryImpl (OracleSpec.ofPFunctor initial) Id) :
    path.closingImpl oracles initial impl =
      ExecutionPath.closingImpl path.2 (oracles.2 PUnit.unit) (Access.extend initial oracles.1)
        (Access.extendImpl initial oracles.1 impl path.1) := rfl

end Interaction.Oracle.TypeTree
