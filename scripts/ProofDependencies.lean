/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks

Adapted from Alexander Hicks's ArkLib #1288, d3cae1c72d450a11dd72ed00454c7784598511a3.
-/
import Lean

/-!
# Trace required dependencies through live proof terms

Use `lake env lean --run scripts/ProofDependencies.lean REQUIREMENTS.json` after building
the named modules. Exit codes are 0 for a complete match, 1 for an unmet requirement and
2 for a configuration or import error. This is a proof reuse check. Use the existing
axiom sweep separately to audit all imported dependencies.
-/

open Lean
namespace ProofDependencies

/-- A dependency traversal supplies edges and names of interest for each constant. -/
structure Traversal where
  edges : ConstantInfo → List Name
  seed : Name → ConstantInfo → Array Name

/-- Phase 1: DFS. Compute, for every constant reachable from the work list, an
under-approximation of its closure under `trav` (for the axiom sweep, the set of axioms it
transitively depends on), memoised across roots via `memo`. Also records the finalisation
order — a topological order of the dependency graph except inside mutual-inductive cycles.

`gray` marks constants whose dependencies are still being expanded. Back-edges (cycles,
which the kernel only permits inside mutual inductive families) contribute nothing in
this phase; `repair` below propagates to the true fixpoint. -/
partial def collect (env : Environment) (trav : Traversal) (stack : List Name)
    (gray : Std.HashSet Name) (memo : Std.HashMap Name (Array Name)) (order : Array Name) :
    Std.HashMap Name (Array Name) × Array Name :=
  match stack with
  | [] => (memo, order)
  | n :: rest =>
    if memo.contains n then
      collect env trav rest gray memo order
    else match env.find? n with
      | none => collect env trav rest gray (memo.insert n #[]) order
      | some ci =>
        let deps := trav.edges ci
        if gray.contains n then
          let axs := deps.foldl (init := trav.seed n ci) fun acc d =>
            match memo[d]? with
            | some as => as.foldl (init := acc) fun acc a =>
                if acc.contains a then acc else acc.push a
            | none => acc
          collect env trav rest gray (memo.insert n axs) (order.push n)
        else
          let pending := deps.filter fun d => !memo.contains d && !gray.contains d
          collect env trav (pending ++ stack) (gray.insert n) memo order

/-- Phase 2: propagate to fixpoint. The DFS under-approximates inside mutual-inductive
cycles (a member's taint may not reach its siblings), and — because `memo` persists
across roots — anything finalised after reading such a member inherits the error.
Re-deriving every set in finalisation order until nothing changes computes the least
fixpoint of the closure equations — for the axiom sweep, the true kernel-level axiom
dependency set. This is strictly more accurate than `#print axioms`, whose `CollectAxioms`
has the same mutual-family blind spot this phase repairs. Sets grow monotonically and are bounded,
so termination is immediate; in practice one or two passes suffice. -/
partial def repair (env : Environment) (trav : Traversal) (order : Array Name)
    (memo : Std.HashMap Name (Array Name)) : Std.HashMap Name (Array Name) :=
  let (memo', changed) := order.foldl (init := (memo, false)) fun (memo, changed) n =>
    match env.find? n with
    | none => (memo, changed)
    | some ci =>
      let deps := trav.edges ci
      let axs := deps.foldl (init := trav.seed n ci) fun acc d =>
        match memo[d]? with
        | some as => as.foldl (init := acc) fun acc a =>
            if acc.contains a then acc else acc.push a
        | none => acc
      let old := (memo[n]?.getD #[]).size
      if axs.size == old then (memo, changed)
      else (memo.insert n axs, true)
  if changed then repair env trav order memo' else memo'
def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-! ### How the check treats statements and proofs

The question is whether the *proof* of a subject `T` uses a required declaration `D`, as
opposed to `T`'s statement mentioning it. The check walks the same dependency graph with the
same two-phase solver as the axiom sweep, changed in three ways.

* **Proof edges.** Every constant is entered through its body (a proof or a definition
  body), never through its statement. Restating a claim as a lemma `L` and proving `T := L`
  therefore does not count as use. A constant with no body (an inductive, constructor,
  recursor, axiom or quotient) contributes everything `getUsedConstantsAsSet` reports for
  it. Dead code is removed from bodies, to a fixpoint, before their constants are read:
  a `have` or `let` whose variable is never used, a β-redex whose argument is discarded,
  and the major premise of a `casesOn` on a proposition whose minor premises ignore every
  field (what `obtain`, `rcases` and `cases` produce for an unused proof). A
  `have _ := D x` that the proof never consults is therefore not use.
* **The statement is blocked.** Let `S` be every constant reachable through proof edges
  from `T`'s statement. A proof term repeats its statement's constants (in binder types,
  implicit arguments and casts), so the walk from `T`'s proof treats each member of `S` as
  a leaf and never enters it. Without this rule, anything the body of a statement-named
  definition, instance or structure uses would count as use. `D` holds iff it occurs
  directly in `T`'s proof, or is an edge of some constant outside `S` that the walk
  reaches. When `D` is reachable but only through `S`, the result is reported distinctly as
  undecidable from the graph. This is still exit `1`, an unmet claim and not a broken
  file, because only the author can repair it: a requirement must name a theorem that the
  proof invokes itself.
* **No gaps the proof relies on.** `sorryAx` is marked like a required name and found by
  the same walk, so a subject fails (exit `1`, with a witness path) exactly when `sorryAx`
  is reachable from its live proof term through proof edges, with `S` blocked. A gap the
  proof relies on, directly or in any lemma or definition it enters, fails the
  requirement, since such a proof demonstrates nothing about reuse. A gap inside an object
  the statement names (production debt in a field unrelated to the claim) does not; the
  axiom baseline still accounts for it.

Compiler-generated and private constants (`_proof_n`, matchers, equation lemmas,
`_private` helpers) are ordinary constants of the graph and are walked through like any
other, so real use routed through them counts.

This is a guard against *accidental* non-reuse, not against an adversarial author. A
mention that survives elaboration but does no work still counts, for instance an argument
passed to a function that ignores it, or a discriminant of a `match` whose arms ignore it
(matcher applications are not simplified). Statement-blocking also has a cost in the other
direction: real use that happens only inside the body of something the statement names
fails, and the author must name a theorem the proof invokes directly instead. Lemmas that
`simp only` or `dsimp` apply by `rfl` leave no constant in the proof term, so they fail too.

Missing or ambiguous names, unknown keys, a subject without a proof term, and a subject
declared outside its configured module are configuration errors (exit `2`), never a silent
pass. -/

/-- The body under `k` leading lambdas, if `e` has them. -/
def lambdaBody? : Nat → Expr → Option Expr
  | 0, e => some e
  | k + 1, .lam _ _ b _ => lambdaBody? k b
  | _ + 1, _ => none

/-- Whether `e` mentions any of the loose bound variables `0, …, k - 1`. -/
def usesBVarsBelow (e : Expr) (k : Nat) : Bool :=
  (List.range k).any e.hasLooseBVar

/-- A placeholder for a dead subterm. It mentions no constant, and the rewritten term is
only ever read for its constants, never type-checked. -/
def deadTerm : Expr := .sort .zero

/-- If `s` is a `casesOn` on a proposition whose eliminator ignores the proof, the index of
that dead major premise. That is: the inductive is a `Prop` with at least one constructor,
the motive ignores its indices and the major premise, and every minor premise ignores every
constructor field. Any single minor premise then proves the result by itself, so the major
premise is not used.
This is what `obtain`, `rcases` and `cases` produce for an unused proof. -/
def deadCasesOnMajor? (env : Environment) (s : Expr) : Option Nat := do
  let .const c _ := s.getAppFn | none
  guard (isCasesOnRecursor env c)
  let .inductInfo iv ← env.find? c.getPrefix | none
  guard iv.type.getForallBody.isProp
  -- Without a constructor there is no minor premise to stand in for the major one: eliminating
  -- an empty proposition (`False.casesOn`, `obtain ⟨⟩ := h`) uses its proof essentially.
  guard !iv.ctors.isEmpty
  let args := s.getAppArgs
  let majorIdx := iv.numParams + 1 + iv.numIndices
  guard (args.size ≥ majorIdx + 1 + iv.ctors.length)
  guard (args[majorIdx]! != deadTerm)
  let motiveBody ← lambdaBody? (iv.numIndices + 1) args[iv.numParams]!
  guard !(usesBVarsBelow motiveBody (iv.numIndices + 1))
  for (ctor, i) in iv.ctors.zipIdx do
    let .ctorInfo cv ← env.find? ctor | none
    let minorBody ← lambdaBody? cv.numFields args[majorIdx + 1 + i]!
    guard !(usesBVarsBelow minorBody cv.numFields)
  return majorIdx

/-- One top-down pass of dead-code removal:
* a `let`/`have` (or `letFun`) whose variable the body never uses is replaced by its body;
* a β-redex whose bound variable is unused is replaced by its body;
* the major premise of a `casesOn` that ignores its proof (`deadCasesOnMajor?`) is
  replaced by `deadTerm`. -/
partial def dropDeadOnce (env : Environment) (e : Expr) : Expr :=
  e.replace fun s =>
    let body? : Option Expr := match s with
      | .letE _ _ _ b _ => if b.hasLooseBVar 0 then none else some b
      | .app (.lam _ _ b _) _ => if b.hasLooseBVar 0 then none else some b
      | _ =>
        if s.isAppOfArity ``letFun 4 then
          match s.appArg! with
          | .lam _ _ b _ => if b.hasLooseBVar 0 then none else some b
          | _ => none
        else none
    match body? with
    | some b => some (dropDeadOnce env (b.lowerLooseBVars 1 1))
    | none =>
      (deadCasesOnMajor? env s).map fun i =>
        dropDeadOnce env (mkAppN s.getAppFn (s.getAppArgs.set! i deadTerm))

/-- Remove dead code to a fixpoint. A single top-down pass cannot see that a binder becomes
dead once the code below it is removed: a chain of unused `have`s, a `have` consumed only by
a discarding redex, nested discarding redexes, or a `casesOn` whose minor premises read a
field only through dead code. Each pass shrinks the term, so iteration terminates. -/
partial def dropDeadBinders (env : Environment) (e : Expr) : Expr :=
  let e' := dropDeadOnce env e
  if e' == e then e else dropDeadBinders env e'

/-- The constants a body can consult once dead code is removed. -/
def liveConstants (env : Environment) (e : Expr) : List Name :=
  (dropDeadBinders env e).getUsedConstantsAsSet.toList

/-- Proof edges: the live constants of a declaration's body, or, for a declaration without
a body, everything `getUsedConstantsAsSet` reports (its type and, for inductive families,
constructors and recursors, the declarations it is generated from). -/
def proofEdges (env : Environment) (ci : ConstantInfo) : List Name :=
  match ci.value? (allowOpaque := true) with
  | some v => liveConstants env v
  | none => ci.getUsedConstantsAsSet.toList

/-- The closure problem of required proof dependency: proof edges, not entering any `blocked`
constant (it is a leaf), marking the required names. -/
def proofTraversal (env : Environment) (required : Std.HashSet Name)
    (blocked : Std.HashSet Name := {}) : Traversal where
  edges ci := if blocked.contains ci.name then [] else proofEdges env ci
  seed n _ := if required.contains n then #[n] else #[]

/-- One configured requirement: `theorem` (declared in `module`) must use every name in
`mustDependOn` in its proof. `note` is free text for reviewers, since JSON has no
comments. -/
structure Requirement where
  «theorem» : String
  module : String
  mustDependOn : Array String
  note : Option String := none
  deriving FromJson, ToJson

/-- The committed requirement file. -/
structure Requirements where
  requirements : Array Requirement
  deriving FromJson, ToJson

/-- Reject keys outside `allowed`: `FromJson` ignores them, so a misspelt key such as
`mustAlsoDependOn` would otherwise be dropped silently. -/
def checkKeys (j : Json) (allowed : List String) (ctx : String) : Except String Unit := do
  let obj ← j.getObj?
  for k in obj.keys do
    if !allowed.contains k then
      throw s!"unknown key \"{k}\" in {ctx} (allowed: {allowed})"

/-- Parse a requirement file strictly: no unknown keys at either level. -/
def parseRequirements (j : Json) : Except String Requirements := do
  checkKeys j ["requirements"] "the requirement file"
  if let .ok (.arr rs) := j.getObjVal? "requirements" then
    for r in rs do
      checkKeys r ["theorem", "module", "mustDependOn", "note"] "a requirement"
  fromJson? j

/-- Reject a requirement that could only pass vacuously, before importing anything.
Duplicates and self-references are rejected after name resolution, where two spellings of
one declaration are recognised as the same. -/
def validateRequirements (reqs : Requirements) : Except String Unit := do
  for r in reqs.requirements do
    if r.mustDependOn.isEmpty then
      throw s!"the requirement for {r.«theorem»} lists no dependencies"

/-- Resolve a configured name to a constant of `env`: the name itself, or else the one
constant whose printed name, or whose user-facing name if it is private, is `s`. Private
declarations can thus be named as written in source; an ambiguous name is an error. -/
def resolveName (env : Environment) (s : String) : Except String Name := do
  let n := s.toName
  if env.contains n then return n
  let hits := env.constants.fold (init := (#[] : Array Name)) fun acc c _ =>
    if c.toString == s || (privateToUserName? c).map (·.toString) == some s then
      acc.push c
    else acc
  match hits.toList with
  | [c] => return c
  | [] => throw s!"unknown declaration {s} (not in the environment of the configured \
      modules)"
  | _ => throw s!"{s} names several private declarations {hits}; use the full name"

/-- How one required name relates to the proof of its subject. -/
inductive Verdict where
  /-- Used; carries a witness path from the subject, and whether the statement names it
  too (in which case the use is a direct occurrence in the proof term). -/
  | used (path : List Name) (alsoInStatement : Bool)
  /-- Not used; the statement names it. -/
  | namedByStatement
  /-- Not used; reachable only through constants the statement names. -/
  | throughStatement
  /-- Not used, and not reachable from the statement either. -/
  | absent

/-- A shortest path from `t` to `d` under `trav`, whose first step is one of `roots` (the
constants `t`'s term mentions), read off the solved closure `memo`. The search is
breadth-first and only enters constants whose closure contains `d`. So it is linear in the
part of the graph that leads to `d`, and it succeeds whenever `d` is in a root's closure. -/
def witness (env : Environment) (trav : Traversal) (memo : Std.HashMap Name (Array Name))
    (d t : Name) (roots : List Name) : Option (List Name) := Id.run do
  if roots.contains d then return some [t, d]
  let leadsTo (n : Name) : Bool := (memo[n]?.getD #[]).contains d
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  for r in roots do
    if leadsTo r && !parent.contains r then
      parent := parent.insert r t
      queue := queue.push r
  let mut i := 0
  let mut found : Option Name := none
  while found.isNone && i < queue.size do
    let n := queue[i]!
    i := i + 1
    let some ci := env.find? n | continue
    let succs := trav.edges ci
    if succs.contains d then
      found := some n
    else
      for s in succs do
        if leadsTo s && !parent.contains s && s != t then
          parent := parent.insert s n
          queue := queue.push s
  let some last := found | return none
  -- Walk the parent links back to `t`; each is set once, so this terminates.
  let mut path : List Name := [d]
  let mut cur := last
  for _ in [0:parent.size + 1] do
    path := cur :: path
    if cur == t then break
    cur := parent[cur]?.getD t
  return some path

/-- The checked outcome of one requirement. -/
structure Outcome where
  subject : Name
  module : Name
  /-- A witness path to `sorryAx`, if the subject's proof relies on it. -/
  sorryPath? : Option (List Name)
  /-- Statement-closure constants the proof reaches (as blocked leaves) that carry
  `sorryAx`: admitted debt the proof touches only through objects the statement names. -/
  statementSorry : Array Name
  verdicts : Array (Name × Verdict)

/-- Resolve and check every requirement against `env`. `.error` is a configuration error. -/
def evaluateRequirements (env : Environment) (reqs : Requirements) :
    Except String (Array Outcome) := do
  let mut resolved : Array (Name × Name × ConstantInfo × Expr × Array Name) := #[]
  for r in reqs.requirements do
    let t ← resolveName env r.«theorem»
    let some ci := env.find? t | throw s!"unknown declaration {r.«theorem»}"
    let some idx := env.getModuleIdxFor? t
      | throw s!"{t} has no defining module in the imported environment"
    let mname := env.allImportedModuleNames[idx.toNat]!
    if mname.toString != r.module then
      throw s!"{t} is declared in {mname}, not in the configured module {r.module}"
    let some v := ci.value? (allowOpaque := true)
      | throw s!"{t} ({kindOf ci}) has no proof term whose dependencies could be checked"
    if resolved.any (·.1 == t) then
      throw s!"{t} has more than one requirement entry; merge them"
    let ds ← r.mustDependOn.mapM (resolveName env)
    for d in ds do
      if d == t then throw s!"the requirement for {t} lists the theorem itself"
      if (ds.filter (· == d)).size > 1 then
        throw s!"the requirement for {t} lists {d} more than once"
    resolved := resolved.push (t, mname, ci, v, ds)
  resolved.mapM fun (t, mname, ci, v, ds) => do
    -- `S`: everything reachable from the statement. `order` lists every constant the walk
    -- finalised, which is every constant it reached.
    let typeRoots := ci.type.getUsedConstantsAsSet.toList
    let strav := proofTraversal env (({} : Std.HashSet Name).insert ``sorryAx)
    let (smemo0, sOrder) := collect env strav typeRoots {} {} #[]
    let smemo := repair env strav sOrder smemo0
    let blocked : Std.HashSet Name := typeRoots.foldl (·.insert ·) (.ofArray sOrder)
    -- `sorryAx` is marked like a required name, so only a gap the proof itself relies on
    -- counts: one admitted inside an object the statement names is blocked with it.
    let required : Std.HashSet Name := ds.foldl (·.insert ·) ({} : Std.HashSet Name)
    let trav := proofTraversal env (required.insert ``sorryAx) blocked
    let roots := liveConstants env v
    let (memo0, order) := collect env trav roots {} {} #[]
    let memo := repair env trav order memo0
    let reaches (d : Name) : Bool :=
      roots.any fun c => c == d || (memo[c]?.getD #[]).contains d
    let sorryPath? := witness env trav memo ``sorryAx t roots
    if reaches ``sorryAx && sorryPath?.isNone then
      throw s!"internal error: {t} relies on sorryAx but no path was found"
    -- The blocked leaves the walk reached are the roots and finalised constants in `S`.
    let statementSorry : Array Name :=
      if sorryPath?.isSome then #[] else
        let reachedLeaves := (roots.toArray ++ order).filter blocked.contains
        let hits := reachedLeaves.filter fun c => (smemo[c]?.getD #[]).contains ``sorryAx
        (hits.foldl (init := (#[] : Array Name)) fun acc c =>
          if acc.contains c then acc else acc.push c).qsort (·.toString < ·.toString)
    let verdicts ← ds.mapM fun d => do
      let inType := typeRoots.contains d
      let reached := reaches d
      match witness env trav memo d t roots with
      | some path => pure (d, Verdict.used path inType)
      | none =>
        if reached then throw s!"internal error: {d} is reached from {t} but no path found"
        else if inType then pure (d, .namedByStatement)
        else if blocked.contains d then pure (d, .throughStatement)
        else pure (d, .absent)
    pure { subject := t, module := mname, sorryPath?, statementSorry, verdicts }

/-- Render a witness path. -/
def renderPath (path : List Name) : String := " -> ".intercalate (path.map toString)

/-- Print the outcomes. Returns the exit code: `1` iff some requirement is unmet. -/
def reportRequirements (results : Array Outcome) : IO UInt32 := do
  let mut unmet := 0
  let mut total := 0
  for o in results do
    IO.println s!"proof-dependencies: {o.subject} ({o.module}) must depend on:"
    if let some path := o.sorryPath? then
      unmet := unmet + 1
      IO.println s!"  UNMET   the proof depends on sorryAx, so it cannot demonstrate reuse\n\
        \x20           via {renderPath path}"
    if !o.statementSorry.isEmpty then
      IO.println s!"  note    admitted debt (sorryAx) is reachable only through constants the \
        statement names: {o.statementSorry}. Not counted against the proof; the axiom \
        baseline tracks it."
    for (d, verdict) in o.verdicts do
      total := total + 1
      match verdict with
      | .used path alsoInStatement =>
        let note := if alsoInStatement then " (also named by the statement)" else ""
        IO.println s!"  ok      {d}{note}\n            via {renderPath path}"
      | .namedByStatement =>
        unmet := unmet + 1
        IO.println s!"  UNMET   {d}: named by the statement, but not used by the proof"
      | .throughStatement =>
        unmet := unmet + 1
        IO.println s!"  UNMET   {d}: reachable only through constants named by the \
          statement; requirement cannot distinguish use. Require a theorem the proof \
          invokes directly."
      | .absent =>
        unmet := unmet + 1
        IO.println s!"  UNMET   {d}: not used by the proof"
  if unmet > 0 then
    IO.eprintln s!"proof-dependencies: {unmet} proof dependency failure(s) across {results.size} \
      requirement(s). A proof must invoke each listed declaration, without sorry; naming \
      it in the statement or importing its module is not enough."
    return 1
  IO.println s!"proof-dependencies: passed ({total} required proof \
    dependencies across {results.size} requirement(s))."
  return 0
/-- Import `roots` with every proof body visible, or report why not. -/
unsafe def importRoots (roots : Array Name) : IO (Option Environment) := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  try
    some <$> importModules (roots.map ({ module := · })) {} (trustLevel := 1024)
      (loadExts := true)
  catch e =>
    IO.eprintln s!"proof-dependencies: cannot import root modules {roots}: {e.toString}\n\
      (roots must be importable modules — glob-based libs without an umbrella \
      module cannot be swept by library name)"
    return none

/-- Import the modules the requirement file names and check
every requirement. With no requirements configured nothing is imported. -/
unsafe def runMustDependOn (path : String) : IO UInt32 := do
  if !(← System.FilePath.pathExists path) then
    IO.eprintln s!"proof-dependencies: requirement file {path} not found"
    return 2
  let reqs ← match Json.parse (← IO.FS.readFile path) >>= parseRequirements with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"proof-dependencies: cannot parse requirement file {path}: {e}"
      return 2
  if let .error e := validateRequirements reqs then
    IO.eprintln s!"proof-dependencies: invalid requirement file {path}: {e}"
    return 2
  if reqs.requirements.isEmpty then
    IO.eprintln s!"proof-dependencies: no requirements configured in {path}."
    return 2
  let modules := reqs.requirements.foldl (init := (#[] : Array Name)) fun acc r =>
    if acc.contains r.module.toName then acc else acc.push r.module.toName
  let some env ← importRoots modules | return 2
  match evaluateRequirements env reqs with
  | .ok results => reportRequirements results
  | .error e =>
    IO.eprintln s!"proof-dependencies: cannot check requirement file {path}: {e}"
    return 2

end ProofDependencies

unsafe def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: lake env lean --run scripts/ProofDependencies.lean REQUIREMENTS.json"
    return 2
  try
    ProofDependencies.runMustDependOn path
  catch e =>
    IO.eprintln s!"proof-dependencies: internal error: {e}"
    return 2
