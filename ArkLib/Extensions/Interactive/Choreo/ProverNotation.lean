/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 31763d5e7f6da2009b956257b892c2ec60b01af6.
-/
module

public import ArkLib.Interactive.Choreo.Notation

/-!
# Private prover computations in Choreo

Open `Interactive.Choreo.ProverNotation` with `open scoped` to use
`prover_protocol`. A separate line category keeps this syntax independent of the
canonical `protocol` macro. Both notations use the same Choreo scripts and steps.

A stack of `prover runs pat ← e` lines executes in order. Only the rest of the stack
and the immediately following private computation can see its bindings. The consuming
line can send a message, update the witness or produce an output with a witness clause.
A single run above a send has the same expansion as the canonical `prover samples`.

Use `prover updates witness := e` for a pure update and `prover updates witness ← e`
for a randomized one. Both change private state without sending a message. An update
counts as a move, so it may come before final verifier queries but cannot end a block.
-/

@[expose] public section

namespace Interactive

open Lean

namespace Choreo

/-- A line of a script in the `prover_protocol` notation. -/
declare_syntax_cat proverProtocolLine (behavior := both)

namespace ProverNotation

/-- `input pat, oracles F : B, witness w : W`: the script takes the input statement `pat` (a
pattern), and names the input oracles `F` and the prover's private state `w`. Both clauses are
optional. So are their types: `B` is the bundle of the input oracles and `W` the type of the
prover's private state. -/
syntax (name := inputLine) &"input " term:max (atomic(", " &"oracles ") ident (" : " term)?)?
  (atomic(", " &"witness ") ident (" : " term)?)? : proverProtocolLine

/-- `prover sends oracle g : X using I := e, witness w'`: the prover sends `e : X` as an oracle,
which the verifier may query through the interface `I` but cannot read. Later lines refer to it as
`g`. `using I` may be left out when `X` has an `OracleInterface` instance. The optional clause
`witness w'` sets the prover's private state after the move to `w'`, whose type may differ from the
type of the state before. -/
syntax (name := sendOracleLine) &"prover " &"sends " &"oracle " ident " : " term
  (" using " term)? " := " term (atomic(", " &"witness ") term)? : proverProtocolLine

/-- `prover sends a : X := e, witness w'`: the prover sends the public message `e : X`, which
later lines refer to as `a`. The optional clause `witness w'` sets the prover's private state after
the move to `w'`, whose type may differ from the type of the state before. -/
syntax (name := sendLine) &"prover " &"sends " ident " : " term " := " term
  (atomic(", " &"witness ") term)? : proverProtocolLine

/-- `prover runs pat ← e`: the prover runs the computation `e`, which may read the oracles in
scope and the prover's private state, and binds its result to `pat`. Several `prover runs` lines in
a row run one after the other, and a later line may use the variables of an earlier one. The line
right below the last of them is a `prover sends`, `prover sends oracle` or `prover updates witness`
line, or an `output` line with a `witness` clause. Only these lines (and the `prover runs` lines of
the stack) can use the variables of `pat`, in their payload, their `witness` clause and their
message name. The pattern is an identifier, `_`, an anonymous constructor `⟨p, …⟩`, a tuple
`(p, …)`, a parenthesized pattern or an ascription `(p : T)`, built from these. The macro rejects
any other pattern, such as `Prod.mk x y` or a structure instance: write `⟨x, y⟩` instead. -/
syntax (name := proverRunLine) &"prover " &"runs " term:max " ← " term : proverProtocolLine

/-- `prover updates witness := e`: the prover sets its private state to `e`. Nothing is sent. The
new state may have a different type, and the lines below keep the name of the state. -/
syntax (name := proverUpdateDetLine) &"prover " &"updates " &"witness" " := " term :
  proverProtocolLine

/-- `prover updates witness ← e`: the prover sets its private state to the result of the
computation `e`, which may read the oracles in scope and the prover's private state. Nothing is
sent. The new state may have a different type, and the lines below keep the name of the state. -/
syntax (name := proverUpdateCompLine) &"prover " &"updates " &"witness" " ← " term :
  proverProtocolLine

/-- `verifier sends challenge r : C`: the verifier sends a challenge `r : C`. -/
syntax (name := challengeLine) &"verifier " &"sends " &"challenge " ident " : " term :
  proverProtocolLine

/-- `verifier queries a : T := h q`: the verifier queries the oracle `h` at `q` and names the
answer `a`. The answer type `T` is optional. -/
syntax (name := queryLine) &"verifier " &"queries " ident (" : " term)? " := " ident term:max :
  proverProtocolLine

/-- `verifier queries a i : T := h q for i < n`: the verifier queries the oracle `h` at `q` for
`i = 0, …, n - 1`, in this order, and names the answers `a i`. The answer type `T` is optional and
may depend on `i`. -/
syntax (name := queryEachLine) &"verifier " &"queries " ident ident (" : " term)? " := " ident
  term:max " for " ident " < " term : proverProtocolLine

/-- `verifier runs v : T := prog`: the verifier runs the computation `prog : VerifierComp …`,
which may query the oracles in scope and log checks, and names its result `v`. The result type `T`
is optional, and `v` may be `_`. -/
syntax (name := runLine) &"verifier " &"runs " binderIdent (" : " term)? " := " term :
  proverProtocolLine

/-- `verifier checks "name" : φ`: the verifier checks the decidable proposition `φ` under the
name `"name"`, and rejects if it fails. Without a name, the check is named by the source text of
`φ`. -/
syntax (name := checkLine) &"verifier " &"checks " (str " : ")? term : proverProtocolLine

/-- `output e, oracles M, witness e'`: the output statement is `e`, the output oracles are `M`
and the prover's private state at the end is `e'`. Both clauses are optional. The statement `e`
may use the answers of queries after the last move; the clauses `M` and `e'` may not. The oracle
map `M` may be a tuple `(M₁, …, Mₖ)` of maps, whose output oracles are the sum of their bundles. -/
syntax (name := outputLine) &"output " term (atomic(", " &"oracles ") term)?
  (atomic(", " &"witness ") term)? : proverProtocolLine

/-- `run pat, oracles G : B, witness w : W ← e using M`: run the script `e` on the current
statement. `pat` names the statement that `e` outputs, `G` its output oracles and `w` the prover's
state at its end, for the lines below. The part up to `←` is optional, and so are its two clauses
and their types. `B` is the bundle of the output oracles of `e`, and `W` is the type of the
prover's state at its end. The oracle map `M` goes from the oracles in scope to the input oracles
of `e`. A `run` line needs it after an oracle message of the block. It also needs it when the input
oracles of `e` differ from the oracles in scope, even with no oracle message before it. The map `M`
may be a tuple `(M₁, …, Mₖ)` of maps, which runs `e` on the sum of their bundles. As the last line
of a block, `run e` is the block's output and names nothing. -/
syntax (name := runScriptLine) &"run "
  (atomic(term (atomic(", " &"oracles ") ident (" : " term)?)?
    (atomic(", " &"witness ") ident (" : " term)?)? " ← "))?
  term (" using " term)? : proverProtocolLine

/-- `repeat i < n from x₀, statement T i, oracles B i, witness W i, protocol p i` followed by
indented lines: run the indented body for `i = 0, …, n - 1`, from the statement `x₀ : T 0`. Round
`i` takes a statement of type `T i` with the oracles `B i` and the prover's state of type `W i`,
and has the protocol `p i`. The body is a block that starts with an `input` line, or a single
`run` line. The `statement` clause is required. The clauses `from x₀`, `oracles`, `witness` and
`protocol` are optional, and the clauses that are present come in this order. An `input` line
right after the body names the loop's output.

`repeat downward k < n from x₀, statement T k, …` counts down: it runs the body for
`k = n - 1, …, 0`, from the statement `x₀ : T n`. Round `k` takes a statement of type `T (k + 1)`
with the oracles `B (k + 1)` and the prover's state of type `W (k + 1)`, has the protocol `p k`,
and outputs a statement of type `T k`. -/
syntax (name := repeatLine) &"repeat " (atomic(&"downward " lookahead(ident)))? ident " < " term
  (" from " term)? ", " &"statement " withPosition(term)
  (atomic(", " &"oracles ") withPosition(term))? (atomic(", " &"witness ") withPosition(term))?
  (atomic(", " &"protocol ") withPosition(term))? colGt many1Indent(proverProtocolLine) :
  proverProtocolLine

/-- A Choreo script with private prover computations. The block starts with
`input` and ends with `output` or a final `run`. -/
scoped syntax (name := proverProtocolNotation) "prover_protocol"
  many1Indent(proverProtocolLine) : term

/-- Whether the identifier `v` refers to the variable `n`, alone or as the head of a dotted
identifier such as `n.foo`. As in Lean's resolution of local names, the two must have the same
macro scopes, and the name of `n` without its scopes must be a prefix of that of `v`. A quotation
appends its scopes after the last component: `n.foo` written next to `n` in the same quotation
becomes `n.foo` with the scopes of `n`. -/
private meta def refersTo (n v : Name) : Bool :=
  let nv := extractMacroScopes n
  let vv := extractMacroScopes v
  nv.scopes == vv.scopes && nv.ctx == vv.ctx && nv.imported == vv.imported &&
    nv.name.isPrefixOf vv.name

/-- An identifier in `s` that refers to the variable `n` (see `refersTo`). The search does not look
at binders: an occurrence bound inside `s` counts, and so does a named argument `(n := e)`. -/
private meta partial def findIdent (n : Name) (s : Syntax) : Option Syntax :=
  match s with
  | .ident _ _ v _ => if refersTo n v then some s else none
  | .node _ _ args => args.findSome? (findIdent n)
  | _ => none

/-- The identifiers of an input pattern whose names, without macro scopes, have no dot: the
variables of the pattern, and also constructor names such as `none` and type names in ascriptions
if the pattern has them. -/
private meta partial def patternVars (s : Syntax) : Array Name :=
  match s with
  | .ident _ _ v _ =>
    if !v.isAnonymous && v.eraseMacroScopes.isAtomic then #[v] else #[]
  | .node _ _ args => args.foldl (fun acc a => acc ++ patternVars a) #[]
  | _ => #[]

/-- The binders of the pattern of a `prover runs` line, with the type expressions of its
ascriptions. The supported patterns are identifiers, `_`, anonymous constructors `⟨p, …⟩`, tuples
`(p, …)`, ordinary parentheses `(p)` and ascriptions `(p : T)`, built from these. Any other pattern,
such as a structure instance `{fst := x}`, is an error, since its field labels and types would
count as binders. In an ascription, only `p` has binders, and `T` is returned as a type. A simple
identifier counts as a binder, also a constructor name such as `none`, as in `patternVars`. -/
private meta partial def patternBinders (s : Syntax) : MacroM (Array Name × Array Syntax) := do
  match s with
  | .ident _ _ v _ =>
    pure (if !v.isAnonymous && v.eraseMacroScopes.isAtomic then #[v] else #[], #[])
  | .atom .. => pure (#[], #[])
  | .node _ k args =>
    if k == ``Lean.Parser.Term.hole || k == ``Lean.Parser.hygieneInfo ||
        k == ``Lean.Parser.Term.hygienicLParen then
      pure (#[], #[])
    else if k == ``Lean.Parser.Term.typeAscription && args.size > 1 then
      let (vs, tys) ← patternBinders args[1]!
      pure (vs, tys ++ args.extract 2 args.size)
    else if k == ``Lean.Parser.Term.anonymousCtor || k == ``Lean.Parser.Term.tuple ||
        k == ``Lean.Parser.Term.paren || k == nullKind then
      args.foldlM (init := (#[], #[])) fun (vs, tys) a => do
        let (vs', tys') ← patternBinders a
        pure (vs ++ vs', tys ++ tys')
    else
      Macro.throwErrorAt s "a `prover runs` pattern supports only identifiers, `_`, `⟨...⟩`, \
        tuples and type ascriptions"
  | _ => pure (#[], #[])

/-- The `i`-th argument of the optional clause `opt`, if the clause is present. -/
private meta def optArg (opt : Syntax) (i : Nat) : Option Syntax :=
  if opt.getNumArgs == 0 then none else some opt[i]

/-- Whether a line is a move of the protocol: a message, a challenge, a `prover runs` or
`prover updates witness` line, or a `run` or `repeat` line. The verifier's final computation is the
part of the block after the last move. -/
private meta def isMove (s : Syntax) : Bool :=
  s.getKind == ``sendOracleLine || s.getKind == ``sendLine || s.getKind == ``challengeLine ||
    s.getKind == ``proverRunLine || s.getKind == ``proverUpdateDetLine ||
    s.getKind == ``proverUpdateCompLine || s.getKind == ``runScriptLine ||
    s.getKind == ``repeatLine

/-- Whether a line is a `run` line or a `repeat` line, which read the current statement. -/
private meta def readsCurrent (s : Syntax) : Bool :=
  s.getKind == ``runScriptLine || s.getKind == ``repeatLine

/-- Whether a line is a `run` line that names nothing: no pattern, oracles or witness. -/
private meta def isBareRun (s : Syntax) : Bool :=
  s.getKind == ``runScriptLine && s[1].getNumArgs == 0

/-- Check a name `x` that a line introduces, against the names of the script so far. These are a
pair: the names of the oracles and of the witness, each with a description for error messages, and
every name the lines have introduced. The name `x` must not be the name of an oracle or of the
witness, and if `x` names a new oracle or the witness (`isPrivate`), no line may have introduced
it before. -/
private meta def checkFresh (names : Array (Name × String) × Array Name) (x : Ident)
    (isPrivate : Bool) : MacroM Unit := do
  let n := x.getId
  if let some (_, what) := names.1.find? (·.1 == n) then
    Macro.throwErrorAt x s!"`{n.eraseMacroScopes}` already names {what}. A script cannot reuse the \
      name of an oracle or of the witness, because prover expressions and verifier lines read it \
      differently."
  if isPrivate && names.2.contains n then
    Macro.throwErrorAt x s!"`{n.eraseMacroScopes}` already names a value of this script. An oracle \
      or the witness needs a name of its own, because prover expressions and verifier lines read \
      it differently."

/-- Record a public name: an input variable, a message, a challenge or a query answer. -/
private meta def addPublic (names : Array (Name × String) × Array Name) (n : Name) :
    Array (Name × String) × Array Name :=
  (names.1, names.2.push n)

/-- Record the name of an oracle or of the witness, described by `what`. -/
private meta def addPrivate (names : Array (Name × String) × Array Name) (n : Name)
    (what : String) : Array (Name × String) × Array Name :=
  (names.1.push (n, what), names.2.push n)

/-- The label of a check line: the named string, or the source text of the condition. -/
private meta def checkLabel (s : Syntax) : TSyntax `str :=
  match optArg s[2] 0 with
  | some n => ⟨n⟩
  | none => Syntax.mkStrLit ((s[3].reprint.getD "check").trimAscii.toString)

/-- The binder of the answer of a query line, with its type if the line gives one. -/
private meta def queryBinder (s : Syntax) : MacroM Term := do
  let a : Ident := ⟨s[2]⟩
  match optArg s[3] 1 with
  | some T => `(($a : $(⟨T⟩)))
  | none => pure a

/-- The binder of the result of a `verifier runs` line, with its type if the line gives one.
Also returns the name that the binder introduces, unless the binder is `_`. -/
private meta def runBinder (s : Syntax) : MacroM (Term × Option Ident) := do
  let b := s[2][0]
  let (v, x) : Term × Option Ident ←
    if b.isIdent then pure (⟨b⟩, some ⟨b⟩) else do pure (← `(_), none)
  match optArg s[3] 1 with
  | some T => return (← `(($v : $(⟨T⟩))), x)
  | none => return (v, x)

/-- The parts of a query line over `i < n`: the binder of the answers, with their type
`(i : Fin n) → T` if the line gives `T`, and the query computation
`VerifierComp.ofFn n fun (i : Fin n) => VerifierComp.query h q`. -/
private meta def queryEachParts (names : Array (Name × String) × Array Name) (s : Syntax) :
    MacroM (Term × Term) := do
  let a : Ident := ⟨s[2]⟩
  let i : Ident := ⟨s[3]⟩
  let h : Ident := ⟨s[6]⟩
  let q : Term := ⟨s[7]⟩
  let j : Ident := ⟨s[9]⟩
  let n : Term := ⟨s[11]⟩
  unless i.getId == j.getId do
    Macro.throwErrorAt j s!"expected the index `{i.getId.eraseMacroScopes}` of \
      `{a.getId.eraseMacroScopes} {i.getId.eraseMacroScopes}`"
  checkFresh names i false
  let binder ← match optArg s[4] 1 with
    | some A => `(($a : ($i : Fin $n) → $(⟨A⟩)))
    | none => pure a
  return (binder, ← `(VerifierComp.ofFn $n fun ($i : Fin $n) => VerifierComp.query $h $q))

/-- The prover's function for a line, `fun w data => result`, where `result` first reads from
`data` the contents of each oracle in `oracles` whose name occurs in `uses`. -/
private meta def proverFun (oracles : Array Ident) (wit : Ident) (uses : Syntax) (result : Term) :
    MacroM Term := do
  let mut body := result
  for n in oracles.reverse do
    if (findIdent n.getId uses).isSome then
      body ← `(let $n := (OracleMap.weaken $n).f data; $body)
  `(fun $wit data => $body)

/-- The term inside the ordinary parentheses around `M`, or `M` itself. A type ascription
`(M : T)` is not an ordinary parenthesis and stays. -/
private meta partial def stripParens (M : Term) : Term :=
  match M with
  | `(($M')) => stripParens M'
  | _ => M

/-- The oracle map of the `oracles` clause of an `output` line or of the `using` clause of a `run`
line, moved to the current scope. A tuple `(M₁, …, Mₖ)` of `k ≥ 2` maps gives the right-nested
pair `M₁'.pair (… Mₖ')` of its components, each read by the same rule. Hence `(f, (g, h))` gives
the same map as `(f, g, h)`, and `((f, g), h)` gives a left-nested pair. Ordinary parentheses
around a tuple are ignored. Any other term `M`, including a parenthesized `(M)`, gives
`OracleMap.weaken M`, with the parentheses kept. -/
private meta partial def weakenMap (M : Term) : MacroM Term := do
  match stripParens M with
  | `(($M₁, $Ms,*)) =>
    let Ms : Array Term := #[M₁] ++ Ms.getElems
    let mut acc ← weakenMap Ms.back!
    for Mi in Ms.pop.reverse do
      acc ← `(OracleMap.pair $(← weakenMap Mi) $acc)
    return acc
  | _ => `(OracleMap.weaken $M)

/-- The names of a script so far. The first component lists the names of the oracles and of the
witness in scope, each with a description for error messages. The second lists every name the
lines have introduced. -/
private abbrev Names := Array (Name × String) × Array Name

/-- The description of a variable of a `prover runs` pattern in `stale`. -/
private meta def proverRunDesc : String := "a value bound by a `prover runs` line"

/-- Reject an identifier in `stx` that refers to a name of `stale`. These are the names of the
oracles and the witness of a scope that a `run` or `repeat` line has ended, and the variables of
a `prover runs` line, which only the lines of its stack and the line right below it can use. -/
private meta def checkStale (stale : Array (Name × String)) (stx : Syntax) : MacroM Unit := do
  for (n, what) in stale do
    if let some occ := findIdent n stx then
      if what == proverRunDesc then
        Macro.throwErrorAt occ s!"`{n.eraseMacroScopes}` is bound by a `prover runs` line. Only \
          the later `prover runs` lines of its stack and the line right below the stack can use \
          it."
      else
        Macro.throwErrorAt occ s!"`{n.eraseMacroScopes}` names {what} before a `run` or \
          `repeat` line. After such a line, the oracles in scope are the output oracles of the \
          script it runs, and the prover's state is the state at its end. Name them with the \
          `oracles` and `witness` clauses of the line, or of an `input` line after a loop."

/-- The verifier's final computation, from the lines after the last move: their queries and
checks, then the output statement of the `output` line. `finals` are the answers of the queries
and the results of the `verifier runs` lines before the current line, each with a description for
error messages. Returns the computation, the output oracles and the prover's final state,
if the `output` line gives them. -/
private meta partial def finalComp (names : Names) (stale : Array (Name × String))
    (finals : Array (Ident × String)) :
    List Syntax → MacroM (Term × Option Term × Option Term)
  | [] => Macro.throwError "a protocol ends with an `output` line"
  | s :: rest => do
    checkStale stale s
    let kind := s.getKind
    if kind == ``outputLine then
      let M : Option Term := (optArg s[2] 2).map (⟨·⟩)
      let w : Option Term := (optArg s[3] 2).map (⟨·⟩)
      for (a, what) in finals do
        for clause in [M, w] do
          if let some occ := clause.bind (findIdent a.getId ·.raw) then
            Macro.throwErrorAt occ s!"`{a.getId.eraseMacroScopes}` is {what} after the last \
              move. The output statement can use it, but the `oracles` and `witness` clauses \
              cannot."
      return (← `(pure $(⟨s[1]⟩)), M, w)
    else if kind == ``queryLine then
      let a : Ident := ⟨s[2]⟩
      checkFresh names a false
      let (k, M, w) ← finalComp (addPublic names a.getId) stale
        (finals.push (a, "the answer of a query")) rest
      let h : Ident := ⟨s[5]⟩
      let q : Term := ⟨s[6]⟩
      return (← `(VerifierComp.query $h $q >>= fun $(← queryBinder s) => $k), M, w)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨s[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names s
      let (k, M, w) ← finalComp (addPublic names a.getId) stale
        (finals.push (a, "the answer of a query")) rest
      return (← `($comp >>= fun $binder => $k), M, w)
    else if kind == ``runLine then
      let (binder, x) ← runBinder s
      let (names, finals) ← match x with
        | some x => do
          checkFresh names x false
          pure (addPublic names x.getId, finals.push (x, "the result of a `verifier runs` line"))
        | none => pure (names, finals)
      let (k, M, w) ← finalComp names stale finals rest
      return (← `($(⟨s[5]⟩) >>= fun $binder => $k), M, w)
    else if kind == ``checkLine then
      let (k, M, w) ← finalComp names stale finals rest
      let φ : Term := ⟨s[3]⟩
      return (← `(VerifierComp.check $(checkLabel s) (decide ($φ)) >>= fun _ => $k), M, w)
    else Macro.throwErrorAt s "unexpected line"

/-- The state of the expansion before a line. -/
private structure Ctx where
  /-- The names of the oracles in scope. -/
  oracles : Array Ident
  /-- The name that the prover's functions give the prover's state. -/
  wit : Ident
  /-- The names of the script so far. -/
  names : Names
  /-- The names that later lines may not mention: the oracles and witnesses of scopes that a `run`
  or `repeat` line has ended, and the variables of a `prover runs` stack after the line that
  consumes it (see `checkStale`). -/
  stale : Array (Name × String)
  /-- The current statement, which a `run` or `repeat` line runs its script on. -/
  cur : Term
  /-- Whether the block has sent an oracle message since its scope began. -/
  extended : Bool

/-- The error for a `prover runs` line that no line of the right kind follows. -/
private meta def proverRunFollowMsg : String :=
  "a `prover runs` line must be followed by another `prover runs` line, a `prover sends` line, a \
    `prover updates witness` line or an `output` line with a `witness` clause"

/-- A stack of `prover runs` lines that a consuming line follows, as the macro reads it. -/
private structure Runs where
  /-- The patterns and computations of the lines, in order. -/
  binds : Array (Term × Term) := #[]
  /-- The patterns and computations again, for the oracles that the prover's function reads. -/
  uses : Array Syntax := #[]
  /-- The variables that the patterns bind. -/
  vars : Array Name := #[]
  /-- The stale names before the stack. -/
  outer : Array (Name × String)
  /-- The stale names that the consuming line sees: those before the stack, without the variables
  that the stack binds. -/
  cur : Array (Name × String)

/-- The empty stack, in a scope with the stale names `stale`. -/
private meta def Runs.empty (stale : Array (Name × String)) : Runs :=
  { outer := stale, cur := stale }

/-- The stale names that an `outer` check of a consuming line sees: those before the stack and the
variables of the stack. The message type of a send, its interface and the output statement are
outside the stack, so they cannot mention its variables. -/
private meta def Runs.outside (runs : Runs) : Array (Name × String) :=
  runs.outer ++ runs.vars.map (·, proverRunDesc)

/-- The `ProbComp` that computes `result` after the stack `binds`: `pure result` for the empty
stack, and `(fun pat => result) <$> e` for one line. For `k ≥ 2` lines, the earlier lines bind
through `e >>= fun pat => …`. -/
private meta def bindPure (binds : Array (Term × Term)) (result : Term) : MacroM Term := do
  let some (pat, e) := binds.back? | `(pure $result)
  let mut acc ← `((fun $pat => $result) <$> $e)
  for (pat, e) in binds.pop.reverse do
    acc ← `($e >>= fun $pat => $acc)
  return acc

/-- The `ProbComp` `comp` after the stack `binds`: `e₁ >>= fun pat₁ => … => comp`. -/
private meta def bindComp (binds : Array (Term × Term)) (comp : Term) : MacroM Term := do
  let mut acc := comp
  for (pat, e) in binds.reverse do
    acc ← `($e >>= fun $pat => $acc)
  return acc

/-- The names after a `run` or `repeat` line ends the scope. The oracles and the witness of the
scope become stale, and the public names stay. -/
private meta def endScope (names : Names) (stale : Array (Name × String)) :
    Names × Array (Name × String) :=
  ((#[], names.2.filter fun n => !names.1.any (·.1 == n)), stale ++ names.1)

/-- The name that the `oracles` or the `witness` clause of an `input` or `run` line gives, with
the type that the clause gives it, if any. -/
private abbrev ClauseName := Ident × Option Term

/-- The name and the type of an optional `oracles` or `witness` clause `opt`, if the clause is
present. -/
private meta def clauseName (opt : Syntax) : Option ClauseName :=
  (optArg opt 2).map fun x => (⟨x⟩, (optArg opt[3] 1).map (⟨·⟩))

/-- The parts of an `input` line: its pattern and its `oracles` and `witness` clauses. -/
private meta def inputParts (s : Syntax) : Term × Option ClauseName × Option ClauseName :=
  (⟨s[1]⟩, clauseName s[2], clauseName s[3])

/-- Check the types of the `oracles` and `witness` clauses `clauses` of one line. A type is a term
that the macro passes to `withInputOracles`, inside the binder of the line's statement pattern and
outside the binders of its oracles and its witness. It may mention the variables of the pattern
and earlier public names. It must not mention the names of the line's oracles and witness, nor a
name of `stale`: the name of an oracle or of the witness of a scope that a `run` or `repeat` line
has ended, or a variable of a `prover runs` line (see `checkStale`). A type introduces no
names. -/
private meta def checkClauseTypes (stale : Array (Name × String))
    (clauses : List (Option ClauseName × String)) : MacroM Unit := do
  for (c, _) in clauses do
    let some (_, some T) := c | continue
    for (c', what) in clauses do
      let some (x, _) := c' | continue
      if let some occ := findIdent x.getId T then
        Macro.throwErrorAt occ s!"`{x.getId.eraseMacroScopes}` is the name that this line gives \
          {what}. A type in the line cannot mention it, because Lean elaborates the types before \
          the line binds its oracles and its witness."
    checkStale stale T

/-- `withInputOracles fun F => body`, with the types of the clauses `F` and `W` as the named
arguments `In` and `P` if the clauses give them. With a type and no `oracles` clause, the binder
is `_`. Without types and without an `oracles` clause, the result is `body` itself. -/
private meta def withClauses (F W : Option ClauseName) (body : Term) : MacroM Term := do
  let binder : Term ← match F with
    | some (F, _) => pure F
    | none => `(_)
  match F.bind (·.2), W.bind (·.2) with
  | some B, some T => `(withInputOracles (In := $B) (P := $T) fun $binder => $body)
  | some B, none => `(withInputOracles (In := $B) fun $binder => $body)
  | none, some T => `(withInputOracles (P := $T) fun $binder => $body)
  | none, none => if F.isSome then `(withInputOracles fun $binder => $body) else pure body

/-- The variables of `prover runs` lines that stay stale at the end of the lines `lines` of a block,
in the order of the lines: a `prover runs` line makes its variables stale after the line below its
stack, and a later `prover runs` line that binds a name makes it usable again for its own stack. A
send that names its message like such a variable counts too: the message is in scope only inside
the loop body, so the name is stale after the loop. The lines of the body of a `repeat` line count
too. `stale` are the variables of `prover runs` lines that are stale before `lines`. -/
private meta partial def proverRunStale (stale : Array (Name × String)) :
    List Syntax → MacroM (Array (Name × String))
  | [] => pure stale
  | s :: rest => do
    if s.getKind == ``proverRunLine then
      let (vars, _) ← patternBinders s[2]
      let kept := stale.filter fun (n, _) => !vars.contains n
      proverRunStale (kept ++ vars.map (·, proverRunDesc)) rest
    else if s.getKind == ``repeatLine then
      let inside ← proverRunStale #[] (s[s.getNumArgs - 1].getArgs.toList)
      proverRunStale (stale ++ inside) rest
    else proverRunStale stale rest

mutual

/-- Bind a statement and continue with `rest`: `fun pat => withInputOracles fun F => k`. Here `k`
is the expansion of `rest` with the oracles `F` in scope and the prover's state named `W`. The
`input` line, the part up to `←` of a `run` line and an `input` line after a loop expand to it.
If the clauses give types, they become the named arguments `In` and `P` of `withInputOracles`
(see `withClauses`).

If a later line reads the current statement (a `run` line, or a `repeat` line without `from`), the
statement is bound to a fresh name `x`, and `x` is the current statement. For a name `pat` the
expansion is `fun pat => let x := pat; …`, and for any other pattern it is
`fun x => match x with | pat => …`. A public line between the two can then reuse the name of the
pattern, for example a challenge named like the input. This does not change the statement that
the `run` or `repeat` line reads. `fresh` says that `pat` is a name the macro made, which no line
can reuse, and then no extra name is bound. -/
private meta partial def bindStatement (names : Names) (stale : Array (Name × String))
    (pat : Term) (F W : Option ClauseName) (rest : List Syntax) (fresh : Bool := false) :
    MacroM Term := do
  checkClauseTypes stale [(F, "the oracles"), (W, "the witness")]
  checkStale stale pat
  let clauses := (F, W)
  let F := F.map (·.1)
  let W := W.map (·.1)
  let mut names : Names := (names.1, names.2 ++ patternVars pat)
  let mut stale := stale
  -- A new oracle or witness may reuse the name of an old one, but not that of a `prover runs` one.
  let bound := stale.filter (·.2 == proverRunDesc)
  if let some F := F then
    checkStale bound F
    stale := stale.filter (·.1 != F.getId)
    checkFresh names F true
    names := addPrivate names F.getId "an oracle"
  if let some W := W then
    checkStale bound W
    stale := stale.filter (·.1 != W.getId)
    checkFresh names W true
    names := addPrivate names W.getId "the witness"
  let wit : Ident ← match W with
    | some w => pure w
    | none => pure (mkIdent (← Macro.addMacroScope `w))
  -- Only the first `run` or `repeat` line reads this statement: each such line ends the scope.
  let usesCur := match rest.find? readsCurrent with
    | some s => s.getKind == ``runScriptLine || (optArg s[5] 1).isNone
    | none => false
  let rebind := usesCur && !fresh
  let x : Ident := mkIdent (← Macro.addMacroScope `x)
  let cur : Term := if rebind then x else pat
  let body ← expand (Ctx.mk (F.map (#[·]) |>.getD #[]) wit names stale cur false) rest
  let body ← withClauses clauses.1 clauses.2 body
  if !rebind then `(fun $pat => $body)
  else if pat.raw.isIdent then `(fun $pat => let $x := $pat; $body)
  else `(fun $x => match $x:ident with | $pat => $body)

/-- Expand the lines of a block after its `input` line, in the state `ctx`. -/
private meta partial def expand (ctx : Ctx) : List Syntax → MacroM Term
  | [] => Macro.throwError "a protocol ends with an `output` line or a `run` line"
  | stx :: rest => do
    let { oracles, wit, names, stale, cur, extended } := ctx
    unless isMove stx || rest.any isMove do
      let (comp, M, w) ← finalComp names stale #[] (stx :: rest)
      let out ← match M with
        | some M => weakenMap M
        | none => `(OracleMap.toEmpty _)
      let fin ← `(Choreo.finish $out $comp)
      return ← match w with
        | some w => do `(Choreo.proverUpdate $(← proverFun oracles wit w (← `(pure $w))) $fin)
        | none => pure fin
    let kind := stx.getKind
    if kind == ``runScriptLine then
      expandRun ctx stx rest
    else if kind == ``repeatLine then
      expandRepeat ctx stx rest
    else if kind == ``proverRunLine then
      expandProverRuns ctx stx rest
    else if kind == ``sendOracleLine || kind == ``sendLine then
      expandSend ctx stx (Runs.empty stale) rest
    else if kind == ``proverUpdateDetLine || kind == ``proverUpdateCompLine then
      expandUpdate ctx stx (Runs.empty stale) rest
    else
    checkStale stale stx
    if kind == ``challengeLine then
      let r : Ident := ⟨stx[3]⟩
      checkFresh names r false
      let C : Term := ⟨stx[5]⟩
      let k ← expand { ctx with names := addPublic names r.getId } rest
      `(Choreo.challenge $C fun $r => $k)
    else if kind == ``checkLine then
      let φ : Term := ⟨stx[3]⟩
      let k ← expand ctx rest
      `(Choreo.check $(checkLabel stx) (decide ($φ)) $k)
    else if kind == ``queryLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let h : Ident := ⟨stx[5]⟩
      let q : Term := ⟨stx[6]⟩
      let k ← expand { ctx with names := addPublic names a.getId } rest
      `(Choreo.verifierRun (VerifierComp.query $h $q) fun $(← queryBinder stx) => $k)
    else if kind == ``queryEachLine then
      let a : Ident := ⟨stx[2]⟩
      checkFresh names a false
      let (binder, comp) ← queryEachParts names stx
      let k ← expand { ctx with names := addPublic names a.getId } rest
      `(Choreo.verifierRun $comp fun $binder => $k)
    else if kind == ``runLine then
      let (binder, x) ← runBinder stx
      let names ← match x with
        | some x => do checkFresh names x false; pure (addPublic names x.getId)
        | none => pure names
      let k ← expand { ctx with names } rest
      `(Choreo.verifierRun $(⟨stx[5]⟩) fun $binder => $k)
    else Macro.throwErrorAt stx "unexpected line"

/-- Expand a `prover sends` or `prover sends oracle` line `stx`, followed by the lines `rest`.
The stack `runs` of `prover runs` lines sits right above it. The message and the next state are
computed from the stack. Its variables are in scope in the payload, the `witness` clause and the
message name only. The message type and the interface `using I` lie outside the stack, and the macro
checks them against the stale names before the stack and its variables. -/
private meta partial def expandSend (ctx : Ctx) (stx : Syntax) (runs : Runs)
    (rest : List Syntax) : MacroM Term := do
  let { oracles, wit, names, .. } := ctx
  checkStale runs.cur stx
  let isOracle := stx.getKind == ``sendOracleLine
  let a : Ident := ⟨stx[if isOracle then 3 else 2]⟩
  let X : Term := ⟨stx[if isOracle then 5 else 4]⟩
  let e : Term := ⟨stx[if isOracle then 8 else 6]⟩
  let w' : Option Term := (optArg stx[if isOracle then 9 else 7] 2).map (⟨·⟩)
  checkFresh names a isOracle
  checkStale runs.outside X
  if isOracle then
    if let some I := optArg stx[6] 1 then checkStale runs.outside I
  let wnew : Term := w'.getD wit
  let result : Term ← if isOracle then `(($e, $wnew)) else `(⟨$e, $wnew⟩)
  let comp ← bindPure runs.binds result
  let msg ← proverFun oracles wit (Syntax.node .none `null (runs.uses ++ #[e, wnew])) comp
  let bound : Array (Name × String) :=
    runs.vars.filterMap fun v => if v == a.getId then none else some (v, proverRunDesc)
  let ctx' := { ctx with stale := runs.cur ++ bound }
  if isOracle then
    let ctx' := { ctx' with oracles := oracles.push a, extended := true }
    let k ← expand { ctx' with names := addPrivate names a.getId "an oracle" } rest
    let I : Term ← match optArg stx[6] 1 with
      | some I => pure ⟨I⟩
      | none => `(inferInstance)
    `(Choreo.sendOracle $X $I $msg fun $a => $k)
  else
    let k ← expand { ctx' with names := addPublic names a.getId } rest
    `(Choreo.send $X (P' := fun _ => _) $msg fun $a => $k)

/-- Expand a `prover updates witness` line `stx`, followed by the lines `rest`. The stack `runs` of
`prover runs` lines sits right above it. The line `:= e` sets the state to `pure e`, and the line
`← e` to the computation `e`. The variables of the stack are stale after the line. -/
private meta partial def expandUpdate (ctx : Ctx) (stx : Syntax) (runs : Runs)
    (rest : List Syntax) : MacroM Term := do
  let { oracles, wit, .. } := ctx
  let e : Term := ⟨stx[4]⟩
  checkStale runs.cur e
  let comp ← if stx.getKind == ``proverUpdateDetLine then bindPure runs.binds e
    else bindComp runs.binds e
  let step ← proverFun oracles wit (Syntax.node .none `null (runs.uses.push e)) comp
  let k ← expand { ctx with stale := runs.cur ++ runs.vars.map (·, proverRunDesc) } rest
  `(Choreo.proverUpdate $step $k)

/-- Expand an `output` line `stx` that follows the stack `runs` of `prover runs` lines and has a
`witness` clause. The new state is computed from the stack. The statement and the `oracles` clause
lie outside the stack, so they cannot mention its variables. -/
private meta partial def expandRunsOutput (ctx : Ctx) (stx : Syntax) (runs : Runs) :
    MacroM Term := do
  let { oracles, wit, .. } := ctx
  let e : Term := ⟨stx[1]⟩
  let M : Option Term := (optArg stx[2] 2).map (⟨·⟩)
  let some (w' : Term) := (optArg stx[3] 2).map (⟨·⟩) | Macro.throwErrorAt stx proverRunFollowMsg
  checkStale runs.outside e
  if let some M := M then checkStale runs.outside M
  checkStale runs.cur w'
  let out ← match M with
    | some M => weakenMap M
    | none => `(OracleMap.toEmpty _)
  let comp ← bindPure runs.binds w'
  let step ← proverFun oracles wit (Syntax.node .none `null (runs.uses.push w')) comp
  `(Choreo.proverUpdate $step (Choreo.finish $out (pure $e)))

/-- Expand a stack of `prover runs` lines, from `stx`, followed by the lines `rest`. The line right
below the stack consumes it: a `prover sends` or `prover sends oracle` line (see `expandSend`), a
`prover updates witness` line (see `expandUpdate`) or an `output` line with a `witness` clause (see
`expandRunsOutput`). The variables of the patterns become stale for the lines after that. -/
private meta partial def expandProverRuns (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let lines := stx :: rest
  let mut runs := Runs.empty ctx.stale
  for s in lines.takeWhile (·.getKind == ``proverRunLine) do
    let pat : Term := ⟨s[2]⟩
    let e : Term := ⟨s[4]⟩
    checkStale runs.cur e
    let (vars, tys) ← patternBinders pat
    for ty in tys do checkStale runs.cur ty
    for v in vars do
      if let some (_, what) := ctx.names.1.find? (·.1 == v) then
        Macro.throwErrorAt pat s!"`{v.eraseMacroScopes}` already names {what}. A value bound by \
          a `prover runs` line cannot reuse the name of an oracle or of the witness."
    runs := { runs with
      binds := runs.binds.push (pat, e)
      uses := runs.uses ++ #[pat.raw, e.raw]
      vars := vars.foldl (fun vs v => if vs.contains v then vs else vs.push v) runs.vars
      cur := runs.cur.filter fun (n, _) => !vars.contains n }
  let some next := (lines.dropWhile (·.getKind == ``proverRunLine)).head?
    | Macro.throwErrorAt stx proverRunFollowMsg
  let tail := (lines.dropWhile (·.getKind == ``proverRunLine)).tail
  let kind := next.getKind
  if kind == ``sendLine || kind == ``sendOracleLine then expandSend ctx next runs tail
  else if kind == ``proverUpdateDetLine || kind == ``proverUpdateCompLine then
    expandUpdate ctx next runs tail
  else if kind == ``outputLine then expandRunsOutput ctx next runs
  else Macro.throwErrorAt next proverRunFollowMsg

/-- The names that bind the output of a `run` or `repeat` line for the lines `rest` below it.
These are the names of the `run` line itself, or those of an `input` line right below, or a fresh
name for the statement. Returns them with the lines after the `input` line, and whether the macro
made the name of the statement. -/
private meta partial def outputNames
    (named : Option (Term × Option ClauseName × Option ClauseName)) (rest : List Syntax) :
    MacroM (Term × Option ClauseName × Option ClauseName × List Syntax × Bool) := do
  if let some (pat, F, W) := named then return (pat, F, W, rest, false)
  if let s :: rest' := rest then
    if s.getKind == ``inputLine then
      let (pat, F, W) := inputParts s
      return (pat, F, W, rest', false)
  return (mkIdent (← Macro.addMacroScope `x), none, none, rest, true)

/-- Expand a `run` line `stx`, followed by the lines `rest`. -/
private meta partial def expandRun (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let e : Term := ⟨stx[2]⟩
  let M : Option Term := (optArg stx[3] 1).map (⟨·⟩)
  checkStale ctx.stale e
  if let some M := M then checkStale ctx.stale M
  let named : Option (Term × Option ClauseName × Option ClauseName) :=
    if stx[1].getNumArgs == 0 then none
    else some (⟨stx[1][0]⟩, clauseName stx[1][1], clauseName stx[1][2])
  if let some (pat, _, _) := named then checkStale ctx.stale pat
  let s₁ ← match M with
    | some M => `(Choreo.mapBundle ($e $(ctx.cur)) $(← weakenMap M))
    | none =>
      if ctx.extended then
        Macro.throwErrorAt stx "a `run` line after an oracle message of the block needs \
          `using M`, an oracle map from the oracles in scope to the input oracles of the script"
      else `($e $(ctx.cur))
  if rest.isEmpty then
    if named.isSome then
      Macro.throwErrorAt stx "the last line of a block is its output and names nothing: write \
        `run e`"
    return s₁
  let (pat, F, W, rest, fresh) ← outputNames named rest
  let (names, stale) := endScope ctx.names ctx.stale
  `(Choreo.bind $s₁ $(← bindStatement names stale pat F W rest fresh))

/-- Expand the body of a `repeat` line. The body is a block that starts with an `input` line, or a
single `run` line, which runs its script on the round's statement. `names` and `stale` are the
names of the block around the loop. Its oracles and witness are stale, since the body has its own
scope. Returns the expansion with the `prover runs` variables that are stale at the end of the body,
including those of nested loops: the lines after the loop may not mention them either. -/
private meta partial def expandBody (names : Names) (stale : Array (Name × String)) :
    List Syntax → MacroM (Term × Array (Name × String))
  | first :: rest => do
    if first.getKind == ``inputLine then
      checkBlock first rest
      let (pat, F, W) := inputParts first
      return (← bindStatement names stale pat F W rest, ← proverRunStale #[] rest)
    else if rest.isEmpty && isBareRun first then
      let x ← Macro.addMacroScope `x
      return (← bindStatement names stale (mkIdent x) none none [first] true, #[])
    else Macro.throwErrorAt first "the body of a `repeat` line is a single `run` line or a block \
      that starts with an `input` line"
  | [] => Macro.throwError "the body of a `repeat` line is empty"

/-- Expand a `repeat` line `stx`, followed by the lines `rest`. -/
private meta partial def expandRepeat (ctx : Ctx) (stx : Syntax) (rest : List Syntax) :
    MacroM Term := do
  let downward := stx[1].getNumArgs != 0
  let i : Ident := ⟨stx[2]⟩
  let n : Term := ⟨stx[4]⟩
  let x₀ : Term := (optArg stx[5] 1).map (⟨·⟩) |>.getD ctx.cur
  let T : Term := ⟨stx[8]⟩
  let B : Option Term := (optArg stx[9] 2).map (⟨·⟩)
  let W : Option Term := (optArg stx[10] 2).map (⟨·⟩)
  let p : Option Term := (optArg stx[11] 2).map (⟨·⟩)
  let body := stx[stx.getNumArgs - 1].getArgs.toList
  for part in [some n.raw, optArg stx[5] 1, some T.raw] ++ [B, W, p].map (·.map (·.raw)) do
    if let some part := part then checkStale ctx.stale part
  if ctx.extended then
    Macro.throwErrorAt stx "a `repeat` line cannot follow an oracle message of the block: end \
      the block with an `output` line and `run` it"
  let family (t : Option Term) : MacroM Term := match t with
    | some t => `(fun ($i : ℕ) => $t)
    | none => `(Function.const ℕ _)
  let (names, stale) := endScope ctx.names ctx.stale
  let (bodyTerm, bound) ← expandBody names stale body
  if rest.isEmpty then
    Macro.throwErrorAt stx "a protocol ends with an `output` line or a `run` line, not with a \
      `repeat` line"
  let (pat, F, W', rest, fresh) ← outputNames none rest
  let tail ← bindStatement names (stale ++ bound) pat F W' rest fresh
  if downward then
    `(Choreo.repeatDown (T := fun ($i : ℕ) => $T) (B := $(← family B)) (W := $(← family W))
        (p := $(← family p)) $n (fun ($i : Fin $n) => $bodyTerm) $tail $x₀)
  else
    `(Choreo.repeatUp (T := fun ($i : ℕ) => $T) (B := $(← family B)) (W := $(← family W))
        (p := $(← family p)) $n (fun ($i : Fin $n) => $bodyTerm) $tail $x₀)

/-- Check the order of the lines of a block. An `input` line comes first, and an `output` line or
a `run` line comes last. An `output` line appears nowhere else. A `prover runs` line is followed by
another `prover runs` line, a `prover sends` line, a `prover updates witness` line or an `output`
line with a `witness` clause. An `input` line appears elsewhere
only right after a `repeat` line or a `run` line that names nothing. The error points at the
first misplaced line. -/
private meta partial def checkBlock (first : Syntax) (rest : List Syntax) : MacroM Unit := do
  unless first.getKind == ``inputLine do
    Macro.throwErrorAt first "a protocol starts with an `input` line"
  let mut prev := first
  for s in rest do
    if prev.getKind == ``proverRunLine then
      unless [``proverRunLine, ``sendLine, ``sendOracleLine, ``proverUpdateDetLine,
          ``proverUpdateCompLine].contains s.getKind ||
          (s.getKind == ``outputLine && (optArg s[3] 2).isSome) do
        Macro.throwErrorAt prev proverRunFollowMsg
    if s.getKind == ``inputLine then
      unless prev.getKind == ``repeatLine || isBareRun prev do
        Macro.throwErrorAt s "an `input` line is the first line of a block, or follows a \
          `repeat` line or a `run` line that names nothing"
    if prev.getKind == ``outputLine then
      Macro.throwErrorAt prev "`output` must be the last line"
    prev := s
  if prev.getKind == ``proverRunLine then
    Macro.throwErrorAt prev proverRunFollowMsg
  unless prev.getKind == ``outputLine || prev.getKind == ``runScriptLine do
    Macro.throwErrorAt prev "a protocol ends with an `output` line or a `run` line"

end

macro_rules
  | `(prover_protocol $lines*) => do
    match lines.toList.map (·.raw) with
    | first :: rest =>
      checkBlock first rest
      let (pat, F, W) := inputParts first
      bindStatement (#[], #[]) #[] pat F W rest
    | [] => Macro.throwError "a protocol has at least an `input` and an `output` line"

end ProverNotation

end Choreo

end Interactive
