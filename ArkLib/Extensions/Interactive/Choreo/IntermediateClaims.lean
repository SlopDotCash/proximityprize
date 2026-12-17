/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib
  #1846 at 740364d46e7fc52fde8948013abc6fa24f385795
-/
module

public import ArkLib.Interactive.Choreo.Completeness

/-! # Intermediate claims and completeness at one input -/

@[expose] public section

namespace Interactive.Choreo

open Interaction
open PFunctor FreeM Interaction.TwoParty.Lens OracleComp

namespace Public

/-- **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript
`tr`, the claimed statement and output oracle data are those of `(s x.1).eval x.2 tr`, whether or
not the checks hold. -/
theorem oracleAccepts_claim {In Out : OracleBundle} {StmtIn StmtOut : Type}
    {p : OracleProtocolSpec} (s : StmtIn → Public .oracle (.base In) Out StmtOut p)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) :
    (oracleAccepts s).claim x tr = (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) :=
  Prod.ext
    (congrArg Prod.snd ((s x.1).eval_compile tr (OracleMap.fst In _) (OracleMap.snd In _)
      (x.2, viewMessages p tr) rfl))
    ((s x.1).outputMap_f tr (OracleMap.fst In _) (OracleMap.snd In _) (x.2, viewMessages p tr) rfl)

end Public

/-- **The claim of `oracleAccepts s` is the output of `eval`.** On input `x` and a full transcript
`tr`, the claimed statement and output oracle data are those of `(s x.1).eval x.2 tr`, whether or
not the checks hold. -/
theorem oracleAccepts_claim
    {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
    (s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p)
    (x : StmtIn × In.Data) (tr : OracleTranscript p) :
    (oracleAccepts s).claim x tr = (((s x.1).eval x.2 tr).2.1, ((s x.1).eval x.2 tr).2.2) := by
  rw [← eval_toPublic]
  exact Public.oracleAccepts_claim (fun stmt => (s stmt).toPublic) x tr

namespace PerfectlyComplete

variable {m : Mode} {In Mid Out : OracleBundle} {StmtIn P Q R StmtMid StmtOut : Type}

/-- **Perfect completeness of `bind` at one input.** Suppose `s₁` is perfectly complete from
`relIn` to `relMid` and the input `((x, o), u)` lies in `relIn`. If every joint run of `s₂` on an
input in `relMid` accepts and lands in `relOut`, then so does every joint run of `s₁ x` followed by
`s₂` on the oracle data `o` and the witness `u`. This is `bind` with the second hypothesis stated
for each input in turn, which suits proofs that follow one honest run stage by stage. -/
theorem bind_at {p₁ p₂ : m.Tree} {s₁ : StmtIn → Choreo m (.base In) Mid P Q StmtMid p₁}
    {relIn : Set ((StmtIn × In.Data) × P)} {relMid : Set ((StmtMid × Mid.Data) × Q)}
    (h₁ : PerfectlyComplete s₁ relIn relMid) {x : StmtIn} {o : In.Data} {u : P}
    (hx : ((x, o), u) ∈ relIn) {s₂ : StmtMid → Choreo m (.base Mid) Out Q R StmtOut p₂}
    {relOut : Set ((StmtOut × Out.Data) × R)}
    (h₂ : ∀ y d v, ((y, d), v) ∈ relMid → ∀ obs ∈ support (jointRun s₂ y d v),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut) :
    ∀ obs ∈ support (((s₁ x).bind s₂).jointRunAux u o true),
      obs.2.2 = some obs.2.1.1 ∧ obs.2.1 ∈ relOut :=
  bind h₁ (fun z => h₂ z.1 z.2) (x, o) u hx

end PerfectlyComplete

end Interactive.Choreo
