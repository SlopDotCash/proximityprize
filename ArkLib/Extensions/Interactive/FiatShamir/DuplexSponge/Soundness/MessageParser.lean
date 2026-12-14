/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù

Adapted from mmaker/arklib-public at 9390c44e0f9fc210dd938c97c7a0beebab1a09ef.
-/
module

public import ArkLib.Extensions.Interactive.FiatShamir.DuplexSponge.Codec

/-!
# Checked parsing of duplex-sponge prover messages

The recovery procedure only assumes a parser can recover an honest encoding. Re-encoding
each proposed message allows rejection of malformed vectors even if the raw parser would
accept them.
-/

@[expose] public section

namespace Interactive.DuplexSponge

open Interaction PFunctor FreeM Interaction.TwoParty.Lens

namespace Codec

/-- A concrete parser for encoded prover messages. Only the round-trip law is needed:
the recovery procedure separately checks each successful parse by re-encoding it. -/
class MessageParser {protocol : ProtocolSpec} {U : Type} (codec : Codec protocol U) where
  /-- Recover a prover message from its fixed-length encoding, or reject malformed input. -/
  parse : (node : MessageNode protocol) → Vector U (codec.messageSize node) →
    Option (Move plainRoles (node.val.position protocol))
  /-- Parsing a message's own encoding recovers that message. -/
  parse_encode : ∀ node message, parse node (codec.encode node message) = some message

/-- Restrict the message parser to the selected protocol subtree. -/
@[instance_reducible]
def MessageParser.child {U : Type} {a : PlainPos} {next : PlainPoly.B a → ProtocolSpec}
    {codec : Codec (.liftBind a next) U} (parser : MessageParser codec)
    (branch : PlainPoly.B a) : MessageParser (codec.child branch) where
  parse node := parser.parse ⟨.inr ⟨branch, node.val⟩, node.property⟩
  parse_encode node := parser.parse_encode ⟨.inr ⟨branch, node.val⟩, node.property⟩

namespace MessageParser

variable {protocol : ProtocolSpec} {U : Type} [DecidableEq U] {codec : Codec protocol U}

/-- Check a candidate parse by comparing its encoding with the supplied vector. -/
def checked (parser : MessageParser codec) (node : MessageNode protocol)
    (units : Vector U (codec.messageSize node)) :
    Option (Move plainRoles (node.val.position protocol)) :=
  match parser.parse node units with
  | none => none
  | some message => if codec.encode node message = units then some message else none

/-- Checked parsing succeeds precisely on the original encoding of its result. -/
theorem checked_eq_some_iff (parser : MessageParser codec) (node : MessageNode protocol)
    (units : Vector U (codec.messageSize node))
    (message : Move plainRoles (node.val.position protocol)) :
    parser.checked node units = some message ↔ codec.encode node message = units := by
  constructor
  · cases h : parser.parse node units with
    | none => simp [checked, h]
    | some candidate =>
      simp only [checked, h]
      split
      · intro h
        cases Option.some.inj h
        assumption
      · simp
  · rintro rfl
    simp [checked, parser.parse_encode]

end MessageParser

end Codec

end Interactive.DuplexSponge

#print axioms Interactive.DuplexSponge.Codec.MessageParser.checked_eq_some_iff
