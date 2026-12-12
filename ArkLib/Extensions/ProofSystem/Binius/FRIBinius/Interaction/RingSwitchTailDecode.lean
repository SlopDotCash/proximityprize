/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitchTail
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.AppendAgreement

/-!
# Transcript decoding for the Interactive ring-switching sumcheck

The indexed transcript records the same scalar-round messages and final evaluation as the
native transcript.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.ProductSumcheck.Interaction

open Interactive Interactive.Legacy OracleSpec Polynomial _root_.ProtocolSpec
open _root_.Interaction.TwoParty.Lens PFunctor

private abbrev join {p q : OracleProtocolSpec} (a : OracleTranscript p) (b : OracleTranscript q) :=
  Generic.Transcript.append p (fun _ => q) a b

private theorem join_heq {p p' q q' : OracleProtocolSpec} (ep : p = p') (eq : q = q')
    {a : OracleTranscript p} {a' : OracleTranscript p'} {b : OracleTranscript q}
    {b' : OracleTranscript q'} (ha : HEq a a') (hb : HEq b b') :
    HEq (join a b) (join a' b') := by
  subst p' q'
  cases eq_of_heq ha
  cases eq_of_heq hb
  rfl

private theorem pair_heq {X Y Z : Type} (x : X) {y : Y} {z : Z} (h : HEq y z) :
    HEq (⟨x, y⟩ : (_ : X) × Y) (⟨x, z⟩ : (_ : X) × Z) := by
  have ht : Y = Z := type_eq_of_heq h
  subst Z
  cases eq_of_heq h
  rfl

private theorem encodeAppend {a b : ℕ} (A : _root_.ProtocolSpec a) (B : _root_.ProtocolSpec b)
    [∀ i, OracleInterface (A.Message i)] [∀ i, OracleInterface (B.Message i)]
    (x : A.FullTranscript) (y : B.FullTranscript) :
    HEq ((oracleTranscriptEquiv (A ++ₚ B)).symm (x ++ₜ y))
      (join ((oracleTranscriptEquiv A).symm x) ((oracleTranscriptEquiv B).symm y)) := by
  let left := (oracleTranscriptEquiv A).symm x
  let right := (oracleTranscriptEquiv B).symm y
  let t := join left right
  let orig := cast (congrArg OracleTranscript (Binius.Interaction.oracleProtocol_append A B).symm) t
  have h : HEq orig t := cast_heq _ _
  have hd := Binius.Interaction.oracleDecode_append A B left right orig h
  change oracleDecode (A ++ₚ B) orig =
    (oracleTranscriptEquiv A ((oracleTranscriptEquiv A).symm x)) ++ₜ
      (oracleTranscriptEquiv B ((oracleTranscriptEquiv B).symm y)) at hd
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hd
  rw [← hd, Equiv.symm_apply_apply]
  exact h

variable {C : Type} [CommRing C]

private abbrev roundTree (C : Type) [CommRing C] : OracleProtocolSpec :=
  .oracle C⦃≤ 2⦄[X] OracleInterface.instDefault (.challenge C .done)

private def loopTree (C : Type) [CommRing C] : ℕ → OracleProtocolSpec
  | 0 => .done
  | k + 1 => .oracle C⦃≤ 2⦄[X] OracleInterface.instDefault (.challenge C (loopTree C k))

private theorem loopTree_eq : ∀ k, Legacy.oracleProtocol (loopSpec C k) = loopTree C k
  | 0 => rfl
  | k + 1 => by
    have h := Binius.Interaction.oracleProtocol_append (Round.pSpec C) (loopSpec C k)
    change Legacy.oracleProtocol (loopSpec C (k + 1)) =
      (roundTree C).append (fun _ => Legacy.oracleProtocol (loopSpec C k)) at h
    rw [h, loopTree_eq k]
    rfl

/-- Read the scalar-round transcript in its original indexed format. -/
def loopTranscript : (k : ℕ) → OracleTranscript (protocol C k) →
    (loopSpec C k).FullTranscript
  | 0, _ => fun j => j.elim0
  | k + 1, ⟨g, c, tr⟩ => FullTranscript.mk2 g c ++ₜ loopTranscript k tr

/-- Read the final packed value following the scalar rounds. -/
def terminalValue : (k : ℕ) → OracleTranscript (protocol C k) → C
  | 0, ⟨v, _⟩ => v
  | k + 1, ⟨_, _, tr⟩ => terminalValue k tr

/-- Record the same messages and challenges in the previous transcript format. -/
def indexedTranscript (k : ℕ) (tr : OracleTranscript (protocol C k)) :
    (ProductSumcheck.pSpec C k).FullTranscript :=
  loopTranscript k tr ++ₜ Terminal.transcript (terminalValue k tr)

private def loopNative : (k : ℕ) → OracleTranscript (protocol C k) →
    OracleTranscript (loopTree C k)
  | 0, _ => ⟨⟩
  | k + 1, ⟨g, c, tr⟩ => ⟨g, c, loopNative k tr⟩

private abbrev oneRound (g : C⦃≤ 2⦄[X]) (c : C) : OracleTranscript (roundTree C) :=
  ⟨g, c, ⟨⟩⟩

private theorem encodeRound (g : C⦃≤ 2⦄[X]) (c : C) :
    (oracleTranscriptEquiv (Round.pSpec C)).symm (FullTranscript.mk2 g c) = oneRound g c := by
  rfl

private theorem encodeLoop : ∀ (k : ℕ) (tr : OracleTranscript (protocol C k)),
    HEq ((oracleTranscriptEquiv (loopSpec C k)).symm (loopTranscript k tr)) (loopNative k tr)
  | 0, _ => HEq.rfl
  | k + 1, ⟨g, c, tr⟩ => by
    have h := encodeAppend (Round.pSpec C) (loopSpec C k)
      (FullTranscript.mk2 g c) (loopTranscript k tr)
    exact h.trans (join_heq rfl (loopTree_eq k) (heq_of_eq (encodeRound g c)) (encodeLoop k tr))

private abbrev lastTree (C : Type) : OracleProtocolSpec :=
  .oracle C OracleInterface.instDefault .done

private abbrev lastNative (x : C) : OracleTranscript (lastTree C) := ⟨x, ⟨⟩⟩

omit [CommRing C] in
private theorem encodeTerminal (x : C) :
    (oracleTranscriptEquiv (Terminal.pSpec C)).symm (Terminal.transcript x) = lastNative x := by
  rfl

private theorem joinLoopTerminal : ∀ (k : ℕ) (tr : OracleTranscript (protocol C k)),
    HEq (join (loopNative k tr) (lastNative (terminalValue k tr))) tr
  | 0, ⟨_, ⟨⟩⟩ => HEq.rfl
  | k + 1, ⟨g, c, tr⟩ => pair_heq g (pair_heq c (joinLoopTerminal k tr))

private theorem encodeIndexed (k : ℕ) (tr : OracleTranscript (protocol C k)) :
    HEq ((oracleTranscriptEquiv (ProductSumcheck.pSpec C k)).symm (indexedTranscript k tr)) tr := by
  have h := encodeAppend (loopSpec C k) (Terminal.pSpec C) (loopTranscript k tr)
    (Terminal.transcript (terminalValue k tr))
  exact h.trans ((join_heq (loopTree_eq k) rfl (encodeLoop k tr)
    (heq_of_eq (encodeTerminal (terminalValue k tr)))).trans (joinLoopTerminal k tr))

/-- The transcript cast and legacy decoder recover the native payloads in order. -/
theorem oracleDecode_indexedTranscript (k : ℕ) (tr : OracleTranscript (protocol C k)) :
    Legacy.oracleDecode (ProductSumcheck.pSpec C k)
      (cast (congrArg OracleTranscript (protocol_eq C k)) tr) = indexedTranscript k tr := by
  apply (oracleTranscriptEquiv (ProductSumcheck.pSpec C k)).symm.injective
  rw [Equiv.symm_apply_apply]
  exact eq_of_heq ((cast_heq _ tr).trans (encodeIndexed k tr).symm)

end RingSwitching.Packing.ProductSumcheck.Interaction
