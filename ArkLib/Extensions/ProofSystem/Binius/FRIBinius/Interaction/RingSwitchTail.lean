/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Interactive.Oracle.Reduction
public import ArkLib.Extensions.ProofSystem.Binius.Interaction.Schedule
public import ArkLib.ProofSystem.RingSwitching.Packing.ProductSumcheck

/-!
# Interactive product-sumcheck tail for ring switching

The prover sends one degree-two polynomial per variable and then the packed evaluation.
The verifier reads these messages by their default whole-value oracle query. It runs the
same sumcheck equations and forwards the original commitment oracle bundle.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.ProductSumcheck.Interaction

open Interactive OracleComp OracleSpec Polynomial MvPolynomial
open Sumcheck.Structured (Multiplier)
open _root_.Interaction.TwoParty.Lens PFunctor

/-- The scalar rounds followed by the packed-evaluation message. -/
@[reducible] def protocol (C : Type) [CommRing C] : ℕ → OracleProtocolSpec
  | 0 => .oracle C OracleInterface.instDefault .done
  | k + 1 => .oracle C⦃≤ 2⦄[X] OracleInterface.instDefault (.challenge C (protocol C k))

private theorem loop_append_terminal_eq (C : Type) [CommRing C] :
    ∀ k, (Legacy.oracleProtocol (loopSpec C k)).append
      (fun _ => Legacy.oracleProtocol (Terminal.pSpec C)) = protocol C k
  | 0 => rfl
  | k + 1 => by
    have hloop : Legacy.oracleProtocol (loopSpec C (k + 1)) =
        (Legacy.oracleProtocol (Round.pSpec C)).append
          (fun _ => Legacy.oracleProtocol (loopSpec C k)) :=
      Binius.Interaction.oracleProtocol_append (Round.pSpec C) (loopSpec C k)
    rw [hloop]
    change OracleProtocolSpec.oracle C⦃≤ 2⦄[X] OracleInterface.instDefault
      (.challenge C ((Legacy.oracleProtocol (loopSpec C k)).append
        (fun _ => Legacy.oracleProtocol (Terminal.pSpec C)))) = _
    rw [loop_append_terminal_eq C k]

/-- The native tree retains the order and query interfaces of the indexed schedule. -/
theorem protocol_eq (C : Type) [CommRing C] (k : ℕ) :
    protocol C k = Legacy.oracleProtocol (ProductSumcheck.pSpec C k) :=
  ((Binius.Interaction.oracleProtocol_append (loopSpec C k) (Terminal.pSpec C)).trans
    (loop_append_terminal_eq C k)).symm

variable {P C Context : Type} [CommRing P] [CommRing C] [Algebra P C] {m : ℕ}
  (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)

/-- The commitment oracle bundle remains unchanged throughout the tail. -/
abbrev bundle := OracleBundle.ofIndexed pc.OStmt pc.Oᵢ

/-- The challenge-algebra evaluation on the same public context. -/
abbrev Evaluation (Context C : Type) (m : ℕ) := Context × ((Fin m → C) × C)

/-- Send the product-sumcheck polynomials and final evaluation from the current prefix. -/
def proveFrom (data : (bundle pc).Data) (p : P⦃≤ 1⦄[X Fin m]) :
    (k i : ℕ) → (h : i + k = m) → Statement Context C (⟨i, by omega⟩ : Fin (m + 1)) →
      Focal oracleRoles (OracleComp unifSpec) (protocol C k)
        (fun _ => (Evaluation Context C m × (bundle pc).Data) × P⦃≤ 1⦄[X Fin m])
  | 0, i, h, stmt =>
    have hlast : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
      change i = m
      omega)
    let s : Statement Context C (Fin.last m) := hlast ▸ stmt
    let v : C := aeval s.challenges p.val
    pure ⟨v, pure ((Terminal.nextStatement s v, data), p)⟩
  | k + 1, i, _, stmt =>
    let j : Fin m := ⟨i, by omega⟩
    let g := Round.honestMessage multiplier j stmt p
    pure ⟨g, pure fun c => proveFrom data p k (i + 1) (by omega)
      (Round.nextStatement j stmt g c)⟩
termination_by structural k _ _ _ => k

/-- The honest prover preserves the witness and its commitment throughout the tail. -/
def prover : Interactive.OracleProver (protocol C m) (Statement Context C (0 : Fin (m + 1)))
    (bundle pc) P⦃≤ 1⦄[X Fin m] (Evaluation Context C m) (bundle pc) P⦃≤ 1⦄[X Fin m] :=
  fun stmt data p => proveFrom multiplier pc data p m 0 (Nat.zero_add m) stmt

open scoped Classical in
/-- Run the sumcheck and terminal checks in order, querying only the transmitted messages. -/
def verifyMessages :
    (k i : ℕ) → (h : i + k = m) → Statement Context C (⟨i, by omega⟩ : Fin (m + 1)) →
      (view : ViewTranscript (protocol C k)) →
      OptionT (OracleComp (oracleMessageSpec _ view.path)) (Evaluation Context C m)
  | 0, i, h, stmt, view => OptionT.mk do
    have hlast : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
      change i = m
      omega)
    let s : Statement Context C (Fin.last m) := hlast ▸ stmt
    let v : C ← liftM ((oracleMessageSpec _ view.path).query (.inl ()))
    pure (if Terminal.check multiplier s v then some (Terminal.nextStatement s v) else none)
  | k + 1, i, _, stmt, view => OptionT.mk do
    let j : Fin m := ⟨i, by omega⟩
    let g : C⦃≤ 2⦄[X] ← liftM ((oracleMessageSpec _ view.path).query (.inl ()))
    if Round.check j stmt g then
      simulateQ (OracleMap.snd _ _).impl
        (verifyMessages k (i + 1) (by omega)
          (Round.nextStatement j stmt g view.2.1) view.2.2).run
    else pure none
termination_by structural k _ _ _ _ => k

/-- The verifier carries the input commitment forward without querying it. -/
def verifier : Interactive.OracleVerifier (protocol C m)
    (Statement Context C (0 : Fin (m + 1))) (Evaluation Context C m) (bundle pc) (bundle pc) where
  verify stmt view := OptionT.mk (simulateQ (pathLift (bundle pc) view.path)
    (verifyMessages multiplier m 0 (Nat.zero_add m) stmt view).run)
  outputMap _ _ := OracleMap.fst _ _

open scoped Classical in
/-- The equations of the tail on a supplied transcript, with failure at the first bad check. -/
def verifyTranscript :
    (k i : ℕ) → (h : i + k = m) → Statement Context C (⟨i, by omega⟩ : Fin (m + 1)) →
      OracleTranscript (protocol C k) → Option (Evaluation Context C m)
  | 0, i, h, stmt, tr =>
    have hlast : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by
      change i = m
      omega)
    let s : Statement Context C (Fin.last m) := hlast ▸ stmt
    if Terminal.check multiplier s tr.1 then some (Terminal.nextStatement s tr.1) else none
  | k + 1, i, _, stmt, tr =>
    let j : Fin m := ⟨i, by omega⟩
    if Round.check j stmt tr.1 then
      verifyTranscript k (i + 1) (by omega) (Round.nextStatement j stmt tr.1 tr.2.1) tr.2.2
    else none
termination_by structural k _ _ _ _ => k

open scoped Classical in
/-- Answering the native verifier's queries gives exactly the checked transcript fold. -/
theorem verifyMessages_run :
    ∀ (k i : ℕ) (h : i + k = m) (stmt : Statement Context C (⟨i, by omega⟩ : Fin (m + 1)))
      (tr : OracleTranscript (protocol C k)),
      simulateQ (viewMessageImpl (protocol C k) tr)
        (verifyMessages multiplier k i h stmt (toView _ tr)).run =
      verifyTranscript multiplier k i h stmt tr
  | 0, i, h, stmt, tr => by
    rw [verifyMessages, verifyTranscript]
    simp only [OptionT.run_mk, simulateQ_bind, simulateQ_spec_query]
    rfl
  | k + 1, i, h, stmt, tr => by
    obtain ⟨g, c, tr⟩ := tr
    rw [verifyMessages, verifyTranscript]
    simp only [OptionT.run_mk, simulateQ_bind]
    let msg := OracleBundle.of C⦃≤ 2⦄[X] OracleInterface.instDefault
    let tail := oracleMessageBundle (protocol C k) (toView _ tr).path
    let j : Fin m := ⟨i, by omega⟩
    have h' : i + 1 + k = m := by omega
    change simulateQ ((msg.sum tail).answer (g, viewMessages _ tr))
      (if Round.check j stmt g then
        simulateQ (OracleMap.snd msg tail).impl
          (verifyMessages multiplier k (i + 1) h' (Round.nextStatement j stmt g c)
            (toView _ tr)).run
      else pure none) = if Round.check j stmt g then
        verifyTranscript multiplier k (i + 1) h' (Round.nextStatement j stmt g c) tr
      else none
    by_cases hg : Round.check j stmt g
    · rw [ite_eq_left hg, ite_eq_left hg, OracleMap.simulate_eq]
      exact verifyMessages_run k (i + 1) h' _ _
    · rw [ite_eq_right hg, ite_eq_right hg, simulateQ_pure]
      rfl

omit [Algebra P C] in
/-- With the transcript's messages supplied, the native verifier performs the same checks. -/
theorem verifier_verifyWith (stmt : Statement Context C (0 : Fin (m + 1)))
    (data : (bundle pc).Data) (tr : OracleTranscript (protocol C m)) :
    (verifier multiplier pc).verifyWith stmt (toView _ tr) (data, viewMessages _ tr) =
      verifyTranscript multiplier m 0 (Nat.zero_add m) stmt tr := by
  change simulateQ ((pathBundle (bundle pc) (protocol C m) (toView _ tr).path).answer
          (data, viewMessages _ tr))
      (simulateQ (pathLift (bundle pc) (toView _ tr).path)
        (verifyMessages multiplier m 0 (Nat.zero_add m) stmt (toView _ tr)).run) = _
  rw [simulateQ_pathLift]
  exact verifyMessages_run multiplier m 0 (Nat.zero_add m) stmt tr

/-- The native Interactive product-sumcheck tail. -/
def reduction : Interactive.OracleReduction (protocol C m)
    (Statement Context C (0 : Fin (m + 1))) (bundle pc) P⦃≤ 1⦄[X Fin m]
    (Evaluation Context C m) (bundle pc) P⦃≤ 1⦄[X Fin m] where
  prover := prover multiplier pc
  verifier := verifier multiplier pc

end RingSwitching.Packing.ProductSumcheck.Interaction
