/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors

Adapted from chung-thai-nguyen/ArkLib at 224382a58b470fe6016045b26396e6502615956c.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.FRIBinius.Interaction.RingSwitchTailDecode
public import ArkLib.Interactive.Security.Agreement

/-!
# Legacy agreement for native ring-switching sumcheck

The indexed legacy verifier provides a reference for the native Interactive tail.
-/

@[expose] public section

noncomputable section

namespace RingSwitching.Packing.ProductSumcheck.Interaction

open Interactive OracleComp OracleSpec Polynomial MvPolynomial
open Sumcheck.Structured (Multiplier)
open _root_.Interaction.TwoParty.Lens PFunctor

variable {P C Context : Type} [CommRing P] [CommRing C] [Algebra P C] {m : ℕ}
  (multiplier : Multiplier Context C m) (pc : PackedCommitment P m)

section LegacyComparison

open _root_.ProtocolSpec

private def advance : ℕ → ℕ → ℕ
  | 0, i => i
  | k + 1, i => advance k (i + 1)

private theorem advance_eq : ∀ k i, advance k i = i + k
  | 0, _ => rfl
  | k + 1, i => by
    rw [advance, advance_eq]
    omega

private def indexedRoundVerifier (k : ℕ) (index : ℕ → ℕ)
    (hbound : ∀ j ≤ k, index j ≤ m) (hstep : ∀ j < k, index (j + 1) = index j + 1)
    (j : Fin k) :
    _root_.Verifier emptySpec0
      (Statement Context C
        (⟨index j.castSucc, Nat.lt_succ_iff.mpr (hbound j (Nat.le_of_lt j.isLt))⟩ :
          Fin (m + 1)) × (bundle pc).Data)
      (Statement Context C
        (⟨index j.succ, Nat.lt_succ_iff.mpr (hbound (j + 1) j.isLt)⟩ : Fin (m + 1)) ×
          (bundle pc).Data)
      (Round.pSpec C) :=
  let j' : Fin m := ⟨index j, by
    have h := hbound (j + 1) j.isLt
    rw [hstep j j.isLt] at h
    omega⟩
  have he : j'.succ = (⟨index j.succ, Nat.lt_succ_iff.mpr (hbound (j + 1) j.isLt)⟩ :
      Fin (m + 1)) := Fin.ext (hstep j j.isLt).symm
  he ▸ (Round.verifier (C := C) (Context := Context) pc j').toVerifier

private def indexedLoopVerifierUsing (k : ℕ) (index : ℕ → ℕ)
    (hbound : ∀ j ≤ k, index j ≤ m) (hstep : ∀ j < k, index (j + 1) = index j + 1) :=
  _root_.Verifier.seqCompose
    (fun j : Fin (k + 1) => Statement Context C
      (⟨index j, Nat.lt_succ_iff.mpr (hbound j (Nat.lt_succ_iff.mp j.isLt))⟩ : Fin (m + 1)) ×
        (bundle pc).Data)
    (indexedRoundVerifier (Context := Context) (C := C) pc k index hbound hstep)

private abbrev indexedLoopVerifier (k i : ℕ) (h : i + k = m) :=
  indexedLoopVerifierUsing (Context := Context) (C := C) pc k (fun j => advance j i)
    (fun j hj => by rw [advance_eq]; omega) (fun j _ => by rw [advance_eq, advance_eq]; omega)

omit [Algebra P C] in
private theorem indexedLoopVerifierUsing_id (index : ℕ → ℕ) (he : index = id)
    (hbound : ∀ j ≤ m, index j ≤ m) (hstep : ∀ j < m, index (j + 1) = index j + 1)
    (stmt : Statement Context C (0 : Fin (m + 1))) (data : (bundle pc).Data)
    (tr : (loopSpec C m).FullTranscript) (v : C) :
    let hIn : (0 : Fin (m + 1)) = ⟨index 0, Nat.lt_succ_iff.mpr (hbound 0 (by omega))⟩ :=
      Fin.ext (congrFun he 0).symm
    let hOut : (⟨index m, Nat.lt_succ_iff.mpr (hbound m le_rfl)⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (congrFun he m)
    (do
      let V := indexedLoopVerifierUsing (Context := Context) (C := C) pc m index hbound hstep
      let out ← V.run (hIn ▸ stmt, data) tr
      (Terminal.verifier multiplier pc).toVerifier.run (hOut ▸ out.1, out.2)
        (Terminal.transcript v)) =
    (do
      let out ← (loopVerifier (Context := Context) (C := C) pc).toVerifier.run (stmt, data) tr
      (Terminal.verifier multiplier pc).toVerifier.run out (Terminal.transcript v)) := by
  subst index
  rw [loopVerifier_toVerifier]
  rfl

omit [Algebra P C] in
open scoped Classical in
private theorem indexedLoop_run :
    ∀ (k i : ℕ) (h : i + k = m) (stmt : Statement Context C (⟨i, by omega⟩ : Fin (m + 1)))
      (data : (bundle pc).Data) (tr : OracleTranscript (protocol C k)),
      let endIdx : Fin (m + 1) := ⟨advance k i, by rw [advance_eq]; omega⟩
      let hend : endIdx = Fin.last m := Fin.ext ((advance_eq k i).trans h)
      (do
        let out ← (indexedLoopVerifier (Context := Context) (C := C) pc k i h).run (stmt, data)
          (loopTranscript k tr)
        (Terminal.verifier multiplier pc).toVerifier.run (hend ▸ out.1, out.2)
          (Terminal.transcript (terminalValue k tr))) =
      (OptionT.mk (pure ((verifyTranscript multiplier k i h stmt tr).map (·, data))) :
        OptionT (OracleComp emptySpec0) _)
  | 0, i, h, stmt, data, tr => by
    obtain ⟨v, u⟩ := tr
    have hi : i = m := h
    subst i
    dsimp only
    erw [pure_bind]
    refine (Terminal.verifier_verify multiplier pc stmt data
      (Terminal.transcript v)).trans ?_
    rw [verifyTranscript]
    by_cases hv : Terminal.check multiplier stmt v <;>
      simp [Terminal.transcript, FullTranscript.messages, hv] <;> rfl
  | k + 1, i, h, stmt, data, tr => by
    obtain ⟨g, c, tr⟩ := tr
    change C⦃≤ 2⦄[X] at g
    change C at c
    change OracleTranscript (protocol C k) at tr
    dsimp only
    rw [indexedLoopVerifier, indexedLoopVerifierUsing, _root_.Verifier.seqCompose_succ]
    erw [_root_.Verifier.append_run]
    simp only [bind_assoc]
    have hf : (FullTranscript.mk2 (pSpec := Round.pSpec C) g c ++ₜ
        loopTranscript k tr).fst = FullTranscript.mk2 g c :=
      FullTranscript.append_fst _ _
    have hs : (FullTranscript.mk2 (pSpec := Round.pSpec C) g c ++ₜ
        loopTranscript k tr).snd = loopTranscript k tr :=
      FullTranscript.append_snd _ _
    erw [hf, hs]
    have hround :
        (Round.verifier pc (⟨i, by omega⟩ : Fin m)).toVerifier.run (stmt, data)
          (FullTranscript.mk2 g c) =
        if Round.check (⟨i, by omega⟩ : Fin m) stmt g then
          pure (Round.nextStatement ⟨i, by omega⟩ stmt g c, data) else failure := by
      simpa only [_root_.Verifier.run, FullTranscript.mk2, FullTranscript.messages,
        FullTranscript.challenges] using
        (Round.verifier_verify pc (⟨i, by omega⟩ : Fin m) stmt data
          (FullTranscript.mk2 g c))
    erw [hround]
    have h' : i + 1 + k = m := by omega
    rw [verifyTranscript]
    by_cases hg : Round.check (⟨i, by omega⟩ : Fin m) stmt g
    · erw [ite_eq_left hg, pure_bind, ite_eq_left hg]
      exact indexedLoop_run k (i + 1) h' (Round.nextStatement ⟨i, by omega⟩ stmt g c) data tr
    · erw [ite_eq_right hg, ite_eq_right hg]
      rfl

omit [Algebra P C] in
private theorem indexedVerifier_run (stmt : Statement Context C (0 : Fin (m + 1)))
    (data : (bundle pc).Data) (tr : OracleTranscript (protocol C m)) :
    (ProductSumcheck.verifier multiplier pc).toVerifier.run (stmt, data)
        (indexedTranscript m tr) =
      OptionT.mk (pure ((verifyTranscript multiplier m 0 (Nat.zero_add m) stmt tr).map
        (·, data))) :=
  calc
    _ = (do
        let out ← (loopVerifier (Context := Context) (C := C) pc).toVerifier.run (stmt, data)
          (loopTranscript m tr)
        (Terminal.verifier multiplier pc).toVerifier.run out
          (Terminal.transcript (terminalValue m tr))) := by
      rw [ProductSumcheck.verifier_toVerifier]
      erw [_root_.Verifier.append_run]
      erw [FullTranscript.append_fst, FullTranscript.append_snd]
    _ = _ := (indexedLoopVerifierUsing_id multiplier pc (fun j => advance j 0)
      (funext fun j => (advance_eq j 0).trans (Nat.zero_add j)) _ _ stmt data
      (loopTranscript m tr) (terminalValue m tr)).symm.trans
        (indexedLoop_run multiplier pc m 0 (Nat.zero_add m) stmt data tr)

private theorem decisionOn_cast {p q : OracleProtocolSpec} {S T : Type} {I O : OracleBundle}
    (e : p = q) (V : Interactive.OracleVerifier p S T I O)
    (s : S × I.Data) (t : OracleTranscript p) :
    (V.cast e).decisionOn s (cast (congrArg OracleTranscript e) t) = V.decisionOn s t := by
  subst q
  rfl

omit [Algebra P C] in
/-- The native tail and the original indexed tail agree on acceptance and the forwarded claim. -/
theorem verifier_agrees :
    ((verifier multiplier pc).cast (protocol_eq C m)).Agrees
      (Legacy.embedOracleVerifier (ProductSumcheck.verifier multiplier pc)) := by
  intro stmt data t
  let e := protocol_eq C m
  let tr : OracleTranscript (protocol C m) := cast (congrArg OracleTranscript e.symm) t
  have ht : cast (congrArg OracleTranscript e) tr = t := by
    exact eq_of_heq ((cast_heq _ tr).trans (cast_heq _ t))
  rw [← ht, decisionOn_cast]
  rw [OracleVerifier.decisionOn, verifier_verifyWith]
  have hv : (Legacy.embedOracleVerifier
      (ProductSumcheck.verifier multiplier pc)).decisionOn
        (stmt, data) (cast (congrArg OracleTranscript e) tr) =
      Legacy.emptyValue ((ProductSumcheck.verifier multiplier pc).toVerifier.run
        (stmt, data) (indexedTranscript m tr)).run := by
    rw [OracleVerifier.decisionOn, Legacy.embedOracleVerifier_verifyWith,
      Legacy.embedOracleVerifier_outputMap_f]
    rw [oracleDecode_indexedTranscript]
    simp only [_root_.Verifier.run, _root_.OracleVerifier.toVerifier, OptionT.run_mk,
      Legacy.emptyValue_map]
  rw [hv, indexedVerifier_run]
  rfl

end LegacyComparison

end RingSwitching.Packing.ProductSumcheck.Interaction
