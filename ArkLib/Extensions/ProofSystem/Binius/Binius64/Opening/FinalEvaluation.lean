/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen

Adapted from chung-thai-nguyen/ArkLib at b8131317c9d30d4fabd218c57c1d8a4a3dc1fdc8.
-/
module

public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Encoding.Trace
public import ArkLib.Extensions.ProofSystem.Binius.Binius64.Fri.DecodedTrace
public import ArkLib.Extensions.ProofSystem.RingSwitching.Packing.ProductSumcheck.Table

/-!
# The FRI value of a compliant opening

If the first folded oracle decodes to the lane fold of the witness encoding, a compliant
trace with an exact terminal word gives the evaluation of that witness. This does not
require the prover's intermediate words to be exact codewords.
-/

@[expose] public section

namespace Binius.Binius64.Opening

open CompPoly AdditiveNTT BinaryBasefold Fri
open RingSwitching.Packing.ProductSumcheck.Computable (evalTable evalTable_eq_evalMle)
open scoped Binius.Binius64

local instance : Fact (Fintype.card (ZMod 2) = 2) := ⟨ZMod.card 2⟩
local instance : Fact (Nat.Prime (ringChar (ZMod 2))) := ⟨CharP.prime_ringChar _⟩
local instance : Fact (LinearIndependent (ZMod 2) gaoMateerBasis) :=
  ⟨linearIndependent_gaoMateerBasis⟩
local instance : Fact (gaoMateerBasis 0 = 1) := ⟨gaoMateerBasis_zero⟩

/-- The executable terminal decision on a compliant trace returns the witness evaluation
once the first decoded oracle agrees with the lane fold of its encoding. -/
theorem terminal_repetition_eq_eval_of_compliant (config : Config) [NeZero config.logInvRate]
    {encoded challenges terminalArray : Array Ghash}
    (hDomain : config.logLength < 128) (hConfig : config.isValid = true)
    (hCount : challenges.size = config.challengeCount)
    (witness : (Fin config.challengeCount → Fin 2) → Ghash)
    (hEncode : Encoding.encodeInterleaved config.logDimension config.logInvRate
      config.logBatchSize (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)) = some encoded)
    (first terminal : GaoMateerOracle hDomain) (hFirstLevel : first.level.val = 0)
    (hFirst : first.decodedArray =
      foldInterleaved config.logLength encoded (challenges.extract 0 config.logBatchSize))
    {read : ℕ → ℕ → Option Ghash}
    (path : CompliantQueryPath hDomain read challenges config.foldArities 1
      config.logBatchSize first terminal)
    (hTerminalSize : terminalArray.size = 2 ^ (config.logLength - terminal.level.val))
    (hIndexed : ∀ index, terminal.word (terminal.point index) = terminalArray.getD index.val 0)
    (hExact : terminal.word ∈ code (ZMod 2) gaoMateerBasis
      (h_ℓ_add_R_rate := hDomain) terminal.level) :
    terminalRepetitionDecision config gaoMateerTwiddle terminalArray challenges =
      some (evalTable witness (fun i => challenges[i.val]?.getD 0)) := by
  have hFinal := terminal.decodedArray_eq_of_exact terminalArray hTerminalSize hIndexed hExact
  have hTrace := path.decoded_foldTrace_last hDomain
  rw [hFirstLevel, Nat.sub_zero, hFirst, hFinal] at hTrace
  have hEval := Encoding.check_repetition_word_of_encoded_trace config hDomain hConfig hCount
    hEncode hTrace
  let point := fun i : Fin config.challengeCount => challenges[i.val]?.getD 0
  have hPoint : Vector.ofFn point =
      (⟨challenges, hCount⟩ : Vector Ghash config.challengeCount) := by
    apply Vector.ext
    intro i hi
    simp [point, getElem?_pos challenges i (hCount.symm ▸ hi)]
  have hTable : (Vector.ofFn fun i =>
      (Array.ofFn (witness ∘ finFunctionFinEquiv.symm)).getD i.val 0) =
      Vector.ofFn (fun i => witness (finFunctionFinEquiv.symm i)) := by
    apply Vector.ext
    intro i _
    simp [Array.getD_eq_getD_getElem?]
  rw [evalTable_eq_evalMle, hPoint]
  simpa only [terminalRepetitionDecision, hTable] using hEval

end Binius.Binius64.Opening
