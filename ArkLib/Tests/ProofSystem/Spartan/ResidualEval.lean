/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from c0fbaf2075e1f4190eca3c214e3536fa8098fdad,
ArkLibTest/ProofSystem/Spartan/Choreo/ResidualEval.lean.
-/
import ArkLib.Extensions.ProofSystem.Spartan.ResidualEval
import ArkLib.Tests.ProofSystem.Spartan.FirstSumcheck
import ArkLib.Tests.ProofSystem.Sumcheck.Checked

/-! # Direct Spartan residual evaluation on four constraints over ZMod 17 -/

namespace Spartan.ResidualEvalTest

open scoped ENNReal NNReal
open Interactive Interaction OracleComp OracleSpec Sumcheck Spartan.FirstSumcheckTest

/-- Run with the fixed equality point (3, 5) and row challenges 2 and 7. -/
def accepts (w : R1CS.Witness F pp.toSizeR1CS) : Bool :=
  (simulateQ (FinalEvalTest.coins + CheckedTest.zeroCheckChallenges ![3, 5])
    ((Choreo.oracleReduction (checkedFirstSumcheck F pp)).runOutcome x (encodeMatrices M, w)
      ())).2.2.isSome

/-- info: true -/
#guard_msgs in
#eval accepts good && !accepts bad

/-- A degree-three message with all coefficients zero. -/
def zero3 : Sumcheck.Impl.Representation.Message F 3 := ⟨0, by decide +kernel⟩

/-- A forged transcript of the first stage: the point `τ = (3, 5)`, then the zero message in both
rounds, with the row challenges `2` and `7`. The final check sends no message. -/
def forged : OracleTranscript (zeroCheckProtocolSpec F 2 2) :=
  ⟨(![3, 5] : Fin 2 → F), zero3, (2 : F), zero3, (7 : F), ⟨⟩⟩

/-- Run the verifier of the first stage with the final check on the transcript `forged` with the
witness `w`, and log every query it makes to the input oracles. A query to matrix `A`, `B` or `C`
at the row point `(r₀, r₁)` and the column point `(y₀, y₁)` is logged as `(0, [r₀, r₁, y₀, y₁])`,
`(1, …)` or `(2, …)`. A query to the witness table at `p₀` is logged as `(3, [p₀])`. The path
bundle has no other oracles, since the round messages are public. -/
def sourceQueryLog (w : R1CS.Witness F pp.toSizeR1CS) : Option Unit × List (ℕ × List F) :=
  let V := (Choreo.oracleVerifier (checkedFirstSumcheck F pp))
  let tr := forged
  let data : (pathBundle ((residualSummand F pp).Oracle pp.ℓ_m)
      (zeroCheckProtocolSpec F 2 2) (toView _ tr).path).Data :=
    ((encodeMatrices M, w), viewMessages _ tr)
  let tag : R1CS.MatrixIdx → ℕ
    | .A => 0
    | .B => 1
    | .C => 2
  let log : QueryImpl
      (pathBundle ((residualSummand F pp).Oracle pp.ℓ_m)
        (zeroCheckProtocolSpec F 2 2) (toView _ tr).path).spec
      (StateM (List (ℕ × List F))) := ⟨fun q => do
    match q with
    | .inl (.inl (i, r, y)) => modify (· ++ [(tag i, [r 0, r 1, y 0, y 1])])
    | .inl (.inr p) => modify (· ++ [(3, [p 0])])
    | .inr q => nomatch q
    pure (OracleBundle.answer _ data q)⟩
  (simulateQ log (V.verify x (toView _ tr)).run).run []

-- The final check reads the witness table at the two vertices `0` and `1`, then the matrix tables
-- `A`, `B` and `C` at the row point `(2, 7)` and the four vertices `(0, 0), (1, 0), (0, 1), (1, 1)`
-- of the column cube: `2 + 3 · 4 = 14` queries. With the failing witness it rejects.
/-- info: true -/
#guard_msgs in
#eval
  let cols (i : ℕ) : List (ℕ × List F) :=
    [(i, [2, 7, 0, 0]), (i, [2, 7, 1, 0]), (i, [2, 7, 0, 1]), (i, [2, 7, 1, 1])]
  let (out, log) := sourceQueryLog bad
  out.isNone && log.length == 14 && log == [(3, [0]), (3, [1])] ++ cols 0 ++ cols 1 ++ cols 2

/-! ### Security -/

/-- Soundness of the first stage with the final check for the indexed matrices `M`. This instance
checks the input obligation of `checkedFirstSumcheck_soundness_encodeMatrices`: the language is
the set of claims that satisfy the R1CS relation for `M` whenever their matrix tables are
`encodeMatrices M`. -/
example :
    (Choreo.oracleVerifier (checkedFirstSumcheck F pp)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec F 2 2)⟩)
      {q | q.2.1 = encodeMatrices M → R1CS.relation F pp.toSizeR1CS q.1 M q.2.2} Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card F : ℝ≥0) : ℝ≥0∞)) :=
  checkedFirstSumcheck_soundness_encodeMatrices F pp M

/-- The direct check adds no error to the bound of 8/17 on this instance. -/
theorem checkedFirstSumcheck_soundness_eight_div :
    (Choreo.oracleVerifier (checkedFirstSumcheck F pp)).nonAdaptiveSoundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec F 2 2)⟩)
      (r1csLanguage F pp) Set.univ ((8 / 17 : ℝ≥0) : ℝ≥0∞) := by
  have h := checkedFirstSumcheck_soundness F pp
  rwa [ZMod.card, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    show ((pp.ℓ_m : ℕ) : ℝ≥0) / ((17 : ℕ) : ℝ≥0) + ((pp.ℓ_m : ℕ) : ℝ≥0) * ((3 : ℝ≥0) /
      ((17 : ℕ) : ℝ≥0)) = 8 / 17 by norm_num] at h

/--
info: 'Spartan.checkedFirstSumcheck_soundness_encodeMatrices' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Spartan.checkedFirstSumcheck_soundness_encodeMatrices

end Spartan.ResidualEvalTest
