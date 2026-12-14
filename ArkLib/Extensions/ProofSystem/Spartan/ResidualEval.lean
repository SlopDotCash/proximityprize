/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from c0fbaf2075e1f4190eca3c214e3536fa8098fdad,
ArkLib/ProofSystem/Spartan/Choreo/ResidualEval.lean.
-/
module

public import ArkLib.ProofSystem.Spartan.FirstSumcheck
public import ArkLib.ProofSystem.Sumcheck.Checked
public import CompPoly.Multilinear.Unique

/-!
# A direct final check of the Spartan residual

The verifier queries every entry of the witness and every column of each matrix at the
row point. This replaces batching and the second Sum-check with an exact computation.
With the witness fixed before the first challenge and the matrices fixed by the index,
the soundness error is at most `4 · ℓ_m / |R|`. The cost is `3 · 2 ^ ℓ_n + 2 ^ ℓ_w` queries.
See `Spartan.checkedFirstSumcheck_soundness_encodeMatrices` for the indexed statement.
-/

@[expose] public section

namespace Spartan

open scoped ENNReal NNReal
open CPoly Interactive Interaction OracleComp Sumcheck Sumcheck.Summand
  Choreo

variable (R : Type) [CommRing R] [DecidableEq R] (pp : PublicParams)

/-! ### The query program -/

/-- **The column slices of matrix `i` at the row point of a final claim**, read by `2 ^ ℓ_n`
queries: for each column `j`, the query `(i, e, y_j)` to the matrix tables with no row variables
left, where `e` is the empty row point and `y_j` is the vertex of the column cube with index `j`
(`CompPoly.CMlPolynomialEval.vertex`).
The answer is the value of column slice `j` (`eval_matrixColumns`). -/
def matrixColumns (i : R1CS.MatrixIdx) :
    VerifierComp (.base ((residualSummand R pp).Oracle 0)) (Fin (2 ^ pp.ℓ_n) → R) :=
  VerifierComp.ofFn (2 ^ pp.ℓ_n) fun j =>
    VerifierComp.query (c₀ := .base ((residualSummand R pp).Oracle 0))
      (o := ⟨MatrixTables R pp 0, (matrixOracle R pp 0).toInterface⟩)
      (OracleMap.fst (matrixOracle R pp 0) (witnessOracle R pp))
      (i, Fin.elim0, (CompPoly.CMlPolynomialEval.vertex j).get)

/-- **The witness table**, read by `2 ^ ℓ_w` queries: for each index `j`, the query at the vertex of
the cube `{0, 1}^ℓ_w` with index `j` (`CompPoly.CMlPolynomialEval.vertex`). The answer is the entry
`w j` (`eval_witnessEntries`). -/
def witnessEntries :
    VerifierComp (.base ((residualSummand R pp).Oracle 0)) (R1CS.Witness R pp.toSizeR1CS) :=
  VerifierComp.ofFn (2 ^ pp.ℓ_w) fun j =>
    VerifierComp.query (c₀ := .base ((residualSummand R pp).Oracle 0))
      (o := ⟨R1CS.Witness R pp.toSizeR1CS, (witnessOracle R pp).toInterface⟩)
      (OracleMap.snd (matrixOracle R pp 0) (witnessOracle R pp))
      (CompPoly.CMlPolynomialEval.vertex j).get

variable {R pp}

/-- `matrixColumns R pp i` makes no checks and returns the values of the column slices of matrix
`i` at the empty row point. -/
theorem eval_matrixColumns (i : R1CS.MatrixIdx) (o : ((residualSummand R pp).Oracle 0).Data) :
    (matrixColumns R pp i).eval (c := .base ((residualSummand R pp).Oracle 0)) o =
      ([], fun j => (o.1 i j).val.eval Fin.elim0) :=
  (VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl).trans <|
    Prod.ext rfl <| funext fun j => by
      change CompPoly.CMlPolynomialEval.eval (Vector.ofFn fun j' => (o.1 i j').val.eval Fin.elim0)
        (Vector.ofFn (CompPoly.CMlPolynomialEval.vertex j).get) = _
      simp only [Vector.ofFn_get, CompPoly.CMlPolynomialEval.eval_vertex, Fin.getElem_fin,
        Vector.getElem_ofFn]

/-- `witnessEntries R pp` makes no checks and returns the witness table. -/
theorem eval_witnessEntries (o : ((residualSummand R pp).Oracle 0).Data) :
    (witnessEntries R pp).eval (c := .base ((residualSummand R pp).Oracle 0)) o = ([], o.2) :=
  (VerifierComp.eval_ofFn_of_checks_eq_nil _ _ _ fun _ => rfl).trans <|
    Prod.ext rfl <| funext fun j => by
      change CompPoly.CMlPolynomialEval.eval (Vector.ofFn (o.2 : Fin (2 ^ pp.ℓ_w) → R))
        (Vector.ofFn (CompPoly.CMlPolynomialEval.vertex j).get) = _
      rw [Vector.ofFn_get, CompPoly.CMlPolynomialEval.eval_vertex, Fin.getElem_fin]
      exact Vector.getElem_ofFn _

variable (R pp)

/-- **The query program of the residual**. On a final claim
with public input `x`, it reads the witness table `w` and the column slices `a`, `b`, `c` of the
three matrix tables at the empty row point (`witnessEntries`, `matrixColumns`), and returns
`(∑ j, z j · a j) · (∑ j, z j · b j) - ∑ j, z j · c j` with `z = R1CS.𝕫 x w`. This is the
residual `residualPoly` at the empty row point (`eval_mulVecPoly`). The program makes
`3 · 2 ^ ℓ_n + 2 ^ ℓ_w` queries. -/
def residualFinalEval : (residualSummand R pp).FinalEval where
  eval x := do
    let w ← witnessEntries R pp
    let a ← matrixColumns R pp .A
    let b ← matrixColumns R pp .B
    let c ← matrixColumns R pp .C
    let z := R1CS.𝕫 x w
    pure ((∑ j, z j * a j) * (∑ j, z j * b j) - ∑ j, z j * c j)
  eval_eq x o := by
    refine (VerifierComp.eval_monadBind (c := .base ((residualSummand R pp).Oracle 0)) o _ _).trans
      ?_
    rw [eval_witnessEntries]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    dsimp only
    rw [VerifierComp.eval_monadBind, eval_matrixColumns]
    refine Prod.ext rfl ?_
    change _ = (residualPoly o.1 (R1CS.𝕫 x o.2)).eval Fin.elim0
    simp only [residualPoly, CMvPolynomial.eval_sub, CMvPolynomial.eval_mul]
    exact (congrArg₂ (· - ·) (congrArg₂ (· * ·) (eval_mulVecPoly _ _ _) (eval_mulVecPoly _ _ _))
      (eval_mulVecPoly _ _ _)).symm

/-! ### The first stage with the final check -/

section Direct

variable [Nontrivial R]

/-- Check the residual by the zero-check block with the direct evaluator. -/
abbrev checkedFirstSumcheck :=
  (residualSummand R pp).zeroCheck (residualFinalEval R pp) pp.ℓ_m Unit

/-- The honest prover succeeds for every challenge oracle on a satisfying input. -/
theorem checkedFirstSumcheck_completeness
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles (zeroCheckProtocolSpec R 2 pp.ℓ_m))) :
    (Choreo.oracleReduction (checkedFirstSumcheck R pp)).completeness oracle
      {q | q.1 ∈ r1csLanguage R pp} Set.univ 0 := by
  rw [← zeroCheckLanguage_residualSummand]
  exact (residualSummand R pp).zeroCheck_completeness (residualFinalEval R pp) pp.ℓ_m oracle

end Direct

section Soundness

variable [IsDomain R] [Fintype R] [SampleableType R]

/-- The final check adds no error to the round-by-round zero-check bound. -/
theorem checkedFirstSumcheck_rbrSoundness :
    (Choreo.oracleVerifier (checkedFirstSumcheck R pp)).rbrSoundness (r1csLanguage R pp) Set.univ
      ⟨Choreo.uniformDraw (zeroCheckProtocolSpec R 2 pp.ℓ_m)⟩ (zeroCheckRbrError R 2 pp.ℓ_m) := by
  rw [← zeroCheckLanguage_residualSummand]
  exact (residualSummand R pp).zeroCheck_rbrSoundness (residualFinalEval R pp) pp.ℓ_m

/-- Soundness for the R1CS instance decoded from the supplied tables. -/
theorem checkedFirstSumcheck_soundness :
    (Choreo.oracleVerifier (checkedFirstSumcheck R pp)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec R 2 pp.ℓ_m)⟩) (r1csLanguage R pp) Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  rw [← zeroCheckLanguage_residualSummand]
  have h := (residualSummand R pp).zeroCheck_soundness (residualFinalEval R pp) pp.ℓ_m
  rwa [show ((2 + 1 : ℕ) : ℝ≥0) = 3 by norm_num] at h

/-- **Soundness of Spartan's first stage with the final check for an indexed instance**, stated
through the R1CS relation for the index `M`. Let the matrix tables be `encodeMatrices M`, fixed by
the index, and let the witness table `w`, fixed before `τ` is drawn, not satisfy the R1CS instance
with public input `x` and matrices `M`. Then every prover makes the verifier of
`checkedFirstSumcheck` accept with probability at most `ℓ_m / |R| + ℓ_m · 3 / |R|`. The input
language holds every claim whose matrix tables are not `encodeMatrices M`: the theorem makes no
statement about them, and a caller that lets the prover choose the matrix tables gets no soundness
from it. -/
theorem checkedFirstSumcheck_soundness_encodeMatrices
    (M : ∀ i, R1CS.OracleStatement R pp.toSizeR1CS i) :
    (Choreo.oracleVerifier (checkedFirstSumcheck R pp)).soundness
      (.ofStateless ⟨Choreo.uniformDraw (zeroCheckProtocolSpec R 2 pp.ℓ_m)⟩)
      {q | q.2.1 = encodeMatrices M → R1CS.relation R pp.toSizeR1CS q.1 M q.2.2} Set.univ
      ((((pp.ℓ_m : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞) +
        (pp.ℓ_m : ℝ≥0∞) * (((3 : ℝ≥0) / Fintype.card R : ℝ≥0) : ℝ≥0∞)) := by
  have h := checkedFirstSumcheck_soundness R pp
  have hs := (Interactive.OracleVerifier.soundness_iff _ _ _ _ _).mp h
  refine (Interactive.OracleVerifier.soundness_iff _ _ _ _ _).mpr ?_
  intro ProverOut q hq prover
  refine hs ProverOut q (fun hmem => hq fun hP => ?_) prover
  change R1CS.relation R pp.toSizeR1CS q.1 (decodeMatrices q.2.1) q.2.2 at hmem
  rwa [hP, decodeMatrices_encodeMatrices] at hmem

end Soundness

end Spartan
