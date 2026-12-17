/-
Downstream additions retained during the ArkLib integration.
Initial source and revision: scripts/integration/downstream-extension-audit.json.
Shared declarations come from the canonical ArkLib modules.
Checked-in source owns later API ports. Generate separate review candidates with:
scripts/integration/extract_downstream_extensions.py --output-dir <directory>.
-/
import ArkLib.ProofSystem.Sumcheck.Structured.SingleRound

/-
Copyright (c) 2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Quang Dao
-/

import ArkLib.Extensions.ProofSystem.Sumcheck.Structured
import ArkLib.ProofSystem.Sumcheck.Spec.SingleRound
import ArkLib.OracleReduction.Security.Guarded
import ArkLib.ProofSystem.Sumcheck.Structured.RoundLemmas

/-!
# Structured (Witness-Mode) Sumcheck — Single-Round Primitives

This file collects single-round primitives for the structured (witness-mode) sumcheck:

- `getSumcheckRoundPoly` — derive the univariate `g_i(X)` sent by the prover from
  the multiquadratic round polynomial `H_i(X_i, ..., X_{ℓ-1})` by summing over the
  remaining boolean-hypercube directions.
- `pSpecSumcheckRound` — the two-message protocol spec for one round
  (`P_to_V : L⦃≤ d⦄[X]`, `V_to_P : L`; `d` defaults to 2), with `OracleInterface` /
  `SampleableType` instances.
- `roundPrvState`, `getRoundProverFinalOutput`, `roundOracleProver`, `roundOracleVerifier`,
  `roundOracleReduction` — the per-round prover / verifier / reduction, generic in a protocol
  `Context : Type` and external oracle statements `OStmtIn : ιₛᵢ → Type`. The outer protocol
  iterates these via `seqCompose`.
- `roundKnowledgeError` — the `2 / |L|` Schwartz–Zippel round error.

These were originally housed in `Binius.BinaryBasefold.Prelude`,
`RingSwitching.Spec`, and `RingSwitching.SumcheckPhase`. They are fully
generic (no binary-tower or ring-switching dependencies) and have been promoted here so
that future ring-switching protocols (Hachi, Galois-ring PCS) can reuse them without
depending on `Binius.*`. `RingSwitching.SumcheckPhase` retains thin `@[reducible]`
wrappers that specialize `Context` and `OStmtIn` back to the ring-switching types.
-/

namespace Sumcheck.Structured

open OracleSpec OracleComp ProtocolSpec Finset Polynomial MvPolynomial

noncomputable section

section RoundPoly

variable {L : Type} [CommRing L] (ℓ : ℕ) [NeZero ℓ] (D : SumcheckDomain L ℓ)

/-- Degree bound for the prover's round polynomial over an **arbitrary** summation set `S`.
This is the heterogeneous generalisation of `Spec.SingleRound.sumcheck_roundPoly_degreeLE`, which
fixes `S` to a uniform cube `(univ.map D) ^ᶠ (n - i)`. The per-round / hyperprism sumcheck sums over
heterogeneous cubes `(SumcheckDomain.drop …).cube`, so the degree bound must not depend on the shape
of `S` — and indeed it doesn't: each summand has degree `≤ deg` in the free variable, and a finite
sum preserves that. -/
theorem roundPoly_degreeLE_finset {R : Type*} [CommSemiring R] {n deg : ℕ} (i : Fin (n + 1))
    {challenges : Fin i.castSucc → R} {poly : R[X Fin (n + 1)]}
    (hp : poly ∈ R⦃≤ deg⦄[X Fin (n + 1)]) (S : Finset (Fin (n - i) → R)) :
    ∑ x ∈ S, poly ⸨X ⦃i⦄, challenges, x⸩' (by simp; omega) ∈ R⦃≤ deg⦄[X] := by
  refine mem_degreeLE.mpr ((degree_sum_le S _).trans (Finset.sup_le fun x _ => ?_))
  refine degree_map_le.trans (natDegree_le_iff_degree_le.mp ?_)
  rw [natDegree_finSuccEquivNth]
  exact degreeOf_le_iff.mpr fun m a ↦ hp a i

/-- The authoritative round polynomial keeps variable `0` as its indeterminate.
Its evaluation is the remaining cube sum with that prefix variable fixed. -/
theorem getSumcheckRoundPoly_eval_eq_sum_cons {d : ℕ} (i : Fin ℓ)
    (h : ↥L⦃≤ d⦄[X Fin (ℓ - ↑i.castSucc)]) (r : L) :
    (getSumcheckRoundPoly ℓ D (i := i) h).val.eval r =
      ∑ x ∈ (D.drop (↑i.castSucc + 1)).cube,
        MvPolynomial.eval (Fin.cons r x ∘ Fin.cast (by
          have := i.isLt; simp only [Fin.val_castSucc]; omega)) h.val := by
  simp only [getSumcheckRoundPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun x _ => MvPolynomial.eval_evalExcept_first _ x h.val r

/-- Peel the first coordinate off a product-cube sum, with an arity equation `m = n + 1`. -/
theorem sum_eval_cons_cast_piFinset {m n : ℕ} (hm : m = n + 1)
    (S : Fin m → Finset L) (p : MvPolynomial (Fin m) L) :
    ∑ a ∈ S ⟨0, by omega⟩, ∑ x ∈ Fintype.piFinset (fun j : Fin n => S ⟨j + 1, by omega⟩),
        MvPolynomial.eval (Fin.cons a x ∘ Fin.cast hm) p =
      ∑ x ∈ Fintype.piFinset S, MvPolynomial.eval x p := by
  subst hm
  rw [Fin.sum_piFinset_cons S (fun x => MvPolynomial.eval x p)]
  rfl

/-- **Heterogeneous honest round check.** For an arbitrary per-coordinate domain family `D`
(hyperprism / mixed domains, not only uniform ones), summing the round polynomial over coordinate
`i`'s domain `D.points i` — exactly what `roundOracleVerifier` checks — gives the sum of the round
witness over the suffix cube `(D.drop i).cube` on coordinates `i, …, ℓ-1`.

This records that the canonical round consumes coordinates front-first consistently: the free
indeterminate is variable `0` (original coordinate `i`, summed by the verifier over
`D.points i`), the remaining variables `1, …` are original coordinates `i+1, …` (summed by the
prover over `D.drop (i+1)`), and `projectToNextSumcheckPoly` fixes variable `0`
(`sum_projectToNextSumcheckPoly`). In particular the asymmetric two-coordinate example
`D₀ = {0}`, `D₁ = {1}`, `H = X₀` (honest sum `0`) is accepted. -/
theorem sum_getSumcheckRoundPoly {d : ℕ} (i : Fin ℓ)
    (h : ↥L⦃≤ d⦄[X Fin (ℓ - ↑i.castSucc)]) :
    ∑ b ∈ D.points i, (getSumcheckRoundPoly ℓ D (i := i) h).val.eval b =
      ∑ x ∈ (D.drop ↑i.castSucc).cube, MvPolynomial.eval x h.val := by
  have hm : ℓ - ↑i.castSucc = (ℓ - ↑i.castSucc - 1) + 1 := by
    have := i.isLt; simp only [Fin.val_castSucc]; omega
  simp_rw [getSumcheckRoundPoly_eval_eq_sum_cons]
  have h0 : D.points i = (D.drop ↑i.castSucc).points ⟨0, by omega⟩ := by
    rw [SumcheckDomain.points_drop]; congr 1
  have h1 : (D.drop (↑i.castSucc + 1)).cube = Fintype.piFinset
      (fun j : Fin (ℓ - ↑i.castSucc - 1) => (D.drop ↑i.castSucc).points ⟨j + 1, by omega⟩) := by
    unfold SumcheckDomain.cube; congr 1; funext j
    rw [SumcheckDomain.points_drop, SumcheckDomain.points_drop]; congr 1; ext; simp; omega
  rw [h0, h1]
  exact sum_eval_cons_cast_piFinset hm _ _

/-- **Heterogeneous honest next-round claim.** For an arbitrary domain family `D`, the round
polynomial evaluated at the challenge `c` equals the sum of the advanced witness
`projectToNextSumcheckPoly ℓ i H c` over the next suffix cube `(D.drop (i+1)).cube`. -/
theorem sum_projectToNextSumcheckPoly (i : Fin ℓ) (H : MultiquadraticPoly L (ℓ - i)) (c : L) :
    ∑ x ∈ (D.drop ↑i.succ).cube, (projectToNextSumcheckPoly ℓ i H c).val.eval x =
      (getSumcheckRoundPoly ℓ D i H).val.eval c := by
  rw [getSumcheckRoundPoly_eval_eq_sum_cons]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [projectToNextSumcheckPoly, fixPrefix, eval_rename]
  rw [eval_fixFirstVariablesOfMQP_one (by omega)]
  rfl

/-- The two-point round check delegates to the canonical uniform-domain identity. -/
theorem getSumcheckRoundPoly_sum_eq {𝓑 : Fin 2 ↪ L} (i : Fin ℓ)
    (h : ↥L⦃≤ 2⦄[X Fin (ℓ - ↑i.castSucc)]) :
    (getSumcheckRoundPoly ℓ (SumcheckDomain.uniform 𝓑 ℓ) (i := i) h).val.eval (𝓑 0) +
      (getSumcheckRoundPoly ℓ (SumcheckDomain.uniform 𝓑 ℓ) (i := i) h).val.eval (𝓑 1) =
        ∑ x ∈ (Finset.univ.map 𝓑) ^ᶠ (ℓ - ↑i.castSucc), MvPolynomial.eval x h.val :=
  eval_add_eval_getSumcheckRoundPoly ℓ 𝓑 i h

end RoundPoly

/- The downstream RingSwitching protocol still uses this degree-generic round from
b16160eecc2ec10ae963e75bc73a34d321d0c874. ArkLib removed the unused definitions
in #1665. The round polynomial itself remains the canonical definition. -/
section ProtocolSpec

variable (L : Type) [Semiring L]

/-- Protocol spec for one round of the structured sumcheck:
P sends a degree-≤`d` univariate `h_i(X) ∈ L⦃≤ d⦄[X]`; V samples a challenge `r'_i ∈ L`.
`d` is explicit (no privileged instantiation): the `H = P · t` case passes `d := 2`, Hachi's
smallness check passes `d := 2b` (its range combinator has degree `2b − 1`). -/
@[reducible]
def pSpecSumcheckRound (d : ℕ) : ProtocolSpec 2 :=
  ⟨![Direction.P_to_V, Direction.V_to_P], ![L⦃≤ d⦄[X], L]⟩

instance {d : ℕ} : ∀ j, OracleInterface ((pSpecSumcheckRound L d).Message j)
  | ⟨0, _⟩ => OracleInterface.instDefault -- h_i(X) polynomial
  | ⟨1, _⟩ => OracleInterface.instDefault -- challenge r'_i

variable [Fintype L] [DecidableEq L] [SampleableType L]

instance {d : ℕ} : ∀ j, SampleableType ((pSpecSumcheckRound L d).Challenge j)
  | ⟨0, h0⟩ => by nomatch h0
  | ⟨1, _⟩ => by
    simp only [Challenge, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    infer_instance

end ProtocolSpec

/-! ## Single round of the structured sumcheck

The per-round prover/verifier/reduction (one round; the outer protocol iterates them via
`seqCompose`). Generic in:
- the underlying carrier `L` (anything `CommRing`),
- the protocol context `Context : Type` (Binius RingSwitching plugs in
  a public context carrying the multiplier parameters),
- the external oracle statements `OStmtIn : ιₛᵢ → Type` (Binius plugs in
  `aOStmtIn.OStmtIn`).

The state machine has three states per round:
- `0`: before any messages — input statement + oracle product + witness.
- `1`: after P sends `h_i(X)` — adds the univariate.
- `2`: after V samples `r'_i` — adds the challenge.

The error bound `roundKnowledgeError` is the standard `d / |L|`
Schwartz–Zippel bound for the explicit round degree `d`; it doesn't depend on `Context` or
`OStmtIn`. -/

section SingleRound

variable {L : Type} [CommRing L] [DecidableEq L] (ℓ : ℕ) [NeZero ℓ] (D : SumcheckDomain L ℓ)
variable (Context : Type) {ιₛᵢ : Type} {OStmtIn : ιₛᵢ → Type}
  [Oₛᵢ : ∀ j, OracleInterface (OStmtIn j)]
-- Round-polynomial degree bound. `d = 2` for the `H = P · t` case (Binius, ring-switching);
-- `d = 2b` for Hachi's degree-`(2b−1)` range combinator. Threaded explicitly (Lean `variable`
-- has no default), so callers pass `(d := 2)` / `(d := 2 * b)`.
variable (d : ℕ)

/-- State machine for the per-round prover of the structured sumcheck.
- `0`: pre-message.
- `1`: after the prover has sent `h_i(X)` (a degree-`d` univariate).
- `2`: after the verifier has sampled `r'_i`. -/
def roundPrvState (i : Fin ℓ) : Fin (2 + 1) → Type := fun
  -- Initial : current witness x t_eval_point x challenges
  | ⟨0, _⟩ => (Statement (L := L) (ℓ := ℓ) Context i.castSucc
    × (∀ j, OStmtIn j)) × SumcheckWitness L ℓ i.castSucc d
  -- After sending h_i(X)
  | ⟨1, _⟩ => Statement (L := L) (ℓ := ℓ) Context i.castSucc
    × (∀ j, OStmtIn j) × SumcheckWitness L ℓ i.castSucc d × L⦃≤ d⦄[X]
  -- After receiving r'_i
  | _ => Statement (L := L) (ℓ := ℓ) Context i.castSucc ×
    (∀ j, OStmtIn j) ×
    SumcheckWitness L ℓ i.castSucc d × L⦃≤ d⦄[X] × L

/-- Compute the final per-round output (statement-out, oracle statement-out, witness-out)
from the after-challenge prover state. -/
def getRoundProverFinalOutput (i : Fin ℓ)
    (finalPrvState : roundPrvState (L := L) ℓ Context (OStmtIn := OStmtIn) d i 2) :
    ((Statement (L := L) (ℓ := ℓ) Context i.succ
      × (∀ j, OStmtIn j)) × SumcheckWitness L ℓ i.succ d) := by
  let (stmtIn, oStmtIn, witIn, h_i, r_i') := finalPrvState
  let newSumcheckTarget : L := h_i.val.eval r_i'
  let stmtOut : Statement (L := L) (ℓ := ℓ) Context i.succ := {
    ctx := stmtIn.ctx,
    sumcheck_target := newSumcheckTarget,
    challenges := Fin.snoc stmtIn.challenges r_i'
  }
  let witOut : SumcheckWitness L ℓ i.succ d :=
    { t' := witIn.t'
      H := projectToNextSumcheckPoly ℓ i witIn.H r_i' }
  exact ⟨⟨stmtOut, oStmtIn⟩, witOut⟩

/-- The prover for the `i`-th round of the structured sumcheck.

`sendMessage 0` runs `getSumcheckRoundPoly` to derive the degree-`d` univariate `h_i(X)` from
the round polynomial `H_i`. `receiveChallenge 1` stores the verifier's challenge `r'_i`.
`output` advances the witness via `getRoundProverFinalOutput`. -/
def roundOracleProver (i : Fin ℓ) :
    OracleProver (oSpec := []ₒ)
    (StmtIn := Statement (L := L) (ℓ := ℓ) Context i.castSucc)
    (OStmtIn := OStmtIn)
    (WitIn := SumcheckWitness L ℓ i.castSucc d)
    (StmtOut := Statement (L := L) (ℓ := ℓ) Context i.succ)
    (OStmtOut := OStmtIn)
    (WitOut := SumcheckWitness L ℓ i.succ d)
    (pSpec := pSpecSumcheckRound L d) where

  PrvState := roundPrvState (L := L) ℓ Context (OStmtIn := OStmtIn) d i

  input := fun ⟨⟨stmt, oStmt⟩, wit⟩ => ((stmt, oStmt), wit)

  sendMessage -- There are 2 messages in the pSpec
  | ⟨0, _⟩ => fun ⟨⟨stmt, oStmt⟩, wit⟩ => do
    let curH : ↥L⦃≤ d⦄[X Fin (ℓ - ↑i.castSucc)] := wit.H
    let h_i : L⦃≤ d⦄[X] := by
      exact getSumcheckRoundPoly ℓ D (i := i) curH
    pure ⟨h_i, (stmt, oStmt, wit, h_i)⟩
  | ⟨1, _⟩ => by contradiction

  receiveChallenge
  | ⟨0, h⟩ => nomatch h -- i.e. contradiction
  | ⟨1, _⟩ => fun ⟨stmt, oStmt, wit, h_i⟩ => do
    pure (fun r_i' => (stmt, oStmt, wit, h_i, r_i'))

  output := fun finalPrvState =>
    let res :=
      getRoundProverFinalOutput (L := L) ℓ Context (OStmtIn := OStmtIn) d i finalPrvState
    pure res

/-- The oracle verifier for the `i`-th round of the structured sumcheck.

Receives the degree-`d` univariate `h_i(X)` from the prover, checks
`s_i ?= ∑ b ∈ D.points i, h_i(b)` (summing the round polynomial over coordinate `i`'s evaluation
domain, to match how the prover builds it; for the boolean hypercube this is `h_i(0) + h_i(1)`),
samples `r'_i ∈ L`, and outputs the updated statement with `s_{i+1} := h_i(r'_i)`. A failed check
aborts. -/
def roundOracleVerifier (i : Fin ℓ) :
    OracleVerifier
    (oSpec := []ₒ)
    (StmtIn := Statement (L := L) (ℓ := ℓ) Context i.castSucc)
    (OStmtIn := OStmtIn)
    (StmtOut := Statement (L := L) (ℓ := ℓ) Context i.succ)
    (OStmtOut := OStmtIn)
    (pSpec := pSpecSumcheckRound L d) where

  verify := fun stmtIn pSpecChallenges => do
    -- Message 0: receive h_i(X) from prover.
    let h_i : L⦃≤ d⦄[X] ← query (spec := [(pSpecSumcheckRound L d).Message]ₒ)
      ⟨⟨0, rfl⟩, ()⟩
    -- Sumcheck check: s_i ?= ∑_{b ∈ D.points i} h_i(b), summing the round polynomial over the
    -- evaluation domain of coordinate `i` (for the boolean hypercube this is `h_i(0) + h_i(1)`).
    guard ((∑ b ∈ D.points i, h_i.val.eval b) = stmtIn.sumcheck_target)
    -- Message 1: V samples r'_i and sends it to P.
    let r_i' : L := pSpecChallenges ⟨1, rfl⟩
    let stmtOut : Statement (L := L) (ℓ := ℓ) Context i.succ := {
      ctx := stmtIn.ctx,
      sumcheck_target := h_i.val.eval r_i',
      challenges := Fin.snoc stmtIn.challenges r_i'
    }
    pure stmtOut
  outputOracle := .inl {
    embed := ⟨fun j => Sum.inl j, fun a b h => by cases h; rfl⟩
    hEq := fun _ => rfl
    outputInterface_heq := by
      intro j
      rfl }

omit [NeZero ℓ] in
/-- The round verifier's guard and verdict as data: it outputs the folded statement when the round
polynomial sums to the running target over coordinate `i`'s domain, and aborts otherwise. -/
def roundOracleVerifierGuardedForm (i : Fin ℓ) :
    (roundOracleVerifier (L := L) (ℓ := ℓ) (D := D) (Context := Context) (OStmtIn := OStmtIn)
      (d := d) i).toVerifier.GuardedForm :=
  Verifier.GuardedForm.ofQueryGuard _ ⟨⟨0, rfl⟩, ()⟩
    (fun s h _ => (∑ b ∈ D.points i, h.val.eval b) = s.sumcheck_target)
    (fun s h chals =>
      { ctx := s.ctx
        sumcheck_target := h.val.eval (chals ⟨1, rfl⟩)
        challenges := Fin.snoc s.challenges (chals ⟨1, rfl⟩) })
    (fun _ _ => rfl)

omit [NeZero ℓ] in
/-- The round verifier's guard: the round polynomial sums to the running target over coordinate
`i`'s domain. -/
@[simp]
theorem roundOracleVerifierGuardedForm_check (i : Fin ℓ)
    (s : Statement (L := L) (ℓ := ℓ) Context i.castSucc × ∀ j, OStmtIn j)
    (tr : (pSpecSumcheckRound L d).FullTranscript) :
    (roundOracleVerifierGuardedForm ℓ D Context (OStmtIn := OStmtIn) d i).check s tr =
      decide ((∑ b ∈ D.points i, (tr.messages ⟨0, rfl⟩).val.eval b) = s.1.sumcheck_target) :=
  rfl

omit [NeZero ℓ] in
/-- The round verifier's verdict: the statement folded at the round polynomial and the challenge,
with the input oracle statements. -/
@[simp]
theorem roundOracleVerifierGuardedForm_out (i : Fin ℓ)
    (s : Statement (L := L) (ℓ := ℓ) Context i.castSucc × ∀ j, OStmtIn j)
    (tr : (pSpecSumcheckRound L d).FullTranscript) :
    (roundOracleVerifierGuardedForm ℓ D Context (OStmtIn := OStmtIn) d i).out s tr =
      ({ ctx := s.1.ctx
         sumcheck_target := (tr.messages ⟨0, rfl⟩).val.eval (tr.challenges ⟨1, rfl⟩)
         challenges := Fin.snoc s.1.challenges (tr.challenges ⟨1, rfl⟩) }, s.2) :=
  rfl

/-- The oracle reduction bundling the per-round prover and verifier. -/
def roundOracleReduction (i : Fin ℓ) :
    OracleReduction (oSpec := []ₒ)
    (StmtIn := Statement (L := L) (ℓ := ℓ) Context i.castSucc)
    (OStmtIn := OStmtIn)
    (WitIn := SumcheckWitness L ℓ i.castSucc d)
    (StmtOut := Statement (L := L) (ℓ := ℓ) Context i.succ)
    (OStmtOut := OStmtIn)
    (WitOut := SumcheckWitness L ℓ i.succ d)
    (pSpec := pSpecSumcheckRound L d) where
  prover := roundOracleProver (L := L) ℓ D Context (OStmtIn := OStmtIn) d i
  verifier := roundOracleVerifier (L := L) (ℓ := ℓ) (D := D)
    (Context := Context) (OStmtIn := OStmtIn) (d := d) i

end SingleRound

section RoundError

variable (L : Type) [Fintype L] (ℓ : ℕ)

/-- Round-by-round knowledge error for a single round of the structured sumcheck:
the Schwartz–Zippel bound `d / |L|` for a degree-`d` round polynomial. `d` is explicit. -/
def roundKnowledgeError (_ : Fin ℓ) (d : ℕ) : NNReal := (d : NNReal) / (Fintype.card L)

end RoundError

end

end Sumcheck.Structured

#print axioms Sumcheck.Structured.getSumcheckRoundPoly_eval_eq_sum_cons
#print axioms Sumcheck.Structured.getSumcheckRoundPoly_sum_eq
#print axioms Sumcheck.Structured.sum_getSumcheckRoundPoly
#print axioms Sumcheck.Structured.sum_projectToNextSumcheckPoly
