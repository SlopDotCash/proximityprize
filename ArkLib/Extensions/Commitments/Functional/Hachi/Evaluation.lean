/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Batzorig Zorigoo

Adapted from fractalyze/ArkLib at 576084e3133a8f9e83524b80475cd519cb46d155.
-/
import ArkLib.Commitments.Functional.Hachi.Sumcheck.Completeness
import ArkLib.Commitments.Functional.Hachi.ZeroCheck.Reduction

/-!
# Hachi evaluation and protocol identities

The sparse and dense table evaluators agree at every field point. The equality kernel
factors into one term per coordinate. The other identities expose the protocol projections,
prefix and suffix indices, and verification conditions used in the same calculation.
-/

namespace ArkLib.Lattices.Ajtai.InnerOuter

open CompPoly CPoly ArkLib.Lattices.CyclotomicModulus
open OracleComp OracleSpec ProtocolSpec CoordinateWise CoordinateWise.ScalarRound

variable (m₀ m₁ bound bDig b : ℕ)
variable {ι : Type} {oSpec : OracleSpec ι}
variable {F : Type} [Field F] [BEq F] [LawfulBEq F]

/-- The round's prover is `roundProver` at the honest message `honestComputeG`. -/
theorem roundReduction_prover {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)]
    [LawfulBEq (ZMod q)] (Φ : CyclotomicModulus (ZMod q)) {n μ M : ℕ} {F : Type} [Field F]
    [BEq F] [LawfulBEq F] {TCom : Type} (hb : 0 < b) (φF : ZMod q →+* F)
    (i : ℕ) (hi : i < M + 1) :
    (roundReduction (oSpec := oSpec) (n := n) (μ := μ) (TCom := TCom) Φ m₁ b hb φF i
      hi).prover =
      roundProver Φ (M + 1) m₁ b i (honestComputeG Φ m₁ b hb φF i hi) := rfl

/-- The honest `y′` is `wTableMleEval` at the statement's challenges. -/
theorem honestComputeY_eq {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
    (Φ : CyclotomicModulus (ZMod q)) {n μ : ℕ} {F : Type} [Field F] {TCom : Type}
    (φF : ZMod q →+* F)
    (stmt : NestedRoundStatement Φ TCom F n μ m₀ m₁ m₀) (w : LiftedWitness Φ μ n) :
    honestComputeY Φ m₀ m₁ b φF stmt w = wTableMleEval Φ m₀ φF b w stmt.challenges := rfl

/-- The linear summand's per-round degree bound is `2`. -/
theorem roundDegAlpha_eq : roundDegAlpha = 2 := rfl

/-- `wTableMleEval` is the computable table's `CMlPolynomialEval.eval` at the point. -/
theorem wTableMleEval_eq_eval {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
    (Φ : CyclotomicModulus (ZMod q)) {n μ : ℕ} {F : Type} [Field F]
    (φF : ZMod q →+* F) (b : ℕ) (w : LiftedWitness Φ μ n)
    (a : Fin m₀ → F) :
    wTableMleEval Φ m₀ φF b w a =
      CMlPolynomialEval.eval (cWTableMle Φ m₀ φF b w) (Vector.ofFn a) := by
  rw [wTableMleEval, CMlPolynomialEval.eval_mle_eq_eval]

/-- A sparse multilinear extension evaluates as CompPoly's recursive `evalMle` on its dense
table, the table laid out by `finFunctionFinEquiv` as in `hZero` and `cWTableMle`. -/
theorem cMultilinearExtension_eval_eq_evalMle (evals : (Fin m₀ → Fin 2) → F)
    (a : Fin m₀ → F) :
    (cMultilinearExtension m₀ evals).eval a =
      CMlPolynomialEval.evalMle
        (Vector.ofFn fun i => evals (finFunctionFinEquiv.symm i)) (Vector.ofFn a) := by
  rw [CMlPolynomialEval.eval_mle_eq_eval, CMlPolynomialEval.eval_eq_MvPolynomial_MLE,
    cMultilinearExtension_eval]

/-- `eq̃(τ, a)` in product form: the sum over the cube that `cEqualityPolynomial` builds factors
coordinate-wise, so evaluating it costs `m₀` products instead of `2 ^ m₀` terms. -/
theorem cEqualityPolynomial_eval (τ a : Fin m₀ → F) :
    (cEqualityPolynomial m₀ τ).eval a = ∏ i, (τ i * a i + (1 - τ i) * (1 - a i)) := by
  simp only [cEqualityPolynomial, cMultilinearExtension, cBooleanEqPolynomial,
    CMvPolynomial.eval_sum, CMvPolynomial.eval_mul, CMvPolynomial.eval_C,
    CMvPolynomial.eval_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => (if b = 1 then τ i else 1 - τ i) *
    CMvPolynomial.eval a (if b = 1 then CMvPolynomial.X i else 1 - CMvPolynomial.X i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Fin.sum_univ_two, add_comm]

/-- The Lagrange-basis table evaluates as `eq̃` in product form. -/
theorem eval_lagrangeBasis {R : Type} [CommRing R] {k : ℕ} (w x : Vector R k) :
    CMlPolynomialEval.eval (CMlPolynomialEval.lagrangeBasis w) x =
      ∏ i : Fin k, (w[i] * x[i] + (1 - w[i]) * (1 - x[i])) :=
  CMlPolynomialEval.eqTilde_eq_prod w x

/-- `hypercubeSum` sums `H` over the Boolean completions of the prefix `cs`. -/
theorem hypercubeSum_eq_sum {F : Type} [Field F] [BEq F] [LawfulBEq F] (H : CMvPolynomial m₀ F)
    (i : ℕ) (cs : Fin i → F) :
    hypercubeSum m₀ H i cs = ∑ x : Fin (m₀ - i) → Fin 2, H.eval (hypercubePoint m₀ i cs x) := rfl

/-- Below `i`, `hypercubePoint` reads the prefix. -/
theorem hypercubePoint_apply_lt {F : Type} [Field F] {i : ℕ} (cs : Fin i → F)
    (x : Fin (m₀ - i) → Fin 2) (j : Fin m₀) (h : (j : ℕ) < i) :
    hypercubePoint m₀ i cs x j = cs ⟨j, h⟩ :=
  dite_eq_left h

/-- From `i` on, `hypercubePoint` reads the Boolean suffix. -/
theorem hypercubePoint_apply_ge {F : Type} [Field F] {i : ℕ} (cs : Fin i → F)
    (x : Fin (m₀ - i) → Fin 2) (j : Fin m₀) (h : i ≤ (j : ℕ)) :
    hypercubePoint m₀ i cs x j = ((x ⟨j - i, by omega⟩ : ℕ) : F) :=
  dite_eq_right (by omega)

/-- Membership in `relNestedZeroCheck`, conjunct by conjunct. -/
theorem mem_relNestedZeroCheck {q : ℕ} [Fact (Nat.Prime q)] [BEq (ZMod q)] [LawfulBEq (ZMod q)]
    (Φ : CyclotomicModulus (ZMod q)) {n μ : ℕ} {F : Type} [Field F]
    (K : LiftCom (LiftedWitness Φ μ n) (liftShort Φ bound bDig))
    (φF : ZMod q →+* F) (b : ℕ)
    (p : NestedZeroCheckStatement Φ K.TCom F n μ m₀ m₁ × LiftedWitness Φ μ n) :
    p ∈ relNestedZeroCheck Φ m₀ m₁ bound bDig K φF b ↔
      K.com p.2 = p.1.t ∧
      liftShort Φ bound bDig p.2 ∧
      CMlPolynomialEval.eval (hZero Φ m₀ φF b p.2) (Vector.ofFn p.1.τ₀) = 0 ∧
      CMlPolynomialEval.eval
          (hAlpha Φ m₁ φF b p.1.rlin p.1.α p.2) (Vector.ofFn p.1.τα) = 0 ∧
      bound ≤ p.1.rlin.bound := Iff.rfl

end ArkLib.Lattices.Ajtai.InnerOuter

#print axioms ArkLib.Lattices.Ajtai.InnerOuter.roundReduction_prover
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.honestComputeY_eq
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.roundDegAlpha_eq
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.wTableMleEval_eq_eval
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.cMultilinearExtension_eval_eq_evalMle
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.cEqualityPolynomial_eval
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.eval_lagrangeBasis
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.hypercubeSum_eq_sum
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.hypercubePoint_apply_lt
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.hypercubePoint_apply_ge
#print axioms ArkLib.Lattices.Ajtai.InnerOuter.mem_relNestedZeroCheck
