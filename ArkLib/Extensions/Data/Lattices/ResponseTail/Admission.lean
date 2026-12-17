/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/
module

public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.ProgramLogic.NotationCore

/-!
# Response admission from marginal bounds

Fix a transcript prefix and draw a challenge conditional on successful construction.
The same draw determines every response. Markov's inequality and a union bound give the
response and nonce failure bounds of [DBKVBGLZT26, Corollary K.10, (311), (312), (314),
(315)] without independence between responses.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M., Liu, F.,
    Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based Polynomial Commitment
    Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace ArkLib.Lattices

open OracleComp.ProgramLogic
open scoped ENNReal

variable {Ω R : Type}

/-- Every response must be encodable. Only the Euclidean responses must also meet
their inclusive squared-norm limits. -/
def responsesAdmitted (encodable : R → Ω → Prop) (euclidean : Finset R)
    (normSq : ↥euclidean → Ω → ℕ) (limit : ↥euclidean → ℕ) (z : Ω) : Prop :=
  (∀ r, encodable r z) ∧ ∀ r, normSq r z ≤ limit r

/-- An integer squared norm above its limit is at least the next integer.
This Markov bound also applies when the limit is zero. -/
theorem pr_normSq_gt_le (draw : ProbComp Ω) (normSq : Ω → ℕ) (limit : ℕ) {ε : ℝ≥0∞}
    (hmean : wp draw (fun z ↦ (normSq z : ℝ≥0∞)) ≤ limit * ε) :
    Pr{let z ← draw}[limit < normSq z] ≤ ε := by
  have h := markov_bound draw (fun z ↦ (normSq z : ℝ≥0∞)) ↑(limit + 1)
    (fun z ↦ limit < normSq z) (fun _ hz ↦ Nat.cast_le.mpr hz)
  apply (ENNReal.mul_le_mul_iff_right (by simp : (↑(limit + 1) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).mp
  exact h.trans (hmean.trans (mul_le_mul_left (Nat.cast_le.mpr (Nat.le_succ limit)) ε))

/-- Let `draw` be the challenge law conditional on successful construction. If the marginal
encoding and squared-norm budgets leave mass `p`, the response failure probability `q` is
at most `1 - p`. For construction success probability `a`, this bounds the nonce failure
expression `1 - a * (1 - q)` by `1 - a * p`. The expectation bound combines the mean
estimate and the choice of squared-norm limit. -/
theorem pr_response_failure_le [Fintype R] (draw : ProbComp Ω)
    (encodable : R → Ω → Prop) (euclidean : Finset R)
    (normSq : ↥euclidean → Ω → ℕ) (limit : ↥euclidean → ℕ)
    (εenc : R → ℝ≥0∞) (ε₂ : ↥euclidean → ℝ≥0∞) {p : ℝ≥0∞}
    (henc : ∀ r, Pr{let z ← draw}[¬ encodable r z] ≤ εenc r)
    (hmean : ∀ r, wp draw (fun z ↦ (normSq r z : ℝ≥0∞)) ≤ limit r * ε₂ r)
    (hbudget : (∑ r, εenc r) + (∑ r, ε₂ r) + p ≤ 1) :
    let q := Pr{let z ← draw}[¬ responsesAdmitted encodable euclidean normSq limit z]
    q ≤ 1 - p ∧ ∀ a : ℝ≥0∞, 1 - a * (1 - q) ≤ 1 - a * p := by
  have hbad : Pr{let z ← draw}[¬ responsesAdmitted encodable euclidean normSq limit z] ≤
      (∑ r, εenc r) + ∑ r, ε₂ r := by
    simp only [responsesAdmitted, not_and_or, not_forall, not_le]
    refine (prEvent_or_le draw _ _).trans (add_le_add ?_ ?_)
    · exact (prEvent_exists_le draw (fun r z ↦ ¬ encodable r z)).trans
        (Finset.sum_le_sum fun r _ ↦ henc r)
    · exact (prEvent_exists_le draw (fun r z ↦ limit r < normSq r z)).trans
        (Finset.sum_le_sum fun r _ ↦ pr_normSq_gt_le draw _ _ (hmean r))
  have h := (add_le_add_left hbad p).trans hbudget
  have hfin := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top h)
  refine ⟨ENNReal.le_sub_of_add_le_right hfin.2 h, fun a ↦ ?_⟩
  exact tsub_le_tsub_left (mul_le_mul_right (ENNReal.le_sub_of_add_le_left hfin.1 h) a) 1

end ArkLib.Lattices
