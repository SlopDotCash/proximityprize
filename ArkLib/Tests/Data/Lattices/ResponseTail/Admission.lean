/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (2aaefea460bb28c211da2976c1739ae6a6e44cad).
-/

import ArkLib.Extensions.Data.Lattices.ResponseTail.Admission
import ArkLib.Extensions.Data.Lattices.ResponseTail.Filtered
import VCVio.ProgramLogic.Unary.WP.LowerSpecs

/-!
# Response admission on a shared draw

Two responses fail encoding together on draw zero. The Euclidean response alone fails
its squared-norm check on draw one and meets its limit exactly on draw two.

Parts of this file were produced with OpenAI Codex.
-/

open ArkLib.Lattices OracleComp.ProgramLogic Real
open scoped ENNReal

private def encodable (_ : Bool) (z : Fin 8) : Prop := z ≠ 0

private def euclidean : Finset Bool := {true}

private def normSq (_ : ↥euclidean) (z : Fin 8) : ℕ :=
  if z = 1 then 2 else if z = 2 then 1 else 0

private def admitted := responsesAdmitted encodable euclidean normSq (fun _ ↦ 1)

example : ¬ admitted 0 := by
  intro h
  exact h.1 false rfl

example : ¬ admitted 1 := by
  intro h
  have := h.2 ⟨true, by simp [euclidean]⟩
  simp [normSq] at this

example : admitted 2 := by
  simp [admitted, responsesAdmitted, encodable, normSq]

example : Pr{let _ ← (pure () : ProbComp Unit)}[(0 : ℕ) < 0] ≤ 0 := by
  exact pr_normSq_gt_le (pure ()) (fun _ ↦ 0) 0 (by simp)

example :
    let q := Pr{let z ← $ᵗ (Fin 8)}[¬ admitted z]
    q ≤ 1 - ENNReal.ofReal (3 / 8) ∧
      1 - ENNReal.ofReal (1 / 2) * (1 - q) ≤
        1 - ENNReal.ofReal (1 / 2) * ENNReal.ofReal (3 / 8) := by
  have h := pr_response_failure_le ($ᵗ (Fin 8)) encodable euclidean normSq (fun _ ↦ 1)
    (fun _ ↦ ENNReal.ofReal (1 / 8)) (fun _ ↦ ENNReal.ofReal (3 / 8)) (p := ENNReal.ofReal (3 / 8))
  have henc : ∀ r, Pr{let z ← $ᵗ (Fin 8)}[¬ encodable r z] ≤ ENNReal.ofReal (1 / 8) := by
    intro r
    simp only [encodable, ne_eq, not_not]
    rw [SampleableType.prEvent_uniformSample_eq_singleton,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [one_div]
  have hmean : ∀ r, wp ($ᵗ (Fin 8)) (fun z ↦ (normSq r z : ℝ≥0∞)) ≤
      (↑(1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (3 / 8) := by
    intro r
    rw [wp, OracleComp.Lower.wp_uniformSample_eq_tsum (Fin 8), tsum_fintype,
      ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num [normSq, Fin.sum_univ_succ, Nat.card_eq_fintype_card]
  specialize h henc hmean (by
    rw [Fintype.sum_bool, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      show euclidean.card = 1 by decide, one_smul]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    norm_num)
  exact ⟨h.1, h.2 _⟩

example {S ι U : Type} [Fintype S] [Nonempty S] [Fintype ι] [DecidableEq ι] [Fintype U]
    (A : Finset (S × (ι → Bool))) [SampleableType ↥A] {ρ V t : ℝ} {p : ℝ≥0∞}
    (hρ : 0 < ρ) (hA : ρ * Fintype.card (S × (ι → Bool)) ≤ A.card)
    (a : S → U → ι → ℝ) (ha : ∀ x j, ∑ i, a x j i ^ 2 ≤ V) (hV : 0 < V) (ht : 0 ≤ t)
    (hbudget : ENNReal.ofReal (2 * Fintype.card U * exp (-(t ^ 2) / (2 * V)) / ρ) + p ≤ 1) :
    let fits := fun (_ : Unit) (z : ↥A) ↦ ∀ j, |signedSum (a z.val.1 j) z.val.2| ≤ t
    Pr{let z ← $ᵗ ↥A}[¬ responsesAdmitted fits ∅ (fun _ _ ↦ 0) (fun _ ↦ 0) z] ≤ 1 - p := by
  intro fits
  refine (pr_response_failure_le ($ᵗ ↥A) fits ∅ (fun _ _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ ENNReal.ofReal (2 * Fintype.card U * exp (-(t ^ 2) / (2 * V)) / ρ))
    (fun _ ↦ 0) (p := p) ?_ ?_ ?_).1
  · intro r
    simp only [fits, not_forall, not_le]
    exact pr_exists_abs_signedSum_gt_le_of_accepted A hρ hA a ha hV ht
  · intro r
    exact (Finset.notMem_empty _ r.property).elim
  · simpa using hbudget
