/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ConicGeneratorSharpness

/-!
# Characteristic-two boundary of the conic construction

The oddness restriction is necessary for this example: in characteristic two
all seeds are already bad for the base syndrome pair `(X²,Y²)`. Thus the base
and interleaved errors are both one. This is a field-uniform kernel proof,
not a small-field probe.
-/

namespace ConicGenerator
open Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Pure squares give the characteristic-two extremizer. -/
def squareStack : Fin 2 → Option F → Alphabet F :=
  ![lift (1, 0, 0), lift (0, 0, 1)]

theorem square_seed_bad (hchar : ringChar F = 2) (s : Option F) :
    genMCAEvent (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
      (radius F) squareStack s := by
  rw [event_iff_incidence]
  simp only [squareStack, Matrix.cons_val_zero, Matrix.cons_val_one,
    syndrome_lift]
  cases s with
  | none => exact ⟨none, by simp [ev, pairing], by simp [ev]⟩
  | some a =>
    obtain ⟨r, hr⟩ := FiniteField.isSquare_of_char_two hchar (-a)
    refine ⟨some r, ?_, Or.inr (by simp [ev])⟩
    simp only [ev, pairing]
    linear_combination -hr

/-- The characteristic-two base error is already maximal. -/
theorem eps_base_eq_one_of_char_two (hchar : ringChar F = 2) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
      (radius F) = 1 := by
  classical
  apply le_antisymm
  · have h := epsMCAGen_le_epsMCAGen_interleaved (code (F := F)) 2 generator (radius F)
    rw [eps_interleaved_eq_one] at h
    exact h
  · have h := le_iSup (fun u : Fin 2 → Option F → Alphabet F =>
        Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
          (code (F := F) : Set (Option F → Alphabet F)) (radius F) u s]) squareStack
    rw [Pr_uniform_eq_natCast_div] at h
    have hf : Finset.univ.filter (genMCAEvent (generator (F := F))
        (code (F := F) : Set (Option F → Alphabet F)) (radius F) squareStack) =
        Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact square_seed_bad hchar s
    rw [hf, Finset.card_univ, ENNReal.div_self (by simp) (by simp)] at h
    exact h

/-- Complete characteristic classification of the base error for this code. -/
theorem eps_base_characteristic_dichotomy :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
      (radius F) =
      if ringChar F = 2 then 1 else (Fintype.card F : ℝ≥0∞) / (Fintype.card F + 1) := by
  split_ifs with h
  · exact eps_base_eq_one_of_char_two h
  · apply eps_base_eq
    intro hz
    exact h (CharP.ringChar_of_prime_eq_zero Nat.prime_two hz)

#print axioms square_seed_bad
#print axioms eps_base_eq_one_of_char_two
#print axioms eps_base_characteristic_dichotomy
end ConicGenerator
