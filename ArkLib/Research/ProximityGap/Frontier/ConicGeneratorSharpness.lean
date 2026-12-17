/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ArkLib.Research.ProximityGap.Frontier.ConicGeneratorCode

/-!
# Sharpness of Jo26 Theorem 4.2 at width two

For the conic code over every odd finite field of order `q`, the operational
base error is `q/(q+1)` and the width-two error is `1`. Thus arbitrary-seed
exactness fails at the first seed count beyond the small-seed theorem, and
the factor `(q+1)/q` is attained. This is a module-alphabet code, not a
Reed--Solomon production threshold result.
-/

set_option linter.unusedSectionVars false

namespace ConicGenerator
open Finset Code ProximityGap.Jo26Gen
open scoped BigOperators NNReal ENNReal ProbabilityTheory

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The two syndrome columns are `(X²,XY)` and `(XY,Y²)`. -/
def interleavedStack : Fin 2 → Option F → Fin 2 → Alphabet F :=
  fun j i k => lift (if j = 0 then (if k = 0 then (1, 0, 0) else (0, 1, 0))
    else (if k = 0 then (0, 1, 0) else (0, 0, 1))) i

lemma combination_column (U : Fin 2 → Option F → Fin 2 → Alphabet F)
    (s i : Option F) (k : Fin 2) :
    genComb generator U s i k = genComb generator (fun j i => U j i k) s i := by
  simp [genComb, Fin.sum_univ_two]

lemma interleaved_column_vanish (s : Option F) (k : Fin 2) :
    ev s (syndrome (genComb generator (fun j i => interleavedStack j i k) s)) = 0 := by
  rw [ev_comb]
  cases s <;> fin_cases k <;> simp [interleavedStack, syndrome_lift, ev, pairing]
  ring

/-- Every seed is bad on the same one-site-deleted support for both columns.
No odd-characteristic assumption is needed for this lower witness. -/
theorem interleaved_seed_bad (s : Option F) :
    genMCAEvent (generator (F := F))
      ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2))
      (radius F) interleavedStack s := by
  classical
  have hex : ∀ k : Fin 2, ∃ w ∈ code (F := F),
      ∀ i ∈ Finset.univ.erase s,
        w i = genComb generator (fun j i => interleavedStack j i k) s i := by
    intro k
    apply (agrees_erase_iff _ s).mpr
    exact interleaved_column_vanish s k
  choose w hw hag using hex
  refine ⟨Finset.univ.erase s, erase_size s, ?_, ?_⟩
  · refine ⟨fun i k => w k i, hw, ?_⟩
    intro i hi
    funext k
    rw [combination_column]
    exact hag k i hi
  · rintro ⟨V, hV, hVag⟩
    have hz (j k : Fin 2) : ev s (syndrome (fun i => interleavedStack j i k)) = 0 := by
      apply (agrees_erase_iff _ s).mp
      refine ⟨fun i => V j i k, hV j k, ?_⟩
      intro i hi
      exact congrFun (hVag i hi j) k
    cases s with
    | none => simpa [interleavedStack, ev] using hz 0 0
    | some t => simpa [interleavedStack, ev] using hz 1 1

/-- Exact base operational error, a worst case over *all* input stacks. -/
theorem eps_base_eq (hodd : (2 : F) ≠ 0) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
      (radius F) = (Fintype.card F : ℝ≥0∞) / (Fintype.card F + 1) := by
  classical
  apply le_antisymm
  · unfold epsMCAGen
    refine iSup_le fun u => ?_
    rw [Pr_uniform_eq_natCast_div, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (base_count_le hodd u)) _
  · have h := le_iSup (fun u : Fin 2 → Option F → Alphabet F =>
        Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
          (code (F := F) : Set (Option F → Alphabet F)) (radius F) u s]) baseStack
    rw [Pr_uniform_eq_natCast_div, base_count_eq, Fintype.card_option,
      Nat.cast_add, Nat.cast_one] at h
    exact h

/-- Exact interleaved operational error. -/
theorem eps_interleaved_eq_one :
    epsMCAGen (generator (F := F))
      ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) = 1 := by
  classical
  apply le_antisymm
  · unfold epsMCAGen
    refine iSup_le fun u => ?_
    rw [Pr_uniform_eq_natCast_div]
    apply (ENNReal.div_le_iff (by simp) (by simp)).mpr
    simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr (Finset.card_filter_le (s := Finset.univ)
      (p := genMCAEvent (generator (F := F)) ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2))
        (radius F) u))
  · have h := le_iSup (fun u : Fin 2 → Option F → Fin 2 → Alphabet F =>
        Pr_{let s ← $ᵖ (Option F)}[genMCAEvent (generator (F := F))
          ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) u s])
        interleavedStack
    rw [Pr_uniform_eq_natCast_div] at h
    have hf : Finset.univ.filter (genMCAEvent (generator (F := F))
        ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2))
        (radius F) interleavedStack) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact interleaved_seed_bad s
    rw [hf, Finset.card_univ, ENNReal.div_self (by simp) (by simp)] at h
    exact h

/-- Strict failure of arbitrary-seed interleaving exactness. -/
theorem eps_strict (hodd : (2 : F) ≠ 0) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F)) (radius F) <
      epsMCAGen (generator (F := F))
        ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) := by
  rw [eps_base_eq hodd, eps_interleaved_eq_one]
  rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
  exact ENNReal.lt_add_right (by simp) (by simp)

/-- The exact width-two factor `(q+1)/q` is attained. -/
theorem sharp_factor (hodd : (2 : F) ≠ 0) :
    epsMCAGen (generator (F := F))
      ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) =
      ((Fintype.card F + 1 : ℝ≥0∞) / Fintype.card F) *
        epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
          (radius F) := by
  rw [eps_base_eq hodd, eps_interleaved_eq_one,
    ENNReal.div_mul_div_cancel (by simp) (by simp),
    ENNReal.div_self (by positivity) (by simp)]

/-- The literal natural-subtraction factor from Jo26 Theorem 4.2 at `s=2`. -/
lemma width_two_factor :
    ((Fintype.card F ^ 2 - 1 : ℕ) : ℝ≥0∞) /
      ((Fintype.card F ^ 2 - Fintype.card F ^ (2 - 1) : ℕ) : ℝ≥0∞) =
      (Fintype.card F + 1 : ℝ≥0∞) / Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hnum : Fintype.card F ^ 2 - 1 =
      (Fintype.card F - 1) * (Fintype.card F + 1) := by
    have hh : Fintype.card F - 1 + 1 = Fintype.card F := by omega
    have hh2 := Nat.sub_add_cancel (show 1 ≤ Fintype.card F ^ 2 by nlinarith)
    nlinarith
  have hden : Fintype.card F ^ 2 - Fintype.card F ^ (2 - 1) =
      (Fintype.card F - 1) * Fintype.card F := by
    simp only [Nat.reduceSub, pow_one]
    have hh : Fintype.card F - 1 + 1 = Fintype.card F := by omega
    have hh2 := Nat.sub_add_cancel (show Fintype.card F ≤ Fintype.card F ^ 2 by nlinarith)
    nlinarith
  rw [hnum, hden]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply ENNReal.mul_div_mul_left
  · exact_mod_cast (show Fintype.card F - 1 ≠ 0 by omega)
  · simp

/-- Jo26 Theorem 4.2 holds with equality in this example. -/
theorem jo26_theorem42_equality (hodd : (2 : F) ≠ 0) :
    epsMCAGen (generator (F := F))
      ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) =
      ((Fintype.card F ^ 2 - 1 : ℕ) : ℝ≥0∞) /
        ((Fintype.card F ^ 2 - Fintype.card F ^ (2 - 1) : ℕ) : ℝ≥0∞) *
        epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
          (radius F) := by
  rw [width_two_factor]
  exact sharp_factor hodd

/-- Odd cardinality supplies the only characteristic hypothesis. -/
lemma two_ne_zero_of_odd_card (hodd : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro hz
  have hc : ringChar F = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two hz
  have he := FiniteField.even_card_of_char_two hc
  have ho := Nat.odd_iff.mp hodd
  omega

/-- End-to-end result quantified by odd field order, including extension fields. -/
theorem sharpness_of_odd_card (hodd : Odd (Fintype.card F)) :
    epsMCAGen (generator (F := F)) (code (F := F) : Set (Option F → Alphabet F))
        (radius F) = (Fintype.card F : ℝ≥0∞) / (Fintype.card F + 1) ∧
    epsMCAGen (generator (F := F))
      ((code (F := F) : Set (Option F → Alphabet F))^⋈ (Fin 2)) (radius F) = 1 :=
  ⟨eps_base_eq (two_ne_zero_of_odd_card hodd), eps_interleaved_eq_one⟩

#print axioms sharpness_of_odd_card
#print axioms eps_strict
#print axioms sharp_factor
#print axioms jo26_theorem42_equality
#print axioms interleaved_seed_bad
#print axioms eps_base_eq
#print axioms eps_interleaved_eq_one
end ConicGenerator
