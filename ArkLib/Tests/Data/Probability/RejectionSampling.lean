/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (07b3d6675bd6e169f4265c808257a93bbfb675c7).
-/

import ArkLib.Extensions.Data.Probability.RejectionSampling

/-!
# Rejection sampling on a three-symbol alphabet

Only zero is rejected. Eight of the nine two-draw tapes succeed, four for each accepted answer.

Parts of this file were produced with OpenAI Codex.
-/

open RejectionSampling ProbabilityTheory

namespace RejectionSamplingTest

private abbrev accept (x : Fin 3) := x ≠ 0

private def one : Subtype accept := ⟨1, by decide⟩

private def two : Subtype accept := ⟨2, by decide⟩

private def early : Successful accept 2 := ⟨![1, 2], 0, by decide⟩

private def repeated : Successful accept 2 := ⟨![1, 1], 0, by decide⟩

private def late : Successful accept 2 := ⟨![0, 2], 1, by decide⟩

private instance : Nonempty (Successful accept 2) := ⟨early⟩

example : draw accept (![0, 0] : Fin 2 → Fin 3) = none := by decide
example : draw accept early.val = some one := by decide
example : draw accept late.val = some two := by decide
example : (replace early two).val 0 = 2 := by decide
example : (replace early two).val 1 = 2 := by decide
example : (replace repeated two).val 1 = 1 := by decide
example : (replace late one).val 0 = 0 := by decide
example : (replace late one).val 1 = 1 := by decide
example : ((splitEquiv one 2).symm (two, (splitEquiv one 2 late).2)).val 1 = 2 := by decide

example : program one (![0, 0] : Fin 2 → Fin 3) = none := by decide

/-- info: some [0, 2, 1] -/
#guard_msgs in
#eval (program two (![0, 1, 1] : Fin 3 → Fin 3)).map List.ofFn

private theorem failure :
    Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = none] = (1 : ENNReal) / 9 := by
  rw [prEvent_draw_eq_none, show Fintype.card {x // ¬ accept x} = 1 by decide,
    Fintype.card_fin, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  norm_num

example (P : (Fin 2 → Fin 3) → Prop) :
    Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[∃ u, program one t = some u ∧ P u] =
      Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[∃ i, accept (t i)] *
      Pr{let t ← $ᵗ (Fiber one 2)}[P t.val.val] :=
  prEvent_program one P

example (P : (Fin 2 → Fin 3) → Prop) :
    (∑' j : ℕ, ((1 : ENNReal) / 9) ^ j *
      Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[∃ u, program one t = some u ∧ P u]) =
      Pr{let t ← $ᵗ (Fiber one 2)}[P t.val.val] := by
  rw [← failure]
  exact tsum_prEvent_program one P

private theorem success :
    1 - Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = none] = (8 : ENNReal) / 9 := by
  rw [failure]
  apply ENNReal.sub_eq_of_eq_add (by finiteness)
  rw [← ENNReal.add_div, show (8 : ENNReal) + 1 = 9 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

example : (∑' j : ℕ, Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = none] ^ j) =
    (9 : ENNReal) / 8 := by
  rw [tsum_prEvent_draw_eq_none_pow, success, one_div, ENNReal.inv_div (by norm_num)
    (by norm_num)]

example : (∑' j : ℕ, (2 : ENNReal) *
    Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = none] ^ j) = (9 : ENNReal) / 4 := by
  rw [← Nat.cast_ofNat (R := ENNReal) (n := 2), tsum_draws_per_attempt, success,
    div_eq_mul_inv, ENNReal.inv_div (by norm_num) (by norm_num), Nat.cast_ofNat,
    show (8 : ENNReal) = 2 * 4 by norm_num, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

example (c : Subtype accept) : Fintype.card (Fiber c 2) = 4 := by
  have h := Fintype.card_congr (splitEquiv c 2)
  rw [Fintype.card_prod, show Fintype.card (Successful accept 2) = 8 by decide,
    show Fintype.card (Subtype accept) = 2 by decide] at h
  omega

example : Pr{let t ← $ᵗ (Successful accept 2)}[answer t = two] = (2 : ENNReal)⁻¹ := by
  rw [prEvent_answer_eq, show Fintype.card (Subtype accept) = 2 by decide]
  norm_num

example (P : (Fin 2 → Fin 3) → Prop) :
    Pr{let t ← $ᵗ (Successful accept 2)}[P (replace t one).val] =
      Pr{let t ← $ᵗ (Fiber one 2)}[P t.val.val] :=
  prEvent_replace one P

example : Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = some two] ≤
    1 / (2 : ENNReal) := by
  simpa only [show Fintype.card (Subtype accept) = 2 by decide, Nat.cast_ofNat] using
    prEvent_draw_eq_some_le (m := 2) two

example : (2 : ENNReal) * Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[draw accept t = some two] =
    Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[∃ j, accept (t j)] := by
  simpa only [show Fintype.card (Subtype accept) = 2 by decide, Nat.cast_ofNat] using
    card_mul_prEvent_draw_eq_some (m := 2) two

private instance : Nonempty (Subtype accept) := ⟨one⟩

example :
    Pr{let t ← $ᵗ (Fin 2 → Successful accept 2)}[(fun i ↦ answer (t i)) = fun _ ↦ one] =
      Pr{let d ← $ᵗ (Fin 2 → Subtype accept)}[d = fun _ ↦ one] :=
  prEvent_answer_tuple (P := fun _ : Fin 2 ↦ accept) (fun _ ↦ 2) (fun _ ↦ one)

example (P : (Fin 2 → Fin 2 → Fin 3) → Prop) :
    Pr{let t ← $ᵗ (Fin 2 → Successful accept 2)}[
      P fun i ↦ (replace (t i) one).val] =
    Pr{let t ← $ᵗ (Fin 2 → Fiber one 2)}[P fun i ↦ (t i).val.val] :=
  prEvent_replace_tuple (P := fun _ : Fin 2 ↦ accept) (fun _ ↦ 2) (fun _ ↦ one) P

example :
    Pr{let t ← $ᵗ (Fin 2 → Fin 2 → Fin 3)}[∀ i, ∃ j, accept (t i j)] =
      ∏ _ : Fin 2, Pr{let t ← $ᵗ (Fin 2 → Fin 3)}[∃ j, accept (t j)] :=
  prEvent_success_all (P := fun _ : Fin 2 ↦ accept) (fun _ ↦ 2)

private instance : Nonempty {x // ¬ accept x} := ⟨0, by decide⟩
private instance : Nonempty {t : Fin 2 → Fin 3 // draw accept t = none} :=
  ⟨![0, 0], by decide⟩

example (P : (Fin 2 → Fin 3) → Prop) :
    Pr{let t ← $ᵗ {t : Fin 2 → Fin 3 // draw accept t = none}}[P t.val] =
      Pr{let t ← $ᵗ (Fin 2 → {x // ¬ accept x})}[P (fun i ↦ (t i).val)] :=
  prEvent_rejected accept 2 P

/-- info: [0, 1] -/
#guard_msgs in
#eval List.ofFn (replace late one).val

end RejectionSamplingTest
