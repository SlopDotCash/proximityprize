/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nico Arqueros

Adapted from nicarq/ArkLib (07b3d6675bd6e169f4265c808257a93bbfb675c7).
-/
module

public import ArkLib.Data.Probability.Uniform
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Rejection sampling with a draw limit

A tape `Fin L → α` holds the decoded draws of one coordinate. On successful tapes,
`splitEquiv` separates the first accepted value from the tape obtained by replacing it
with a fixed accepted value. The two product marginals give the conditional laws of the
answer and the entire modified tape, including its unused suffix.

This covers the decoded draws of [DBKVBGLZT26, Lemmas 10.1 and 10.2].
The joint law allows a separate alphabet, filter and draw budget per coordinate.
For one coordinate, `program` takes a tape and a target answer. The uniform fiber sampler
serves only as a comparison law in `prEvent_program`. On independent uniform input tapes,
the retry series give the output law and the expected number of complete draws.
Bit encodings and their running time remain separate questions.

## References

* [Dao, Q., Bodaghi, O., Khajehpour, A., Vitto, G., Badakhshan, M., Georghiades, M.,
    Liu, F., Zhang, J., and Thaler, J., *Akita: A High-Performance Lattice-Based
    Polynomial Commitment Scheme*][DBKVBGLZT26]

Parts of this file were produced with OpenAI Codex.
-/

@[expose] public section

namespace RejectionSampling

variable {α : Type} (accept : α → Prop) [DecidablePred accept] {L : ℕ}

/-- A tape with at least one accepted draw. -/
abbrev Successful (L : ℕ) := {t : Fin L → α // ∃ i, accept (t i)}

variable {accept}

/-- Index of the first accepted draw, counting from zero. -/
def index (t : Successful accept L) : Fin L :=
  Fin.find (fun i ↦ accept (t.val i)) t.property

/-- The selected index has an accepted draw and a wholly rejected prefix. -/
theorem index_eq_iff (t : Successful accept L) (i : Fin L) :
    index t = i ↔ accept (t.val i) ∧ ∀ j < i, ¬ accept (t.val j) :=
  Fin.find_eq_iff t.property

/-- The first accepted value on a successful tape. -/
def answer (t : Successful accept L) : Subtype accept :=
  ⟨t.val (index t), Fin.find_spec t.property⟩

/-- Read the first accepted draw, returning `none` if all draws fail. -/
def draw (accept : α → Prop) [DecidablePred accept] (t : Fin L → α) :
    Option (Subtype accept) :=
  if h : ∃ i, accept (t i) then some (answer ⟨t, h⟩) else none

/-- On successful tapes the optional result contains exactly the first answer. -/
theorem draw_successful (t : Successful accept L) :
    draw accept t.val = some (answer t) := by
  rw [draw, dite_eq_left t.property]

/-- Failure means that each draw is rejected. -/
theorem draw_eq_none_iff (t : Fin L → α) :
    draw accept t = none ↔ ∀ i, ¬ accept (t i) := by
  simp [draw]

/-- Overwrite the first accepted draw with `c`, leaving every other draw untouched. -/
def replace (t : Successful accept L) (c : Subtype accept) : Successful accept L :=
  ⟨Function.update t.val (index t) c.val, index t, by simp [c.property]⟩

/-- Replacement leaves both the rejected prefix and the unused suffix unchanged. -/
theorem replace_apply_ne (t : Successful accept L) (c : Subtype accept) {i : Fin L}
    (h : i ≠ index t) : (replace t c).val i = t.val i :=
  Function.update_of_ne h _ _

/-- Replacement preserves the position of the first accepted draw. -/
theorem index_replace (t : Successful accept L) (c : Subtype accept) :
    index (replace t c) = index t := by
  apply (index_eq_iff _ _).mpr
  refine ⟨by simp [replace, c.property], fun j hj ↦ ?_⟩
  rw [replace_apply_ne t c hj.ne]
  exact Fin.find_min t.property hj

/-- Replacement forces the answer to `c`. -/
theorem answer_replace (t : Successful accept L) (c : Subtype accept) :
    answer (replace t c) = c := by
  apply Subtype.ext
  simp only [answer, index_replace]
  simp [replace]

/-- Only the last replacement affects the result. -/
theorem replace_replace (t : Successful accept L) (c d : Subtype accept) :
    replace (replace t c) d = replace t d := by
  apply Subtype.ext
  change Function.update _ (index (replace t c)) _ = _
  rw [index_replace]
  simp [replace]

/-- Restoring the original answer recovers the tape. -/
theorem replace_answer (t : Successful accept L) : replace t (answer t) = t := by
  apply Subtype.ext
  simp [replace, answer]

/-- Tapes conditioned on a prescribed first answer. -/
abbrev Fiber (c : Subtype accept) (L : ℕ) := {t : Successful accept L // answer t = c}

/-- A successful tape is uniquely determined by its answer and its replacement tape. -/
def splitEquiv (c : Subtype accept) (L : ℕ) :
    Successful accept L ≃ Subtype accept × Fiber c L where
  toFun t := (answer t, ⟨replace t c, answer_replace t c⟩)
  invFun p := replace p.2.val p.1
  left_inv t := (replace_replace t c (answer t)).trans (replace_answer t)
  right_inv p := by
    apply Prod.ext
    · exact answer_replace _ _
    · apply Subtype.ext
      change replace (replace p.2.val p.1) c = p.2.val
      rw [replace_replace]
      exact (congrArg (replace p.2.val) p.2.property.symm).trans (replace_answer _)

open ProbabilityTheory SampleableType

/-- A uniform tape fails with probability equal to the rejected fraction raised to `L`. -/
theorem prEvent_draw_eq_none (accept : α → Prop) [DecidablePred accept] (L : ℕ)
    [Fintype α] [SampleableType (Fin L → α)] :
    Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none] =
      ((Fintype.card {x // ¬ accept x} : ENNReal) / Fintype.card α) ^ L := by
  simp_rw [draw_eq_none_iff]
  rw [prEvent_uniformSample, ← Fintype.card_subtype,
    Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : Fin L ↦ fun x ↦ ¬ accept x)),
    Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.inv_pow, mul_pow]

variable (c : Subtype accept)

/-- The constant tape witnesses that conditioning on an accepted answer is possible. -/
instance instNonemptyFiber [NeZero L] : Nonempty (Fiber c L) := by
  let t : Successful accept L := ⟨fun _ ↦ c.val, 0, c.property⟩
  exact ⟨t, Subtype.ext rfl⟩

section Conditional

variable [SampleableType (Successful accept L)]

/-- Conditioned on success, the first answer is uniform on accepted values. -/
theorem prEvent_answer_eq [Fintype α] [NeZero L] :
    Pr{let t ← $ᵗ (Successful accept L)}[answer t = c] =
      (Fintype.card (Subtype accept) : ENNReal)⁻¹ := by
  let : Nonempty (Subtype accept) := ⟨c⟩
  exact (prEvent_uniformSample_equiv (splitEquiv c L) (fun p ↦ p.1 = c)).trans
    ((prEvent_uniformSample_fst (fun x ↦ x = c)).trans (prEvent_uniformSample_eq_singleton c))

/-- Replacing the first accepted draw on a uniform successful tape gives the exact law
of a uniform tape conditioned on answer `c`, for any event on the full tape. -/
theorem prEvent_replace [Finite α] [SampleableType (Fiber c L)]
    (P : (Fin L → α) → Prop) :
    Pr{let t ← $ᵗ (Successful accept L)}[P (replace t c).val] =
      Pr{let t ← $ᵗ (Fiber c L)}[P t.val.val] := by
  let : Nonempty (Subtype accept) := ⟨c⟩
  let := Fintype.ofFinite α
  exact (prEvent_uniformSample_equiv ((splitEquiv c L).trans (Equiv.prodComm _ _))
    (fun p ↦ P p.1.val.val)).trans
    (prEvent_uniformSample_fst (β := Subtype accept) (fun t : Fiber c L ↦ P t.val.val))

end Conditional

/-- One programming attempt returns the modified tape or fails if every draw is rejected. -/
def program (t : Fin L → α) : Option (Fin L → α) :=
  if h : ∃ i, accept (t i) then some (replace ⟨t, h⟩ c).val else none

/-- On a successful input, programming replaces just the first accepted draw. -/
theorem program_successful (t : Successful accept L) :
    program c t.val = some (replace t c).val := by
  rw [program, dite_eq_left t.property]

/-- Programming fails exactly when the original draw fails. -/
theorem program_eq_none_iff (t : Fin L → α) :
    program c t = none ↔ draw accept t = none := by
  simp [program, draw]

section Retry

variable [SampleableType (Fin L → α)]

/-- On a uniform input tape, the mass of each programmed event is its conditional
probability in the target fiber times the probability of finding an accepted draw. -/
theorem prEvent_program [Finite α] [SampleableType (Fiber c L)] (P : (Fin L → α) → Prop) :
    Pr{let t ← $ᵗ (Fin L → α)}[∃ u, program c t = some u ∧ P u] =
      Pr{let t ← $ᵗ (Fin L → α)}[∃ i, accept (t i)] *
      Pr{let t ← $ᵗ (Fiber c L)}[P t.val.val] := by
  classical
  let := Fintype.ofFinite α
  let : Nonempty (Successful accept L) :=
    Nonempty.map Subtype.val (SampleableType.nonempty (Fiber c L))
  let := SampleableType.ofFintype (Successful accept L)
  have he : {t : Successful accept L // P (replace t c).val} ≃
      {t : Fin L → α // ∃ u, program c t = some u ∧ P u} :=
    (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans <| Equiv.subtypeEquivRight fun t ↦ by
      by_cases h : ∃ i, accept (t i) <;> simp [program, h]
  rw [← prEvent_replace c P]
  simp only [prEvent_uniformSample, ← Fintype.card_subtype]
  rw [← Fintype.card_congr he, div_eq_mul_inv, div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_div_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- For independent attempts, term `j` counts `j` failures followed by a programmed
output satisfying `P`. Summing recovers the uniform law on the entire target fiber. -/
theorem tsum_prEvent_program [Finite α] [SampleableType (Fiber c L)] (P : (Fin L → α) → Prop) :
    (∑' j : ℕ, Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none] ^ j *
      Pr{let t ← $ᵗ (Fin L → α)}[∃ u, program c t = some u ∧ P u]) =
      Pr{let t ← $ᵗ (Fiber c L)}[P t.val.val] := by
  have hs : Pr{let t ← $ᵗ (Fin L → α)}[∃ i, accept (t i)] =
      1 - Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none] := by
    rw [← OracleComp.prEvent_not_eq_one_sub]
    simp [draw_eq_none_iff]
  obtain ⟨t⟩ := SampleableType.nonempty (Fiber c L)
  have hpos := (prEvent_uniformSample_pos_iff
    (fun u : Fin L → α ↦ ∃ i, accept (u i))).mpr ⟨t.val.val, t.val.property⟩
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, prEvent_program, ← hs,
    ENNReal.inv_mul_cancel_left hpos.ne' (prEvent_ne_top _)]

/-- The probability of needing attempt `j + 1` is the probability of `j` independent
failures. Summing these tails gives the expected number of attempts. -/
theorem tsum_prEvent_draw_eq_none_pow (accept : α → Prop) [DecidablePred accept] :
    (∑' j : ℕ, Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none] ^ j) =
      1 / (1 - Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none]) := by
  rw [ENNReal.tsum_geometric, one_div]

/-- Charging `L` complete draws for each independent attempt gives this tail sum. -/
theorem tsum_draws_per_attempt (accept : α → Prop) [DecidablePred accept] :
    (∑' j : ℕ, (L : ENNReal) * Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none] ^ j) =
      L / (1 - Pr{let t ← $ᵗ (Fin L → α)}[draw accept t = none]) := by
  rw [ENNReal.tsum_mul_left, tsum_prEvent_draw_eq_none_pow, one_div, div_eq_mul_inv]

end Retry

section Mass

variable {α : Type} {p : α → Prop} [DecidablePred p] {m : ℕ}

/-- Forget the success proof to view a conditioned tape as an event of the original draw. -/
def fiberEquiv (d : Subtype p) (m : ℕ) :
    Fiber d m ≃ {t : Fin m → α // draw p t = some d} where
  toFun t := ⟨t.val.val, by rw [draw_successful, t.property]⟩
  invFun t :=
    let h : ∃ i, p (t.val i) := by
      by_contra hn
      have he := t.property
      rw [draw, dite_eq_right hn] at he
      contradiction
    ⟨⟨t.val, h⟩, by
      have he := t.property
      rwa [draw, dite_eq_left h, Option.some.injEq] at he⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped ENNReal

variable [Fintype α] [SampleableType (Fin m → α)]

/-- The bias of the coin that keeps a prescribed answer equals the success
probability of the original tape, even with a zero draw limit. -/
theorem card_mul_prEvent_draw_eq_some (d : Subtype p) :
    (Fintype.card (Subtype p) : ℝ≥0∞) *
      Pr{let t ← $ᵗ (Fin m → α)}[draw p t = some d] =
    Pr{let t ← $ᵗ (Fin m → α)}[∃ i, p (t i)] := by
  classical
  have hc := Fintype.card_congr (splitEquiv d m)
  rw [Fintype.card_prod, Fintype.card_congr (fiberEquiv d m)] at hc
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample,
    ← Fintype.card_subtype, ← Fintype.card_subtype, ← show
      Fintype.card (Subtype p) * Fintype.card {t : Fin m → α // draw p t = some d} =
        Fintype.card (Successful p m) from hc.symm,
    Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

/-- The unconditional probability of each accepted value is at most the
reciprocal of the accepted alphabet size. -/
theorem prEvent_draw_eq_some_le (d : Subtype p) :
    Pr{let t ← $ᵗ (Fin m → α)}[draw p t = some d] ≤
      1 / (Fintype.card (Subtype p) : ℝ≥0∞) := by
  rw [ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inr ENNReal.one_ne_top),
    mul_comm, card_mul_prEvent_draw_eq_some]
  exact prEvent_le_one _

end Mass

section Tuple

variable {ι : Type} {A : ι → Type} {P : ∀ i, A i → Prop} (M : ι → ℕ)

/-- For independent tapes the probability of simultaneous success is the product
of the individual success probabilities. -/
theorem prEvent_success_all [Fintype ι] [∀ i, Finite (A i)]
    [SampleableType (∀ i, Fin (M i) → A i)] [∀ i, SampleableType (Fin (M i) → A i)] :
    Pr{let t ← $ᵗ (∀ i, Fin (M i) → A i)}[∀ i, ∃ j, P i (t i j)] =
      ∏ i, Pr{let t ← $ᵗ (Fin (M i) → A i)}[∃ j, P i (t j)] := by
  classical
  let : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite _
  simp only [prEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi
    (p := fun i (t : Fin (M i) → A i) ↦ ∃ j, P i (t j))),
    Fintype.card_pi, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod,
    ENNReal.prod_div_distrib_of_ne_top (fun _ _ ↦ ENNReal.natCast_ne_top _)]

variable [∀ i, DecidablePred (P i)] (D : ∀ i, Subtype (P i))

/-- Split a family of successful tapes at once. Each coordinate may have
its own alphabet, filter and draw limit. -/
def tupleEquiv :
    (∀ i, Successful (P i) (M i)) ≃ (∀ i, Fiber (D i) (M i)) × (∀ i, Subtype (P i)) where
  toFun g := (fun i ↦ (splitEquiv (D i) (M i) (g i)).2, fun i ↦ answer (g i))
  invFun y i := (splitEquiv (D i) (M i)).symm (y.2 i, y.1 i)
  left_inv g := by funext i; exact (splitEquiv (D i) (M i)).symm_apply_apply _
  right_inv y := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · exact congrArg Prod.snd ((splitEquiv (D i) (M i)).apply_symm_apply (y.2 i, y.1 i))
    · exact congrArg Prod.fst ((splitEquiv (D i) (M i)).apply_symm_apply (y.2 i, y.1 i))

/-- Given simultaneous success, the answer tuple is uniform on the product
of the accepted alphabets. -/
theorem prEvent_answer_tuple [SampleableType (∀ i, Successful (P i) (M i))]
    [SampleableType (∀ i, Subtype (P i))] [SampleableType (∀ i, Fiber (D i) (M i))] :
    Pr{let t ← $ᵗ (∀ i, Successful (P i) (M i))}[(fun i ↦ answer (t i)) = D] =
      Pr{let d ← $ᵗ (∀ i, Subtype (P i))}[d = D] :=
  (prEvent_uniformSample_equiv ((tupleEquiv M D).trans (Equiv.prodComm _ _))
    (fun z ↦ z.1 = D)).trans (prEvent_uniformSample_fst (fun d ↦ d = D))

/-- The programmed tapes have the joint law conditioned on the whole answer tuple.
An observable sees every draw, including unused draws. -/
theorem prEvent_replace_tuple [SampleableType (∀ i, Successful (P i) (M i))]
    [SampleableType (∀ i, Subtype (P i))] [SampleableType (∀ i, Fiber (D i) (M i))]
    (event : (∀ i, Fin (M i) → A i) → Prop) :
    Pr{let t ← $ᵗ (∀ i, Successful (P i) (M i))}[
        event (fun i ↦ (replace (t i) (D i)).val)] =
      Pr{let t ← $ᵗ (∀ i, Fiber (D i) (M i))}[event (fun i ↦ (t i).val.val)] :=
  (SampleableType.prEvent_uniformSample_equiv (tupleEquiv M D)
    (fun z ↦ event (fun i ↦ (z.1 i).val.val))).trans
    (SampleableType.prEvent_uniformSample_fst (β := ∀ i, Subtype (P i))
      (fun t : ∀ i, Fiber (D i) (M i) ↦ event (fun i ↦ (t i).val.val)))

end Tuple

/-- Conditioning on failure gives independent uniform rejected draws, provided
this event is possible. -/
theorem prEvent_rejected {α : Type} (p : α → Prop) [DecidablePred p] (m : ℕ)
    [SampleableType {t : Fin m → α // draw p t = none}]
    [SampleableType (Fin m → {x // ¬ p x})] (event : (Fin m → α) → Prop) :
    Pr{let t ← $ᵗ {t : Fin m → α // draw p t = none}}[event t.val] =
      Pr{let t ← $ᵗ (Fin m → {x // ¬ p x})}[event (fun i ↦ (t i).val)] :=
  SampleableType.prEvent_uniformSample_equiv
    ((Equiv.subtypeEquivRight fun t : Fin m → α ↦ draw_eq_none_iff (accept := p) t).trans
      (Equiv.subtypePiEquivPi (p := fun _ : Fin m ↦ fun x ↦ ¬ p x)))
    (fun t ↦ event (fun i ↦ (t i).val))

end RejectionSampling
