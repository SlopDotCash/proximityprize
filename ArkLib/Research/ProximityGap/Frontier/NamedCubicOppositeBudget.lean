/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.EquivFin

/-!
# Budgets for the partial opposite fibre in the named cubic construction

The tree census supplies the input size, the number of phases and the number
of opposite values. This file verifies the allocation and the numerical
implications. The tree recurrence and the construction of the messages are
separate written steps.
-/

namespace ProximityGap.NamedCubicOppositeBudget

open Finset

/-- Numerical conditions for the list construction. The first strict inequality
pays for the phase choice. The second preserves the advertised list size. -/
def Fits (p rate nquot t mass phases labels gain words errors : ℕ) : Prop :=
  let n := 2^30
  let h := n / nquot
  p / 2^128 < words ∧ phases * (words - 1) < mass ∧
    labels * gain ≤ h ∧ nquot * h = n ∧ 5 ≤ t ∧
    (t - 5) * h + (h - 1) < n / rate ∧
    t * h + (h - 1) + gain + errors = n

instance (p rate nquot t mass phases labels gain words errors : ℕ) :
    Decidable (Fits p rate nquot t mass phases labels gain words errors) := by
  unfold Fits
  dsimp
  infer_instance

/-- Pick the large phase and inject disjoint allocations for all opposite
labels into the reserved fibre. No distribution assumption on phases is used. -/
theorem allocate {p rate nquot t mass phases labels gain words errors : ℕ}
    (h : Fits p rate nquot t mass phases labels gain words errors)
    {S L B : Type*} [Fintype L] [Fintype B]
    (supports : Finset S) (phase : S → Fin phases)
    (hc : mass ≤ supports.card) (hl : Fintype.card L ≤ labels)
    (hb : 2^30 / nquot ≤ Fintype.card B) :
    ∃ j : Fin phases, p / 2^128 < words ∧
      words ≤ (supports.filter fun s => phase s = j).card ∧
      Nonempty (L × Fin gain ↪ B) := by
  obtain ⟨hbudget, hmass, hslots, _⟩ := h
  have hlt : (univ : Finset (Fin phases)).card * (words - 1) < supports.card := by
    rw [card_univ, Fintype.card_fin]
    exact hmass.trans_le hc
  obtain ⟨j, _, hj⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := phase) (fun _ _ => mem_univ _) hlt
  refine ⟨j, hbudget, by omega, Function.Embedding.nonempty_of_card_le ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ hl).trans (hslots.trans hb)

private def p₁ : ℕ := 365375409332725729550921208179070755120141565953
private def p₂ : ℕ := 730750818665451459101842416358141509841924915201

/-- Both benchmark primes at half rate. -/
theorem half :
    Fits p₁ 2 128 68 8590578192 8 3658 2293 1073822274 494925580 ∧
    Fits p₂ 2 128 68 17180366814 8 10259 817 2147545852 494927056 := by
  decide +kernel

/-- The finer phase count gives one more opposite site at half rate over the second prime. -/
theorem halfSecondPhase32 :
    Fits p₂ 2 128 68 4295241044 2 10246 818 2147620522 494927055 := by
  decide +kernel

/-- Both benchmark primes at eighth rate. -/
theorem eighth :
    Fits p₁ 8 256 36 68719497910 64 167182 25 1073742155 918552552 ∧
    Fits p₂ 8 256 36 137439067406 64 523468 8 2147485429 918552569 := by
  decide +kernel

#print axioms allocate
#print axioms half
#print axioms halfSecondPhase32
#print axioms eighth

end ProximityGap.NamedCubicOppositeBudget
