/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._S16L27PinnedMcaStage
import ArkLib.Research.ProximityGap.Frontier.ClassCapMixedChain

/-! # The pinned charge of a second-order separant chain

`chain_bound` is the pinned analogue of `ClassCapMixedChain.chain_bound`. Top-jet stages are
charged at their class cap, order `2`; every other stage is charged at its total jet degree,
orders `0` and `1` together. The price `k n / A` is replaced by any integer upper bound `Rc`, so
the resulting cap `pcost` is a natural number.
-/

set_option autoImplicit false

namespace ProximityGap.S16L27PinnedMca

open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Finset
open ClassCapMixedChain

/-- The integer pinned charge of a chain with class caps `C`. -/
def pcost (Rc h v e z : ℕ) (C : ℕ → ℕ) : ℕ :=
  (∑ i ∈ range e, embeddedDegree 2 (C (i + z) - (i + z)) h * Rc ^ 3) +
    ∑ t ∈ range (v + 1), (embeddedDegree 0 t h * Rc + embeddedDegree 1 t h * Rc ^ 2)

theorem embeddedDegree_mono (r : ℕ) {t t' : ℕ} (h : ℕ) (ht : t ≤ t') :
    embeddedDegree r t h ≤ embeddedDegree r t' h := by
  have hu : PinnedJetCuts.unitCost t ≤ PinnedJetCuts.unitCost t' :=
    max_le_max le_rfl (by omega)
  unfold embeddedDegree
  gcongr

theorem stageBound_le (r n k A : ℕ) {t t' h Rc : ℕ} (ht : t ≤ t') (hR : price n A k ≤ Rc) :
    stageBound r n k A t h ≤ ((embeddedDegree r t' h * Rc ^ (r + 1) : ℕ) : ℚ) := by
  unfold stageBound
  have hp : 0 ≤ price n A k := by unfold price; positivity
  push_cast
  exact mul_le_mul (by exact_mod_cast embeddedDegree_mono r h ht)
    (pow_le_pow_left₀ hp hR _) (pow_nonneg hp _) (Nat.cast_nonneg _)

open Classical in
/-- The pinned chain charge respects any supplied support-cap profile. -/
theorem chain_bound {R : Type*} [CommRing R]
    {Q term : DifferentialPolynomial R 2} {stages : List (SeparantStage R 2)}
    (hc : SeparantChain Q stages term) {n k A h Rc : ℕ} (hR : price n A k ≤ Rc) :
    ∀ (C : ℕ → ℕ) (v e z : ℕ), jetTotalDegree Q ≤ v → jetDegree Q (Fin.last 2) ≤ e →
      Stays Q C z →
      ∑ s ∈ stages.toFinset, stageBound s.2.val n k A (jetTotalDegree s.1) h ≤
        (pcost Rc h v e z C : ℚ) := by
  induction hc with
  | terminal =>
    intro C v e z _ _ _
    simp
  | @active Q tail term j _ hj next ih =>
    intro C v e z hv he hs
    have hdep : 0 < jetDegree Q j := (isHighestActiveJet_of_highestActiveJet_eq_some hj).1
    have ht : 0 < jetTotalDegree Q := hdep.trans_le (jetDegree_le_total _ _)
    have hlt := jetTotalDegree_separant_lt hdep
    have hnot : (Q, j) ∉ tail.toFinset := by
      intro hm
      exact (not_le.mpr hlt) (next.jetTotalDegree_le_of_mem (List.mem_toFinset.mp hm))
    rw [List.toFinset_cons, sum_insert hnot]
    obtain ⟨v, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    by_cases hj' : j = Fin.last 2
    · subst j
      obtain ⟨e, rfl⟩ : ∃ w, e = w + 1 := ⟨e - 1, by omega⟩
      have hsep : jetDegree (separant Q (Fin.last 2)) (Fin.last 2) ≤ e :=
        (jetDegree_separant_le_sub_one Q (Fin.last 2)).trans (by omega)
      have tail_le := ih C v e (z + 1) (by omega) hsep (hs.step _ _ (by simp))
      have hv' : jetTotalDegree Q ≤ C z - z := (jetTotalDegree_le_iff Q _).mpr
        fun u hu => Nat.le_sub_of_add_le (hs u hu z (by omega))
      have top := stageBound_le (Fin.last 2).val n k A (h := h) hv' hR
      have hstep : embeddedDegree 2 (C z - z) h * Rc ^ 3 + pcost Rc h v e (z + 1) C ≤
          pcost Rc h (v + 1) (e + 1) z C := by
        unfold pcost
        rw [sum_range_succ' (fun i => embeddedDegree 2 (C (i + z) - (i + z)) h * Rc ^ 3),
          sum_range_succ (fun t : ℕ => embeddedDegree 0 t h * Rc + embeddedDegree 1 t h * Rc ^ 2)
            (v + 1)]
        simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm 1 z]
        omega
      exact (add_le_add top tail_le).trans (by exact_mod_cast hstep)
    · have ho : j.val < 2 := Fin.val_lt_last hj'
      have tail_le := ih C v e z (by omega)
        ((jetDegree_separant_le Q j (Fin.last 2)).trans he) (hs.step _ _ (by rw [ite_eq_right hj']))
      have low : stageBound j.val n k A (jetTotalDegree Q) h ≤
          ((embeddedDegree 0 (v + 1) h * Rc + embeddedDegree 1 (v + 1) h * Rc ^ 2 : ℕ) : ℚ) := by
        refine (stageBound_le j.val n k A (h := h) hv hR).trans ?_
        apply Nat.cast_le.mpr
        rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
        · rw [h0]
          simp
        · rw [h1]
          exact Nat.le_add_left _ _
      have hstep : embeddedDegree 0 (v + 1) h * Rc + embeddedDegree 1 (v + 1) h * Rc ^ 2 +
          pcost Rc h v e z C = pcost Rc h (v + 1) e z C := by
        simp only [pcost, sum_range_succ
          (fun t : ℕ => embeddedDegree 0 t h * Rc + embeddedDegree 1 t h * Rc ^ 2) (v + 1)]
        omega
      exact (add_le_add low tail_le).trans (by exact_mod_cast hstep.le)

end ProximityGap.S16L27PinnedMca

#print axioms ProximityGap.S16L27PinnedMca.chain_bound
