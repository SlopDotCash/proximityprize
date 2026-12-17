/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctPositive
import ArkLib.Research.ProximityGap.Frontier._R16LegendreCosetFace

/-!
# Recovering rectangle sums from complete cubic traces modulo eight

For primes congruent to one modulo four, the residue records the majority
edge sign on a triple. For a fixed row this makes the residue graph on the
columns a split graph. Its clique number recovers the row sum up to one
after centering. The column set may meet the row set.
-/

namespace ProximityGap.PaleyDistinctPositive

open Finset ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

variable {p : ℕ} [Fact p.Prime]

/-- Complete signed cubic sum, including all three zero positions. -/
def cubic (i j k : ZMod p) : ℤ :=
  ∑ x, paley x i * paley x j * paley x k

private theorem symm_sign (hp : p % 4 = 1) (i j : ZMod p) : paley i j = paley j i := by
  have h : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    decide
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, one_mul]

private theorem dich {i j : ZMod p} (h : i ≠ j) : paley i j = 1 ∨ paley i j = -1 :=
  quadraticChar_dichotomy (sub_ne_zero.mpr h)

private theorem first (hp : p % 4 = 1) (i : ZMod p) : ∑ x, paley x i = 0 := by
  unfold paley
  refine Eq.trans ((Equiv.subRight i).bijective.sum_comp (quadraticChar (ZMod p))) ?_
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)

private theorem second (hp : p % 4 = 1) {i j : ZMod p} (h : i ≠ j) :
    ∑ x, paley x i * paley x j = -1 := by
  refine Eq.trans ?_ (quadraticChar_two_point (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) (sub_ne_zero.mpr h))
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun x => ?_
  simp only [paley, Equiv.subRight_apply, show x-i+(i-j) = x-j by ring]

private def pole (i j k : ZMod p) : ℤ := (1+paley i j)*(1+paley i k)

private theorem poles (hp : p % 4 = 1) {i j k : ZMod p} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    8 ∣ (p : ℤ) - 3 + cubic i j k - pole i j k - pole j i k - pole k i j := by
  let f (x : ZMod p) := (1+paley x i)*(1+paley x j)*(1+paley x k)
  have e : ∑ x, f x = (p : ℤ) - 3 + cubic i j k := by
    have expand (x : ZMod p) : f x =
        1 + paley x i + paley x j + paley x k +
        paley x i * paley x j + paley x i * paley x k + paley x j * paley x k +
        paley x i * paley x j * paley x k := by unfold f; ring
    simp only [expand, sum_add_distrib, first hp, second hp hij, second hp hik,
      second hp hjk, sum_const, card_univ, ZMod.card, nsmul_eq_mul, cubic]
    ring
  rw [← e]
  have a (u : ZMod p) (v : ℤ) : v = ∑ x : ZMod p, if x = u then v else 0 := by simp
  rw [a i (pole i j k), a j (pole j i k), a k (pole k i j)]
  simp only [← sum_sub_distrib]
  apply dvd_sum
  intro x _
  by_cases hi : x = i
  · subst x
    simp [f, pole, hij, hik, paley]
  by_cases hj : x = j
  · subst x
    simp [f, pole, hij.symm, hjk, paley]
  by_cases hk : x = k
  · subst x
    simp [f, pole, hik.symm, hjk.symm, paley]
  simp only [ite_eq_right hi, ite_eq_right hj, ite_eq_right hk, sub_zero, f]
  rcases dich hi with h|h <;> rcases dich hj with g|g <;> rcases dich hk with r|r <;>
    rw [h,g,r] <;> norm_num

/-- The majority sign is determined by a single bit of the complete trace. -/
theorem cubic_mod_eight (hp : p % 4 = 1) {i j k : ZMod p} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    ((p : ℤ) - 3 + cubic i j k) % 8 = 4 ↔ 0 < paley i j + paley i k + paley j k := by
  have h := poles hp hij hik hjk
  unfold pole at h
  rw [symm_sign hp j i, symm_sign hp k i, symm_sign hp k j] at h
  rcases dich hij with a|a <;> rcases dich hik with b|b <;> rcases dich hjk with c|c <;>
    rw [a,b,c] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- Largest clique on the punctured column set in the graph of cubic residues. -/
def traceClique (B : Finset (ZMod p)) (i : ZMod p) : ℕ :=
  ((B.erase i).powerset.filter (fun U => ∀ j ∈ U, ∀ k ∈ U, j ≠ k →
    ((p : ℤ) - 3 + cubic i j k) % 8 = 4)).sup Finset.card

/-- Positive neighbors form a clique. At most one other vertex fits in any clique. -/
theorem positive_degree_le_clique_le_succ (hp : p % 4 = 1) (B : Finset (ZMod p))
    (i : ZMod p) :
    let N := (B.erase i).filter (fun j => paley i j = 1)
    N.card ≤ traceClique B i ∧ traceClique B i ≤ N.card + 1 := by
  let N := (B.erase i).filter (fun j => paley i j = 1)
  change N.card ≤ _ ∧ _ ≤ N.card + 1
  unfold traceClique
  constructor
  · apply le_sup (b := N)
    refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), ?_⟩
    intro j hj k hk hjk
    obtain ⟨hj', h₁⟩ := mem_filter.mp hj
    obtain ⟨hk', h₂⟩ := mem_filter.mp hk
    apply (cubic_mod_eight hp (mem_erase.mp hj').1.symm (mem_erase.mp hk').1.symm hjk).mpr
    rcases dich hjk with h|h <;> omega
  · apply Finset.sup_le_iff.mpr
    intro U hU
    obtain ⟨hsub, hcl⟩ := mem_filter.mp hU
    have hsub' := mem_powerset.mp hsub
    have hn (j : ZMod p) (hj : j ∈ U \ N) : i ≠ j ∧ paley i j = -1 := by
      obtain ⟨hj₁,hj₂⟩ := mem_sdiff.mp hj
      have hij := (mem_erase.mp (hsub' hj₁)).1.symm
      exact ⟨hij, (dich hij).resolve_left fun he => hj₂ (mem_filter.mpr ⟨hsub' hj₁,he⟩)⟩
    have hs : (U \ N).card ≤ 1 := by
      refine card_le_one.mpr fun j hj k hk => ?_
      by_contra hjk
      obtain ⟨hij,h₁⟩ := hn j hj
      obtain ⟨hik,h₂⟩ := hn k hk
      have h := (cubic_mod_eight hp hij hik hjk).mp
        (hcl j (mem_sdiff.mp hj).1 k (mem_sdiff.mp hk).1 hjk)
      rcases dich hjk with e|e <;> omega
    exact (card_le_card_sdiff_add_card (s := U) (t := N)).trans (by omega)

/-- Centered statistic computed without the original rectangle entries. -/
def traceBias (B : Finset (ZMod p)) (i : ZMod p) : ℤ :=
  2 * (traceClique B i : ℤ) - (B.erase i).card - 1

/-- Centering halfway between the two possible degrees loses at most one per row. -/
theorem row_trace_error (hp : p % 4 = 1) (B : Finset (ZMod p)) (i : ZMod p) :
    |(∑ j ∈ B, paley i j) - traceBias B i| ≤ 1 := by
  have erase : (∑ j ∈ B, paley i j) = ∑ j ∈ B.erase i, paley i j := by
    by_cases hi : i ∈ B
    · rw [sum_erase_eq_sub hi]; simp [paley]
    · rw [erase_eq_of_notMem hi]
  have count : (∑ j ∈ B.erase i, paley i j) =
      2 * (((B.erase i).filter fun j => paley i j = 1).card : ℤ) - (B.erase i).card := by
    calc
      _ = ∑ j ∈ B.erase i, ((if paley i j = 1 then (2:ℤ) else 0) - 1) := by
        refine sum_congr rfl fun j hj => ?_
        rcases dich (mem_erase.mp hj).1.symm with h|h <;> norm_num [h]
      _ = _ := by rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const]; simp; ring
  have hc := positive_degree_le_clique_le_succ hp B i
  dsimp only at hc
  rw [erase, count, traceBias, abs_le]
  omega

/-- The discrepancy of arbitrary overlapping sets is recovered to additive
error at most the number of rows. -/
theorem rectangle_trace_error (hp : p % 4 = 1) (A B : Finset (ZMod p)) :
    |(∑ i ∈ A, ∑ j ∈ B, quadraticChar (ZMod p) (i-j)) -
      ∑ i ∈ A, traceBias B i| ≤ (A.card : ℤ) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa [paley] using sum_le_sum (s := A) (fun i _ => row_trace_error hp B i)

#print axioms cubic_mod_eight
#print axioms positive_degree_le_clique_le_succ
#print axioms row_trace_error
#print axioms rectangle_trace_error

end ProximityGap.PaleyDistinctPositive
