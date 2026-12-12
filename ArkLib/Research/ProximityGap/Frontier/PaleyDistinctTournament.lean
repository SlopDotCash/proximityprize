/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyDistinctCubic

/-!
# Exact recovery of Paley signs from complete cubic sums

The tournament case uses common neighbors in a graph of directed cycles.
An edge of known sign supplies an orientation. In the symmetric case a
complete majority vote recovers each sign directly. Both methods use the
whole field as auxiliary labels, even for a sparse input rectangle.
-/

namespace ProximityGap.PaleyDistinctTournament

open Finset ProximityGap.PaleyDistinctPositive ArkLib.ProximityGap.Frontier.R16LegendreCosetFace

variable {p : ℕ} [Fact p.Prime]

private theorem skew (hp : p % 4 = 3) (i j : ZMod p) : paley i j = -paley j i := by
  have h : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    simp
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, neg_one_mul]

private theorem diag (i : ZMod p) : paley i i = 0 := by simp [paley]

private theorem dich {i j : ZMod p} (h : i ≠ j) : paley i j = 1 ∨ paley i j = -1 :=
  quadraticChar_dichotomy (sub_ne_zero.mpr h)

private theorem first (hp : p ≠ 2) (i : ZMod p) : ∑ x, paley x i = 0 := by
  unfold paley
  refine Eq.trans ((Equiv.subRight i).bijective.sum_comp (quadraticChar (ZMod p))) ?_
  exact quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)

private theorem second (hp : p ≠ 2) {i j : ZMod p} (h : i ≠ j) :
    ∑ x, paley x i * paley x j = -1 := by
  refine Eq.trans ?_ (quadraticChar_two_point (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega) (sub_ne_zero.mpr h))
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun x => ?_
  simp only [paley, Equiv.subRight_apply, show x-i+(i-j) = x-j by ring]

private def pole (i j k : ZMod p) : ℤ := (1+paley i j)*(1+paley i k)

private theorem poles (hp : p ≠ 2) {i j k : ZMod p} (hij : i ≠ j)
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

/-- Test for a directed triangle, requiring all three labels to be distinct. -/
def cycle (i j k : ZMod p) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ ((p : ℤ) - 3 + cubic i j k) % 8 = 0

instance (i j k : ZMod p) : Decidable (cycle i j k) := by unfold cycle; infer_instance

/-- The residue vanishes exactly on cyclic triples in the tournament. -/
theorem cycle_iff (hp : p % 4 = 3) {i j k : ZMod p} (hij : i ≠ j) :
    cycle i j k ↔ paley k i = paley i j ∧ paley k j = -paley i j := by
  by_cases hik : i = k
  · subst k
    rcases dich hij with h|h <;> simp [cycle, diag, h]
  by_cases hjk : j = k
  · subst k
    rcases dich hij with h|h <;> simp [cycle, diag, h]
  have h := poles (by omega) hij hik hjk
  unfold pole at h
  rw [skew hp j i, skew hp i k, skew hp j k] at h
  simp only [cycle, hij, hik, hjk, ne_eq, not_false_eq_true, true_and]
  rcases dich hij with a|a <;> rcases dich (Ne.symm hik) with b|b <;>
    rcases dich (Ne.symm hjk) with c|c <;> rw [a,b,c] at h ⊢ <;>
      norm_num at h ⊢ <;> omega

private def weight (i j x : ZMod p) : ℤ :=
  (1 + paley i j * paley x i) * (1 - paley i j * paley x j)

private theorem mass (hp : p % 4 = 3) {i j : ZMod p} (hij : i ≠ j) :
    ∑ x, weight i j x = (p : ℤ) + 1 := by
  have h2 : paley i j ^ 2 = 1 := quadraticChar_sq_one (sub_ne_zero.mpr hij)
  have e (x : ZMod p) : weight i j x = 1 + paley i j * paley x i -
      paley i j * paley x j - paley x i * paley x j := by
    unfold weight
    linear_combination -(paley x i * paley x j) * h2
  have h : p ≠ 2 := by omega
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, first h, second h hij,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

private theorem weight_eq (hp : p % 4 = 3) {i j : ZMod p} (hij : i ≠ j) (x : ZMod p) :
    weight i j x = if cycle i j x then 4 else 0 := by
  unfold weight
  simp only [cycle_iff hp hij]
  by_cases hx : x = i
  · subst x
    rcases dich hij with h|h <;> norm_num [h, diag]
  by_cases hy : x = j
  · subst x
    rw [skew hp j i, diag]
    rcases dich hij with h|h <;> norm_num [h]
  rcases dich hij with a|a <;> rcases dich hx with b|b <;>
    rcases dich hy with c|c <;> norm_num [a,b,c]

/-- The cycle graph at a fixed vertex is regular of degree (p+1)/4. -/
theorem cycle_degree (hp : p % 4 = 3) {i j : ZMod p} (hij : i ≠ j) :
    4 * ((univ.filter (fun x => cycle i j x)).card : ℤ) = (p : ℤ) + 1 := by
  rw [← mass hp hij]
  simp only [weight_eq hp hij, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- Equal incident signs are equivalent to sharing a cycle neighbor. The
auxiliary label ranges over the full field and can be outside the cut. -/
theorem common_cycle_iff (hp : p % 4 = 3) {i j k : ZMod p} (hij : i ≠ j) (hik : i ≠ k) :
    (∃ x, cycle i j x ∧ cycle i k x) ↔ paley i j = paley i k := by
  constructor
  · rintro ⟨x,hj,hk⟩
    exact ((cycle_iff hp hij).mp hj).1.symm.trans ((cycle_iff hp hik).mp hk).1
  intro he
  by_contra! h
  have bound (x : ZMod p) :
      weight i j x + weight i k x ≤ 2 + 2 * paley i j * paley x i := by
    rw [weight_eq hp hij, weight_eq hp hik]
    by_cases hj : cycle i j x
    · rw [ite_eq_left hj, ite_eq_right (h x hj), ((cycle_iff hp hij).mp hj).1]
      rcases dich hij with a|a <;> norm_num [a]
    by_cases hk : cycle i k x
    · rw [ite_eq_right hj, ite_eq_left hk, ((cycle_iff hp hik).mp hk).1, ← he]
      rcases dich hij with a|a <;> norm_num [a]
    rw [ite_eq_right hj, ite_eq_right hk]
    by_cases hx : x = i
    · subst x; norm_num [diag]
    rcases dich hij with a|a <;> rcases dich hx with b|b <;> norm_num [a,b]
  have hh := sum_le_sum (s := univ) fun x _ => bound x
  have ho : p ≠ 2 := by omega
  rw [sum_add_distrib, mass hp hij, mass hp hik, sum_add_distrib, ← mul_sum, first ho,
    sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hh
  omega

/-- Recover orientation by using the known edge from i to i minus one. -/
def tournamentSign (i j : ZMod p) : ℤ :=
  if i = j then 0 else if ∃ x, cycle i j x ∧ cycle i (i-1) x then 1 else -1

theorem tournament_recovery (hp : p % 4 = 3) (i j : ZMod p) :
    tournamentSign i j = paley i j := by
  by_cases hij : i = j
  · subst j; simp [tournamentSign, diag]
  have h : i ≠ i-1 := by
    intro he
    have hz : (1 : ZMod p) = 0 := by calc
      1 = i - (i-1) := by ring
      _ = 0 := by rw [← he]; simp
    exact one_ne_zero hz
  have h1 : paley i (i-1) = 1 := by simp [paley]
  simp only [tournamentSign, ite_eq_right hij, common_cycle_iff hp hij h, h1]
  rcases dich hij with e|e <;> norm_num [e]

/-- A positive vote means a positive majority on the triple. Ignore repeated labels. -/
def vote (i j k : ZMod p) : ℤ :=
  if k = i ∨ k = j then 0 else if ((p : ℤ)-3+cubic i j k) % 8 = 4 then 1 else -1

private theorem symmetric (hp : p % 4 = 1) (i j : ZMod p) : paley i j = paley j i := by
  have h : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    decide
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, one_mul]

private theorem vote_eq (hp : p % 4 = 1) {i j : ZMod p} (hij : i ≠ j) (k : ZMod p) :
    2 * vote i j k = paley i j + paley k i + paley k j -
      paley i j * (paley k i * paley k j) -
      (if k = i then 2 * paley i j else 0) - (if k = j then 2 * paley i j else 0) := by
  by_cases hi : k = i
  · subst k; simp [vote, diag, hij]; ring
  by_cases hj : k = j
  · subst k; simp [vote, diag, hij.symm, symmetric hp j i]; ring
  simp only [vote, hi, hj, or_self, ite_false, cubic_mod_eight hp hij (Ne.symm hi) (Ne.symm hj)]
  rw [symmetric hp i k, symmetric hp j k]
  rcases dich hij with a|a <;> rcases dich hi with b|b <;> rcases dich hj with c|c <;>
    norm_num [a,b,c]

/-- Summing the votes on all third labels gives a fixed multiple of the edge sign. -/
theorem vote_sum (hp : p % 4 = 1) {i j : ZMod p} (hij : i ≠ j) :
    2 * (∑ k, vote i j k) = ((p : ℤ)-3)*paley i j := by
  have ho : p ≠ 2 := by omega
  rw [mul_sum]
  simp only [vote_eq hp hij, sum_sub_distrib, sum_add_distrib, ← mul_sum, first ho,
    second ho hij, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_ite_eq', mem_univ, ite_true]
  ring

/-- Decode an entry using complete cubic residues alone, in either prime class. -/
def decodedSign (i j : ZMod p) : ℤ :=
  if p % 4 = 3 then tournamentSign i j
  else if i = j then 0 else if 0 < ∑ k, vote i j k then 1 else -1

/-- Exact entrywise decoding for every odd prime. -/
theorem decodedSign_eq (hp : p ≠ 2) (i j : ZMod p) :
    decodedSign i j = quadraticChar (ZMod p) (i-j) := by
  have h := (Fact.out : p.Prime).odd_of_ne_two hp
  have h2 := (Fact.out : p.Prime).two_le
  unfold decodedSign
  by_cases h3 : p % 4 = 3
  · rw [ite_eq_left h3]; exact tournament_recovery h3 i j
  have h1 : p % 4 = 1 := by obtain ⟨d,hd⟩ := h; omega
  rw [ite_eq_right h3]
  by_cases hij : i = j
  · subst j; simp
  rw [ite_eq_right hij]
  change _ = paley i j
  have hv := vote_sum h1 hij
  rcases dich hij with he|he <;> rw [he] at hv ⊢ <;> split <;> omega

/-- The same decoder handles arbitrary overlapping rectangles. -/
theorem rectangle_recovery (hp : p ≠ 2) (A B : Finset (ZMod p)) :
    (∑ i ∈ A, ∑ j ∈ B, decodedSign i j) =
      ∑ i ∈ A, ∑ j ∈ B, quadraticChar (ZMod p) (i-j) := by
  simp only [decodedSign_eq hp]

#print axioms cycle_iff
#print axioms cycle_degree
#print axioms common_cycle_iff
#print axioms tournament_recovery
#print axioms vote_sum
#print axioms decodedSign_eq
#print axioms rectangle_recovery

end ProximityGap.PaleyDistinctTournament
