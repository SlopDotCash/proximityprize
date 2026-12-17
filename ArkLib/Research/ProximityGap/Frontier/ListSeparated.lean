/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListPairMatching
import ArkLib.Research.ProximityGap.Frontier.ListFourDeletion

/-! # A sublist in which all pairs have separated sets of common hits

On a single sublist, for every two different unordered pairs, the first
pair has many joint hits at sites where the second pair disagrees.
The only list estimate used is a cap for low outside counts. At the
numerical parameters this estimate is still a written argument.
-/
set_option autoImplicit false

namespace ProximityGap.ListSidon
open Finset

variable {X G : Type*} [Fintype X] [DecidableEq X] [DecidableEq G]

/-- This condition compares the common hits of one pair with *all*
the agreement sites of the other. The roles can be reversed. -/
def Separated (u : X → G) (T : Finset (X → G)) (e : ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a ≠ b → c ≠ d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨ e < (common u c d \ eqSites a b).card

variable {K t s e B m b : ℕ} {u : X → G}

/-- The witnesses for a failure of separation have four distinct words.
This uses the full discrepancy between the bound on degree and the lower
bound on the union for adjacent pairs. -/
private theorem four_words (L : Finset (X → G))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (small : Fintype.card X + K + K + 2 * e < 3 * t)
    {a b c d : X → G} (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L) (hd : d ∈ L)
    (ab : a ≠ b) (cd : c ≠ d)
    (near : (common u c d \ eqSites a b).card ≤ e)
    (diff : ¬(a = c ∧ b = d)) (swap : ¬(a = d ∧ b = c)) :
    ({a,b,c,d} : Finset (X → G)).card = 4 := by
  classical
  let S := eqSites a b
  have bound : S.card ≤ K := by
    simpa only [S, eqSites, ← agreements_eq] using dist a ha b hb ab
  have sm : Fintype.card X + K + S.card + 2 * e < 3 * t := by omega
  have cov : (common u a b \ S).card ≤ e := by
    have h : common u a b ⊆ S := by
      intro i hi
      obtain ⟨x,y⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, x.trans y.symm⟩
    simp [sdiff_eq_empty_iff_subset.mpr h]
  have sym (x y : X → G) : common u x y = common u y x := by simp [common, and_comm]
  have adj {x y z : X → G} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
      (xy : (common u x y \ S).card ≤ e) (xz : (common u x z \ S).card ≤ e) : y = z :=
    local_partner (score _ hx) (score _ hy) (score _ hz) (dist _ hy _ hz) sm xy xz
  have ac : a ≠ c := by
    rintro rfl
    exact diff ⟨rfl, adj ha hb hd cov near⟩
  have ad : a ≠ d := by
    rintro rfl
    rw [sym] at near
    exact swap ⟨rfl, adj ha hb hc cov near⟩
  rw [sym] at cov
  have bc : b ≠ c := by
    rintro rfl
    exact ad (adj hb ha hd cov near)
  have bd : b ≠ d := by
    rintro rfl
    rw [sym] at near
    exact ac (adj hb ha hc cov near)
  simp [ab, ac, ad, bc, bd, cd]

/-- Count the union with multiplicity two whenever each row has a
different row containing all its elements. -/
private theorem twice_union {I Z : Type*} [DecidableEq Z] (U : Finset I) (R : I → Finset Z)
    (partner : ∀ i ∈ U, ∃ j ∈ U, i ≠ j ∧ R i ⊆ R j) :
    2 * (U.biUnion R).card ≤ ∑ i ∈ U, (R i).card := by
  classical
  let H := U.biUnion R
  calc
    _ = ∑ _z ∈ H, 2 := by simp [H, Nat.mul_comm]
    _ ≤ ∑ z ∈ H, (U.filter fun i => z ∈ R i).card := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨i, hi, h⟩ := mem_biUnion.mp hz
      obtain ⟨j, hj, ne, sub⟩ := partner i hi
      have hh : ({i,j} : Finset I) ⊆ U.filter fun k => z ∈ R k :=
        insert_subset (mem_filter.mpr ⟨hi,h⟩) (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨hj,sub h⟩))
      simpa [ne] using card_le_card hh
    _ = ∑ i ∈ U, (H.filter fun z => z ∈ R i).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = _ := by
      refine sum_congr rfl fun i hi => ?_
      congr 1
      ext z
      exact mem_filter.trans ⟨And.right, fun h => ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩

/-- Each obstruction is counted at least four times. Apply any deletion
estimate to the resulting family of four-element sets. -/
private theorem separated_of_delete (L : Finset (X → G))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (wide : K ≤ s) (fits : s ≤ Fintype.card X)
    (small : Fintype.card X + K + s + 2 * e < 3 * t)
    (cap : ∀ S : Finset X, S.card = s → (fewOutside L u S e).card ≤ B)
    {keep : ℕ → Prop}
    (delete : ∀ E : Finset (Finset (X → G)), (∀ a ∈ E, a ⊆ L ∧ a.card = 4) →
      4 * E.card ≤ L.card ^ 2 * (2 * B) →
      ∃ T ⊆ L, keep T.card ∧ ∀ a ∈ E, ¬a ⊆ T) :
    ∃ T ⊆ L, keep T.card ∧ Separated u T e := by
  classical
  let close := fun p q : (X → G) × (X → G) =>
    (common u q.1 q.2 \ eqSites p.1 p.2).card ≤ e
  let P := fun p => L.offDiag.filter (close p)
  let group := fun p q : (X → G) × (X → G) => ({p.1,p.2,q.1,q.2} : Finset (X → G))
  let R := fun p => (P p).image (group p)
  let H := L.offDiag.biUnion R
  let E := H.filter fun a => a.card = 4
  have size (p) (hp : p ∈ L.offDiag) : 2 * (R p).card ≤ 2 * B := by
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
    have le : (eqSites p.1 p.2).card ≤ s := by
      rw [eqSites, ← agreements_eq]
      exact (dist _ ha _ hb ne).trans wide
    obtain ⟨S, sub, _, hs⟩ := exists_subsuperset_card_eq (subset_univ _) le
      (by rw [card_univ]; exact fits)
    have both : 2 * (R p).card ≤ (P p).card := by
      let row := fun q => ({group p q} : Finset (Finset (X → G)))
      have h : (P p).biUnion row = R p := by
        ext z
        simp [row, R, eq_comm]
      rw [← h]
      apply (twice_union (P p) row ?_).trans
      · simp [row]
      rintro ⟨x,y⟩ hxy
      obtain ⟨mem, near⟩ := mem_filter.mp hxy
      obtain ⟨xL,yL,xy⟩ := mem_offDiag.mp mem
      refine ⟨(y,x), mem_filter.mpr ⟨mem_offDiag.mpr ⟨yL,xL,Ne.symm xy⟩, ?_⟩,
        fun eq => xy (congrArg Prod.fst eq), ?_⟩
      · simpa [close, common, and_comm] using near
      · simp [row, group, pair_comm]
    apply both.trans
    apply le_trans _ (Nat.mul_le_mul_left 2 (cap S hs))
    apply matched_count L (P p) dist score (by rw [hs]; exact small)
    intro q hq
    obtain ⟨h, c⟩ := mem_filter.mp hq
    obtain ⟨x, y, _⟩ := mem_offDiag.mp h
    refine ⟨x, y, le_trans (card_le_card ?_) c⟩
    exact fun i hi => mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun z => (mem_sdiff.mp hi).2 (sub z)⟩
  have valid : ∀ a ∈ E, a ⊆ L ∧ a.card = 4 := by
    intro a ha
    obtain ⟨h, card⟩ := mem_filter.mp ha
    obtain ⟨p, hp, r⟩ := mem_biUnion.mp h
    obtain ⟨q, hq, rfl⟩ := mem_image.mp r
    obtain ⟨a, b, _⟩ := mem_offDiag.mp hp
    obtain ⟨c, d, _⟩ := mem_offDiag.mp (mem_filter.mp hq).1
    exact ⟨by unfold group; intro i hi; simp only [mem_insert, mem_singleton] at hi; grind, card⟩
  have upper : 4 * E.card ≤ L.card ^ 2 * (2 * B) := by
    have both : 2 * H.card ≤ ∑ p ∈ L.offDiag, (R p).card := by
      apply twice_union
      rintro ⟨x,y⟩ hxy
      obtain ⟨xL,yL,xy⟩ := mem_offDiag.mp hxy
      refine ⟨(y,x), mem_offDiag.mpr ⟨yL,xL,Ne.symm xy⟩,
        fun eq => xy (congrArg Prod.fst eq), ?_⟩
      have eq : eqSites x y = eqSites y x := by simp [eqSites, eq_comm]
      have swap : P (x,y) = P (y,x) := by simp [P, close, eq]
      intro z hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨q,swap ▸ hq,by simp [group, insert_comm]⟩
    have smallE : E.card ≤ H.card := card_filter_le _ _
    have two := Nat.mul_le_mul_left 2 both
    rw [mul_sum] at two
    have bound := two.trans (sum_le_sum size)
    rw [sum_const, Nat.nsmul_eq_mul, offDiag_card] at bound
    rw [sq]
    exact le_trans (by omega) (bound.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
  obtain ⟨T, ht, count, ok⟩ := delete E valid upper
  refine ⟨T, ht, count, ?_⟩
  intro a ha b hb c hc d hd ab cd
  by_contra! bad
  have near : (common u c d \ eqSites a b).card ≤ e := bad.2.2
  have card := four_words L dist score (e := e) (by omega)
    (ht ha) (ht hb) (ht hc) (ht hd) ab cd near
    (fun h => bad.1 h.1 h.2) (fun h => bad.2.1 h.1 h.2)
  apply ok {a,b,c,d} _ (by intro i hi; simp only [mem_insert, mem_singleton] at hi; grind)
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨(a,b), mem_offDiag.mpr ⟨ht ha, ht hb, ab⟩,
    mem_image.mpr ⟨(c,d), mem_filter.mpr ⟨mem_offDiag.mpr ⟨ht hc, ht hd, cd⟩, near⟩,
      rfl⟩⟩, card⟩

/-- The cap may depend on the list. Only one fixed receiver is involved. -/
theorem separated_sublist (L : Finset (X → G))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (wide : K ≤ s) (fits : s ≤ Fintype.card X)
    (small : Fintype.card X + K + s + 2 * e < 3 * t)
    (cap : ∀ S : Finset X, S.card = s → (fewOutside L u S e).card ≤ B)
    (hm : m ≤ L.card) (pos : 0 < L.card) (budget : m ^ 4 * (2 * B) ≤ L.card ^ 2 * b) :
    ∃ T ⊆ L, m ≤ T.card + b ∧ Separated u T e := by
  apply separated_of_delete (keep := fun z => m ≤ z + b) L dist score wide fits small cap
  intro E valid upper
  apply FourDeletion.avoid_four L E valid hm pos
  linarith only [Nat.mul_le_mul_left (m ^ 4) upper, Nat.mul_le_mul_left (L.card ^ 2) budget,
    Nat.zero_le (L.card ^ 4 * b)]

/-- Use the four orderings and two integer degree thresholds after thinning. -/
theorem strong_separated_sublist (L : Finset (X → G))
    (dist : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → agreements a b ≤ K)
    (score : ∀ a ∈ L, t ≤ agreements a u)
    (wide : K ≤ s) (fits : s ≤ Fintype.card X)
    (small : Fintype.card X + K + s + 2 * e < 3 * t)
    (cap : ∀ S : Finset X, S.card = s → (fewOutside L u S e).card ≤ B)
    (hm : m ≤ L.card) (pos : 0 < L.card) (budget : m ^ 4 * (2 * B) ≤ 4 * (L.card ^ 2 * b)) :
    ∃ T ⊆ L, 9 * (3 * m) ≤ 35 * T.card + 9 * b ∧ Separated u T e := by
  apply separated_of_delete (keep := fun z => 9 * (3 * m) ≤ 35 * z + 9 * b)
    L dist score wide fits small cap
  intro E valid upper
  apply FourDeletion.strong_avoid_four L E valid hm pos
  linarith only [Nat.mul_le_mul_left (m ^ 4) upper, Nat.mul_le_mul_left (L.card ^ 2) budget]

/-- At the BLS budget, even at 722 million hits, an oversized list
either violates a two-level count or has more than 2 ^ 68 members with
simultaneous separation. No assumption on the weighted count is needed
for the disjunction. -/
theorem half_rate_strong_alternative {F W : Type*} [Field F] [DecidableEq F] [Fintype W]
    (D : X ↪ F) (v : X → W → F) (L : Finset (X → W → F)) (n : Fintype.card X = 2 ^ 30)
    (inside : ∀ f ∈ L, f ∈ evalList D (2 ^ 29) v 722000000)
    (big : 154095187621958656428822154526901524485 ≤ L.card) :
    (∃ S : Finset X, S.card = 2 ^ 29 ∧
      254483254504032 < (fewOutside L v S 3787500).card) ∨
    ∃ T ⊆ L, 300395703530734935401 ≤ T.card ∧ Separated v T 3787500 := by
  by_cases high : ∃ S : Finset X, S.card = 2 ^ 29 ∧
      254483254504032 < (fewOutside L v S 3787500).card
  · exact .inl high
  push Not at high
  have dist : ∀ f ∈ L, ∀ g ∈ L, f ≠ g → agreements f g ≤ 2 ^ 29 - 1 := by
    intro f hf g hg ne
    have := evalList_dist (inside f hf) (inside g hg) ne
    omega
  have budget : 519202450546949271063 ^ 4 * (2 * 254483254504032) ≤
      4 * (L.card ^ 2 * 389401837910211953297) := by
    apply le_trans _ (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big 2)))
    decide
  obtain ⟨T, sub, count, h⟩ := strong_separated_sublist L dist (fun f hf => (inside f hf).1)
    (by decide) (by omega) (by omega) high (by omega) (by omega) budget
  exact .inr ⟨T, sub, by omega, h⟩

/-- At the BLS budget, even at 722 million hits, an oversized list
either violates a two-level count or has more than 2 ^ 67 members with
simultaneous separation. No assumption on the weighted count is needed
for the disjunction. -/
theorem half_rate_alternative {F W : Type*} [Field F] [DecidableEq F] [Fintype W]
    (D : X ↪ F) (v : X → W → F) (L : Finset (X → W → F)) (n : Fintype.card X = 2 ^ 30)
    (inside : ∀ f ∈ L, f ∈ evalList D (2 ^ 29) v 722000000)
    (big : 154095187621958656428822154526901524485 ≤ L.card) :
    (∃ S : Finset X, S.card = 2 ^ 29 ∧
      254483254504032 < (fewOutside L v S 3787500).card) ∨
    ∃ T ⊆ L, 169000000000000000000 ≤ T.card ∧ Separated v T 3787500 := by
  rcases half_rate_strong_alternative D v L n inside big with high | ⟨T, h, c, s⟩
  · exact .inl high
  · exact .inr ⟨T,h,by omega,s⟩

open Polynomial

/-- No two different unordered pairs can be proportional even with a
polynomial multiplier of degree at most e on one side and an arbitrary
site-dependent multiplier on the other. Only equality at grid sites is used. -/
theorem Separated.no_short_multiplier {F W : Type*} [Field F] [DecidableEq F] [Fintype W]
    {T : Finset (X → W → F)} {v : X → W → F} (sep : Separated v T e)
    (D : X ↪ F) {a b c d : X → W → F} (ha : a ∈ T) (hb : b ∈ T)
    (hc : c ∈ T) (hd : d ∈ T) (ab : a ≠ b) (cd : c ≠ d)
    (P : F[X]) (nz : P ≠ 0) (low : P.natDegree ≤ e) (r : X → F)
    (rel : ∀ i w, P.eval (D i) * (a i w - b i w) = r i * (c i w - d i w)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases sep a ha b hb c hc d hd ab cd with eq | eq | gap
  · exact .inl eq
  · exact .inr eq
  have upper : (common v c d \ eqSites a b).card ≤ P.natDegree := by
    rw [← card_map (f := D)]
    apply card_le_degree_of_subset_roots
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
    obtain ⟨hit, ne⟩ := mem_sdiff.mp hi
    obtain ⟨cv,dv⟩ := (mem_filter.mp hit).2
    apply (mem_roots nz).mpr
    change P.eval (D i) = 0
    by_contra hn
    apply ne
    refine mem_filter.mpr ⟨mem_univ _, funext fun w => ?_⟩
    have h := rel i w
    rw [cv, dv, sub_self, mul_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)
  exact (gap.not_ge (upper.trans low)).elim

#print axioms strong_separated_sublist
#print axioms half_rate_strong_alternative
#print axioms separated_sublist
#print axioms half_rate_alternative
#print axioms Separated.no_short_multiplier
end ProximityGap.ListSidon
