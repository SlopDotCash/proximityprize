/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyResidueWitness

/-!
# A large induced graph score forces a large majority bias

Each vertex splits the other labels into two sign classes. Summing the
internal scores of these classes gives an exact correction term for
the complete cubic residue count on this one set.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.PaleyInducedCubic
open Finset ProximityGap.PaleyDistinctPositive
open ArkLib.ProximityGap.Frontier.R16LegendreCosetFace
variable {p : ℕ} [Fact p.Prime]

/-- The Paley matrix is symmetric in the graph case. -/
theorem graph_symmetric (hp : p % 4 = 1) (i j : ZMod p) : paley i j = paley j i := by
  have h : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero),
      FiniteField.isSquare_neg_one_iff, ZMod.card, hp]
    decide
  unfold paley
  rw [show i-j = -1 * (j-i) by ring, map_mul, h, one_mul]

private theorem zero (i : ZMod p) : paley i i = 0 := by simp [paley]

private theorem sign_cases {i j : ZMod p} (h : i ≠ j) :
    paley i j = 1 ∨ paley i j = -1 := quadraticChar_dichotomy (sub_ne_zero.mpr h)

/-- The signed sum on all ordered pairs of a single set. -/
def internal (X : Finset (ZMod p)) : ℝ := ∑ i ∈ X, ∑ j ∈ X, (paley i j : ℝ)

/-- The sign class of a row restricted to X. -/
def side (X : Finset (ZMod p)) (i : ZMod p) (s : ℤ) : Finset (ZMod p) :=
  X.filter (fun j => paley i j = s)

private def part (s : ℤ) (i j k : ZMod p) : ℝ :=
  if paley i j = s then (if paley i k = s then (paley j k : ℝ) else 0) else 0

private def term (i j k : ZMod p) : ℝ :=
  2*(paley j k : ℝ) - part 1 i j k - part (-1) i j k -
    (if j=i then 4*(paley i k : ℝ) else 0)

private theorem point (hp : p % 4 = 1) (i j k : ZMod p) :
    3*residue i j k = term i j k + term j k i + term k i j := by
  by_cases hij : i = j
  · subst j
    simp [residue,term,part,zero,graph_symmetric hp k i]
    <;> split_ifs <;> simp_all [zero] <;> ring
  by_cases hik : i = k
  · subst k
    simp [residue,term,part,zero,graph_symmetric hp j i,hij,(Ne.symm hij)]
    <;> ring
  by_cases hjk : j = k
  · subst k
    simp [residue,term,part,zero,graph_symmetric hp j i,hij,(Ne.symm hij)]
    <;> ring
  simp only [residue,hp,term,part,hij,hik,hjk,(Ne.symm hij),(Ne.symm hjk),or_self,ite_false,ite_true,
    cubic_mod_eight hp hij hik hjk]
  rw [graph_symmetric hp j i,graph_symmetric hp k i,graph_symmetric hp k j]
  rcases sign_cases hij with a|a <;> rcases sign_cases hik with b|b <;>
    rcases sign_cases hjk with c|c <;> norm_num [a,b,c]

private theorem part_sum (X : Finset (ZMod p)) (i : ZMod p) (s : ℤ) :
    (∑ j ∈ X, ∑ k ∈ X, part s i j k) = internal (side X i s) := by
  unfold internal side
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : paley i j = s <;> simp [part,h,sum_filter]

private theorem term_sum (X : Finset (ZMod p)) (i : ZMod p) (hi : i ∈ X) :
    (∑ j ∈ X, ∑ k ∈ X, term i j k) = 2*internal X -
      (internal (side X i 1) + internal (side X i (-1))) -
      4*(∑ k ∈ X, (paley i k : ℝ)) := by
  have corr : (∑ j ∈ X, ∑ k ∈ X, if j=i then 4*(paley i k : ℝ) else 0) =
      4*(∑ k ∈ X, (paley i k : ℝ)) := by
    rw [sum_comm]
    simp [hi,mul_sum]
  simp only [term,sum_sub_distrib]
  rw [part_sum,part_sum,corr]
  unfold internal
  simp only [mul_sum]
  ring

omit [Fact p.Prime] in
private theorem spin (X : Finset (ZMod p)) (K : ZMod p → ZMod p → ZMod p → ℝ) :
    (∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, K j k i) =
      ∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, K i j k := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]

/-- The sum of the majority signs on ordered distinct triples. -/
theorem graph_sum (hp : p % 4 = 1) (X : Finset (ZMod p)) :
    (∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, residue i j k) =
      2*((X.card : ℝ)-2)*internal X -
        ∑ i ∈ X, (internal (side X i 1) + internal (side X i (-1))) := by
  have h : 3*(∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, residue i j k) =
      3*(∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, term i j k) := by
    conv_lhs => simp only [mul_sum,point hp,sum_add_distrib]
    rw [spin X (fun i j k => term j k i),spin X term]
    ring
  have g : (∑ i ∈ X, 4*(∑ k ∈ X, (paley i k : ℝ))) = 4*internal X := by
    rw [← mul_sum]
    rfl
  rw [sum_congr rfl (term_sum X),sum_sub_distrib,sum_sub_distrib,g,sum_const,nsmul_eq_mul] at h
  linarith

/-- The two classes are disjoint and miss the vertex itself. -/
theorem graph_side_sizes (X : Finset (ZMod p)) (i : ZMod p) (hi : i ∈ X) :
    ((side X i 1).card : ℝ) + (side X i (-1)).card ≤ (X.card : ℝ)-1 := by
  have hd : Disjoint (side X i 1) (side X i (-1)) := by
    refine disjoint_left.mpr fun j hj hk => ?_
    have := (mem_filter.mp hj).2.symm.trans (mem_filter.mp hk).2
    norm_num at this
  have hs : side X i 1 ∪ side X i (-1) ⊆ X.erase i := by
    intro j hj
    by_cases h : j = i
    · subst j; simp [side,zero] at hj
    exact mem_erase.mpr ⟨h, (union_subset (filter_subset _ _) (filter_subset _ _)) hj⟩
  have t := card_le_card hs
  rw [card_union_of_disjoint hd,card_erase_of_mem hi] at t
  have hn : 0 < X.card := card_pos.mpr ⟨i,hi⟩
  apply le_sub_iff_add_le.mpr
  exact_mod_cast (show (side X i 1).card + (side X i (-1)).card + 1 ≤ X.card by omega)

/-- A maximizer of absolute internal sum per vertex witnesses the majority bias. -/
theorem graph_gain (hp : p % 4 = 1) (X : Finset (ZMod p)) (C : ℝ) (hc : 0 ≤ C)
    (hX : |internal X| = C * X.card)
    (hm : ∀ Y ⊆ X, |internal Y| ≤ C * Y.card) :
    ((X.card : ℝ)-3)*|internal X| ≤ |∑ i ∈ X, ∑ j ∈ X, ∑ k ∈ X, residue i j k| := by
  let f (i : ZMod p) := internal (side X i 1) + internal (side X i (-1))
  have h : |∑ i ∈ X, f i| ≤ ((X.card : ℝ)-1)*|internal X| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ X, C*((X.card : ℝ)-1) := by
        refine sum_le_sum fun i hi => ?_
        exact (abs_add_le _ _).trans ((add_le_add (hm _ (filter_subset _ _))
          (hm _ (filter_subset _ _))).trans (by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (graph_side_sizes X i hi) hc))
      _ = _ := by rw [sum_const,nsmul_eq_mul,hX]; ring
  rw [graph_sum hp]
  change _ ≤ |2*((X.card : ℝ)-2)*internal X - ∑ i ∈ X, f i|
  rw [abs_le] at h
  rcases le_total 0 (internal X) with he|he
  · rw [abs_of_nonneg he] at h ⊢
    exact le_trans (by linarith only [h.2]) (le_abs_self _)
  · rw [abs_of_nonpos he] at h ⊢
    exact le_trans (by linarith only [h.1]) (neg_le_abs _)

#print axioms graph_sum
#print axioms graph_gain

end ProximityGap.PaleyInducedCubic
