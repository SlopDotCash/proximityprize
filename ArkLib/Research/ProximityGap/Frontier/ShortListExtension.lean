/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerOrbit
import ArkLib.Research.ProximityGap.Frontier.FourRateList128
import ArkLib.Research.ProximityGap.Frontier.HitFrequency
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import Mathlib.Tactic.LinearCombination

/-!
# Exact eighth-rate list thresholds on sixteen smooth sites

The lines with parameter a have value a + x/a. Two such lines meet at the
product of their parameters. The six exponents below have fourteen distinct
pair sums modulo sixteen. Keep one pair at the repeated sum, and assign the
two unused sites to the members of the other pair. Each line has five hits.
A second pattern gives eight lines with four hits each. The integer
second-moment bounds below match these lower bounds at the preceding
grid points for budgets three through five and six through seven.
-/

namespace ProximityGap.ShortListExtension
open Code GrandChallenges Finset Polynomial
open scoped NNReal ENNReal

variable {F I : Type} [Field F] [Fintype I]

private def label : Fin 6 → Fin 16 := ![0, 4, 7, 8, 9, 10]
private def owner : Fin 16 → Fin 6 := ![2, 2, 3, 4, 0, 3, 4, 0, 0, 0, 0, 1, 1, 1, 1, 2]
private def marks : Fin 6 → Finset (Fin 16) :=
  ![{4,7,8,9,10}, {4,11,12,13,14}, {0,1,7,11,15},
    {2,5,8,12,15}, {0,3,6,9,13}, {1,2,3,10,14}]

private noncomputable def line (a : F) : F[X] := C a + C a⁻¹ * X

private theorem apart {z a b : F} (hz : z ≠ 1)
    (h : (line a).eval 1 = (line b).eval 1)
    (g : (line a).eval z = (line b).eval z) : a = b := by
  simp only [line, eval_add, eval_mul, eval_X, eval_C, mul_one] at h g
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z - 1) * (a - b) = 0 by
    linear_combination z * h - g)).resolve_left (sub_ne_zero.mpr hz)

private theorem messages [DecidableEq F] {z : F} (hz : IsPrimitiveRoot z 16)
    {N t : ℕ} (labels : Fin N → Fin 16)
    (owners : Fin 16 → Fin N) (alloc : Fin N → Finset (Fin 16))
    (injLabel : ∀ i k, labels i = labels k → i = k)
    (count : ∀ i, t ≤ (alloc i).card)
    (spec : ∀ i j, j ∈ alloc i → i = owners j ∨
        j.val = ((labels i).val + (labels (owners j)).val) % 16) :
    ∃ (f : Fin N → F[X]) (y : Fin 16 → F), (∀ i, (f i).natDegree < 2) ∧
      Function.Injective (fun i j => (f i).eval (z ^ (j : Fin 16).val)) ∧
      ∀ i, t ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y := by
  let a (i : Fin N) := z ^ (labels i).val
  have nz (i) : a i ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  let f (i) := line (a i)
  refine ⟨f, fun j => (f (owners j)).eval (z ^ j.val), ?_, ?_, ?_⟩
  · intro i
    apply (natDegree_add_le ..).trans_lt
    apply max_lt (by simp)
    exact (natDegree_C_mul_le ..).trans_lt (by simp)
  · intro i k h
    have he : a i = a k := by
      apply apart (hz.ne_one (by decide))
      · simpa [f] using congrFun h (0 : Fin 16)
      · simpa [f] using congrFun h (1 : Fin 16)
    exact injLabel i k
      (Fin.ext (hz.pow_inj (labels i).isLt (labels k).isLt he))
  · intro i
    apply (count i).trans
    apply card_le_card
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases spec i j hj with rfl | he
    · rfl
    have prod : z ^ j.val = a i * a (owners j) := by
      unfold a
      have red (n : ℕ) : z ^ (n % 16) = z ^ n := by rw [hz.eq_orderOf, pow_mod_orderOf]
      rw [he, red, pow_add]
    simp only [prod, f, line, eval_add, eval_C, eval_mul, eval_X]
    rw [inv_mul_cancel_left₀ (nz i), mul_comm (a i), inv_mul_cancel_left₀ (nz _), add_comm]

/-- Transport a normalized polynomial arrangement to any smooth orbit,
repeating every scalar symbol in all the interleaving rows. -/
theorem lower_of_messages [DecidableEq F] {N t : ℕ}
    (witness : ∀ z : F, IsPrimitiveRoot z 16 →
      ∃ (f : Fin N → F[X]) (y : Fin 16 → F), (∀ i, (f i).natDegree < 2) ∧
        Function.Injective (fun i j => (f i).eval (z ^ (j : Fin 16).val)) ∧
        ∀ i, t ≤ Code.agree (fun j => (f i).eval (z ^ j.val)) y)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    (N : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (1 - (t : ℝ) / 16) := by
  classical
  obtain ⟨z, a, e, hz, he⟩ := SmoothPowerOrbit.reindex D hn
  obtain ⟨f, y, deg, inj, hit⟩ := witness z hz
  let E : Fin 16 ↪ F :=
    ⟨fun j => z ^ j.val, fun j k h => Fin.ext (hz.pow_inj j.isLt k.isLt h)⟩
  let w (i : Fin N) (j : I) (_ : Fin m) := (f i).eval (z ^ (e j).val)
  let center' (j : I) (_ : Fin m) := y (e j)
  have unique : Function.Injective w := by
    intro i k h
    apply inj
    funext j
    simpa [w] using congrFun (congrFun h (e.symm j)) 0
  let W := univ.image w
  have size : W.card = N := (card_image_of_injective _ unique).trans (by simp)
  have ball : (W : Set (I → Fin m → F)) ⊆ closeCodewordsRel
      (interleavedCodeSet (κ := Fin m) (ReedSolomon.code D 2 : Set (I → F)))
      center' (1 - (t : ℝ) / 16) := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := mem_image.mp hc
    apply mem_closeCodewordsRel_iff.mpr
    constructor
    · intro j
      apply SmoothDomainMcaEquivalence.mem_code_scale (E := E)
        (w := fun x => (f i).eval (E x)) e a he
      exact ReedSolomon.mem_code_of_polynomial_of_natDegree_lt_of_eval (f i) (deg i) (fun _ => rfl)
    · have enough : t ≤ Code.agree (w i) center' := by
        apply (hit i).trans
        unfold Code.agree
        apply card_le_card_of_injOn e.symm
        · intro j hj
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          funext k
          simpa [w, center'] using (mem_filter.mp hj).2
        · exact e.symm.injective.injOn
      have bound := relHammingDist_le_one_sub_div_of_le_agree enough
      simpa only [hn, Nat.cast_ofNat] using bound
  simpa [size] using encard_le_Lambda_of_subset_closeCodewordsRel ball

private theorem lower [DecidableEq F] {N t : ℕ} (labels : Fin N → Fin 16)
    (owners : Fin 16 → Fin N) (alloc : Fin N → Finset (Fin 16))
    (injLabel : ∀ i k, labels i = labels k → i = k)
    (count : ∀ i, t ≤ (alloc i).card)
    (spec : ∀ i j, j ∈ alloc i → i = owners j ∨
        j.val = ((labels i).val + (labels (owners j)).val) % 16)
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    (N : ℕ∞) ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (1 - (t : ℝ) / 16) := by
  exact lower_of_messages (fun _ hz => messages hz labels owners alloc injLabel count spec) D hn m

/-- Six lines fit at eleven errors at every positive width. -/
theorem smooth [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    6 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (11 / 16) := by
  have h := lower (t := 5) label owner marks (by decide +kernel) (by decide +kernel)
    (by decide +kernel) D hn m
  norm_num at h ⊢
  exact h

private def label8 : Fin 8 → Fin 16 := ![0,1,2,3,4,5,7,12]
private def owner8 : Fin 16 → Fin 8 := ![4,0,0,0,0,1,1,2,3,2,3,4,5,1,2,3]
private def marks8 : Fin 8 → Finset (Fin 16) :=
  ![{1,2,3,4}, {1,5,6,13}, {2,7,9,14}, {3,8,10,15},
    {0,4,5,11}, {6,7,8,12}, {9,10,11,12}, {0,13,14,15}]

/-- Sixteen distinct products give four hits on each of eight lines. -/
theorem eight [DecidableEq F]
    (D : I ↪ F) [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (m : ℕ) [NeZero m] :
    8 ≤ Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (12 / 16) := by
  have h := lower (t := 4) label8 owner8 marks8 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) D hn m
  norm_num at h ⊢
  exact h

-- For L+1 competing words, keep exactly t hits per word. At multiplicity
-- c, use c² ≥ (2r+1)c − r(r+1), with the upper bound from pair intersections.
private theorem upper (D : I ↪ F) (hn : Fintype.card I = 16) (m t L r : ℕ)
    (impossible : (L + 1) * (L + t) + 16 * (r * (r + 1)) < (2 * r + 1) * ((L + 1) * t))
    (δ : ℝ) (radius : δ * 16 ≤ 16 - (t : ℝ)) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) δ ≤ (L : ℕ∞) := by
  classical
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; decide)
  apply Lambda_le_of_forall_finset_card_le (n := L)
  intro y T hT
  by_contra! hcard
  obtain ⟨S, hS, hL⟩ := exists_subset_card_eq (show L + 1 ≤ T.card from hcard)
  have close (w) (hw : w ∈ S) := mem_closeCodewordsRel_iff.mp (hT w (hS hw))
  have hits (w) (hw : w ∈ S) : t ≤ Code.agree w y := by
    have hd := (close w hw).2
    rw [relHammingDist_coe, hammingDist_comm, hn, div_le_iff₀ (by norm_num)] at hd
    norm_num at hd
    have total : Code.agree w y + hammingDist w y = 16 := agree_add_hammingDist.trans hn
    have hdist : hammingDist w y + t ≤ 16 := by
      exact_mod_cast (show (hammingDist w y : ℝ) + t ≤ 16 by linarith)
    omega
  unfold Code.agree at hits
  choose! H sub size using fun w hw => exists_subset_card_eq (hits w hw)
  let v (w : I → Fin m → F) (i : I) : ℤ := if i ∈ H w then 1 else 0
  have row (w) (hw : w ∈ S) : ∑ i, v w i = t := by simp [v, size w hw]
  have dot : ∀ a ∈ S, ∀ b ∈ S, ∑ i, v a i * v b i ≤
      1 + if b = a then (t : ℤ) - 1 else 0 := by
    intro a ha b hb
    by_cases eq : b = a
    · subst b
      have idemp (i) : v a i * v a i = v a i := by unfold v; split <;> decide
      simp [idemp, row a ha]
    have overlap := ReedSolomon.Interleaved.agree_lt_of_mem_interleavedCodeSet
      (close a ha).1 (close b hb).1 (Ne.symm eq)
    have one (i : I) : v a i * v b i ≤ if a i = b i then 1 else 0 := by
      unfold v
      split_ifs with h k l <;> try decide
      exact (l (((mem_filter.mp (sub a ha h)).2).trans (mem_filter.mp (sub b hb k)).2.symm)).elim
    apply (sum_le_sum (s := univ) fun i _ => one i).trans
    unfold Code.agree at overlap
    simp only [eq, ↓reduceIte, sum_boole]
    omega
  have bound := HitFrequency.col_moment S univ v 1 (t - 1) dot
  have tangent (i : I) : (2 * (r : ℤ) + 1) * (∑ w ∈ S, v w i) - r * ((r : ℤ) + 1) ≤
      (∑ w ∈ S, v w i)^2 := by
    by_cases h : (∑ w ∈ S, v w i) ≤ r
    · nlinarith [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ (r : ℤ) + 1 - ∑ w ∈ S, v w i by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ (∑ w ∈ S, v w i) - r by omega)
        (show 0 ≤ (∑ w ∈ S, v w i) - (r + 1 : ℤ) by omega)]
  have cap := (sum_le_sum (s := univ) fun i _ => tangent i).trans bound
  rw [sum_sub_distrib, ← mul_sum, sum_comm,
    sum_congr rfl (show ∀ w ∈ S, (∑ i, v w i) = (t : ℤ) from row)] at cap
  simp only [sum_const, card_univ, hn, nsmul_eq_mul, hL, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat] at cap
  zify at impossible
  linarith

/-- At five agreements the maximum is exactly six, including every positive
interleaving width. -/
theorem exact_six [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 16) (m : ℕ) [NeZero m] :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (11 / 16) = 6 :=
  le_antisymm (upper D hn m 5 6 2 (by decide) _ (by norm_num)) (smooth D hn m)

/-- The eighth-rate list challenge has first failure at eleven errors for
each budget from three through five, on every smooth domain of length sixteen. -/
noncomputable def resolution [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (lo : 3 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 5)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 2 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨10, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 10 : ℝ) = 10 / 16 by norm_num [gridPt, hn]]
    exact (upper D hn m 6 3 1 (by decide) _ (by norm_num)).trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (10 + 1) : ℝ) = 11 / 16 by norm_num [gridPt, hn]] at h
    have bad : (6 : ℕ∞) ≤ 5 := (smooth D hn m).trans (h.trans (by exact_mod_cast hi))
    exact (by decide : ¬ (6 : ℕ∞) ≤ 5) bad

/-- At budgets six and seven the first failing step is twelve errors. -/
noncomputable def resolution_six_seven [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 16)
    (lo : 6 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 7)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 2 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨11, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 11 : ℝ) = 11 / 16 by norm_num [gridPt, hn]]
    exact (exact_six D hn m).le.trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (11 + 1) : ℝ) = 12 / 16 by norm_num [gridPt, hn]] at h
    have bad : (8 : ℕ∞) ≤ 7 := (eight D hn m).trans (h.trans (by exact_mod_cast hi))
    exact (by decide : ¬ (8 : ℕ∞) ≤ 7) bad

#print axioms resolution_six_seven
#print axioms exact_six
#print axioms resolution

end ProximityGap.ShortListExtension
