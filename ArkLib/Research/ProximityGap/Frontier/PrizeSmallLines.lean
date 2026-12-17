/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerOrbit
import ArkLib.Research.ProximityGap.Frontier.FourRateList128
import ArkLib.Data.CodingTheory.ListDecodability.AgreementRadius
import ArkLib.Research.ProximityGap.Frontier.ListInterpolationBoundary
import Mathlib.Tactic.LinearCombination

/-!
# Local overlap degrees for affine lists on thirty-two sites

The local packing inequality is proved for arbitrary finite linear set systems.
It yields unrestricted interleaved list bounds. The Frobenius obstruction below
checks the algebraic contradiction used in the written stronger bound; the
matching extraction and ordinary-line counting remain written mathematics.
-/
namespace ProximityGap.PrizeSmallLines
open Code GrandChallenges Finset Polynomial
open scoped NNReal ENNReal

/-- Erasing a fixed site from a linear set system gives disjoint sets. -/
theorem local_degree {A J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset A) (H : A → Finset J) (t : ℕ)
    (size : ∀ a ∈ T, (H a).card = t)
    (pair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (H a ∩ H b).card ≤ 1)
    (i : J) :
    (T.filter (fun a => i ∈ H a)).card * (t - 1) ≤ Fintype.card J - 1 := by
  classical
  let S := T.filter fun a => i ∈ H a
  have disj : (S : Set A).PairwiseDisjoint (fun a => (H a).erase i) := by
    intro a ha b hb hab
    apply disjoint_left.mpr
    intro j hja hjb
    have hai := (mem_filter.mp ha).2
    have hbi := (mem_filter.mp hb).2
    have small := pair a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    have sub : {i, j} ⊆ H a ∩ H b := by
      intro k hk
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact mem_inter.mpr ⟨hai, hbi⟩
      · exact mem_inter.mpr ⟨(mem_erase.mp hja).2, (mem_erase.mp hjb).2⟩
    have two := card_le_card sub
    have ne : i ≠ j := Ne.symm (mem_erase.mp hja).1
    simp [ne] at two
    omega
  have bound : (S.biUnion fun a => (H a).erase i).card ≤ Fintype.card J - 1 := by
    calc
      _ ≤ ((univ : Finset J).erase i).card := card_le_card (by
        intro j hj
        obtain ⟨a, _, ha⟩ := mem_biUnion.mp hj
        exact mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩)
      _ = _ := by simp
  rw [card_biUnion disj] at bound
  have eq : ∑ a ∈ S, ((H a).erase i).card = S.card * (t - 1) := by
    calc
      _ = ∑ _a ∈ S, (t - 1) := sum_congr rfl (by
        intro a ha
        rw [card_erase_of_mem (mem_filter.mp ha).2, size a (mem_filter.mp ha).1])
      _ = _ := by simp
  simpa only [eq] using bound

/-- The local-degree (integer-rounded) packing bound. -/
theorem local_packing {A J : Type*} [Fintype J] [DecidableEq J]
    (T : Finset A) (H : A → Finset J) (t d : ℕ)
    (size : ∀ a ∈ T, (H a).card = t)
    (pair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (H a ∩ H b).card ≤ 1)
    (round : ∀ c : ℕ, c * (t - 1) ≤ Fintype.card J - 1 → c ≤ d) :
    T.card * t ≤ Fintype.card J * d := by
  classical
  have bound : ∑ i : J, (T.filter (fun a => i ∈ H a)).card ≤ Fintype.card J * d := by
    calc
      _ ≤ ∑ _i : J, d := sum_le_sum (fun i _ => round _ (local_degree T H t size pair i))
      _ = _ := by simp
  have eq : ∑ i : J, (T.filter (fun a => i ∈ H a)).card = T.card * t := by
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ a ∈ T, (H a).card := sum_congr rfl (by intro a _; simp)
      _ = _ := by rw [sum_congr rfl size]; simp
  rwa [eq] at bound

variable {F I : Type} [Field F] [Fintype I]

/-- An unrestricted list bound, including every positive interleaving width. -/
theorem affine_upper (D : I ↪ F) (hn : Fintype.card I = 32)
    (m t d L : ℕ)
    (round : ∀ c : ℕ, c * (t - 1) ≤ 31 → c ≤ d)
    (finish : ∀ c : ℕ, c * t ≤ 32 * d → c ≤ L)
    (δ : ℝ) (radius : δ * 32 ≤ 32 - (t : ℝ)) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) δ ≤ (L : ℕ∞) := by
  classical
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; decide)
  apply Lambda_le_of_forall_finset_card_le (n := L)
  intro y T hT
  have close (w) (hw : w ∈ T) := mem_closeCodewordsRel_iff.mp (hT w hw)
  have hits (w) (hw : w ∈ T) : t ≤ Code.agree w y := by
    have hd := (close w hw).2
    rw [relHammingDist_coe, hammingDist_comm, hn, div_le_iff₀ (by norm_num)] at hd
    norm_num at hd
    have total : Code.agree w y + hammingDist w y = 32 := agree_add_hammingDist.trans hn
    have hdist : hammingDist w y + t ≤ 32 := by
      exact_mod_cast (show (hammingDist w y : ℝ) + t ≤ 32 by linarith)
    omega
  unfold Code.agree at hits
  choose! H sub size using fun w hw => exists_subset_card_eq (hits w hw)
  apply finish
  have bound := local_packing T H t d size (fun a ha b hb ne => ?_) (by simpa [hn] using round)
  · simpa [hn] using bound
  · have overlap := ReedSolomon.Interleaved.agree_lt_of_mem_interleavedCodeSet
      (close a ha).1 (close b hb).1 ne
    have cap : (H a ∩ H b).card ≤ Code.agree a b := card_le_card (by
      intro j hj
      obtain ⟨hja, hjb⟩ := mem_inter.mp hj
      exact mem_filter.mpr ⟨mem_univ _,
        ((mem_filter.mp (sub a ha hja)).2).trans (mem_filter.mp (sub b hb hjb)).2.symm⟩)
    omega

/-- Four agreements admit at most eighty affine messages. -/
theorem four_hit_upper (D : I ↪ F) (hn : Fintype.card I = 32) (m : ℕ) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (28 / 32) ≤ 80 :=
  affine_upper D hn m 4 10 80 (by omega) (by omega) _ (by norm_num)

/-- Three agreements admit at most one hundred and sixty affine messages. -/
theorem three_hit_upper (D : I ↪ F) (hn : Fintype.card I = 32) (m : ℕ) :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (29 / 32) ≤ 160 :=
  affine_upper D hn m 3 15 160 (by omega) (by omega) _ (by norm_num)

/-- The existing product-fiber construction gives more than 154 words at three hits,
now applied on every smooth coset and repeated in every row. -/
theorem three_hit_lower [DecidableEq F] (D : I ↪ F) [ReedSolomon.Smooth D]
    (hn : Fintype.card I = 32) (m : ℕ) [NeZero m] :
    154 < Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (29 / 32) := by
  classical
  let H := ReedSolomon.Smooth.H D
  let a := ReedSolomon.Smooth.a D
  obtain ⟨z, hz⟩ := SmoothDomainMcaEquivalence.coset_equiv D
  let : Fintype H := Fintype.ofEquiv I z
  let E : I ↪ F := ⟨fun i => ((z i : Fˣ) : F), fun i j h =>
    z.injective (Subtype.ext (Units.ext h))⟩
  have cardH : Fintype.card H = 32 := (Fintype.card_congr z).symm.trans hn
  have low := PrescribedProductList.exceeds_budget E H z (fun _ => rfl)
    (k := 2) (B := 154) (by decide) (by
      rw [cardH, hn, Nat.choose_eq_descFactorial_div_factorial]; decide)
  norm_num [hn] at low
  have incl : (ReedSolomon.code E 2 : Set (I → F)) ⊆ ReedSolomon.code D 2 := by
    intro w hw
    exact SmoothDomainMcaEquivalence.mem_code_scale (Equiv.refl I) a hz hw
  have scalar := low.trans_le (Lambda_mono_code incl _)
  have diag := Lambda_le_of_injective_comp
    (C := (ReedSolomon.code D 2 : Set (I → F)))
    (D := interleavedCodeSet (κ := Fin m) (ReedSolomon.code D 2 : Set (I → F)))
    (e := fun (x : F) (_ : Fin m) => x)
    (fun _ _ h => congrFun h 0) (fun _ h _ => h) (29 / 32)
  exact scalar.trans_le diag

/-- At exactly two agreements every positive-width list maximum is 496. -/
theorem two_hit_exact [Fintype F] [DecidableEq F]
    (D : I ↪ F) (hn : Fintype.card I = 32) (m : ℕ) [NeZero m] :
    Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (30 / 32) = 496 := by
  let : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; decide)
  have h := ListInterpolationBoundary.at_dimension_agreement D (k := 2)
    (by decide) (by rw [hn]; decide) (NeZero.pos m)
  norm_num [ListInterpolationBoundary.words, hn, Nat.choose_eq_descFactorial_div_factorial] at h ⊢
  exact h

/-- First failure 29 on the entire actual field-budget interval 80 through 154. -/
noncomputable def resolution_eighty [Fintype F] [DecidableEq F] (D : I ↪ F)
    [ReedSolomon.Smooth D] (hn : Fintype.card I = 32)
    (lo : 80 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 154)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 2 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨28, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 28 : ℝ) = 28 / 32 by norm_num [gridPt, hn]]
    exact (four_hit_upper D hn m).trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (28 + 1) : ℝ) = 29 / 32 by norm_num [gridPt, hn]] at h
    exact (not_lt_of_ge (h.trans (by exact_mod_cast hi))) (three_hit_lower D hn m)

/-- First failure 30 on the entire actual field-budget interval 160 through 495. -/
noncomputable def resolution_one_sixty [Fintype F] [DecidableEq F] (D : I ↪ F)
    (hn : Fintype.card I = 32)
    (lo : 160 ≤ Fintype.card F / 2 ^ 128) (hi : Fintype.card F / 2 ^ 128 ≤ 495)
    (m : ℕ) [NeZero m] :
    GrandListResolution (ReedSolomon.code D 2 : Set (I → F)) m (prizeThreshold : ℝ≥0) := by
  refine ⟨29, by rw [hn]; decide, ?_, ?_⟩
  · apply (FourRateList128.budget_cast (Fintype.card F) _).mpr
    rw [show (gridPt (ι := I) 29 : ℝ) = 29 / 32 by norm_num [gridPt, hn]]
    exact (three_hit_upper D hn m).trans (by exact_mod_cast lo)
  · apply lt_of_not_ge
    intro good
    have h := (FourRateList128.budget_cast (Fintype.card F) _).mp good
    rw [show (gridPt (ι := I) (29 + 1) : ℝ) = 30 / 32 by norm_num [gridPt, hn]] at h
    change Lambda (interleavedCodeSet (κ := Fin m)
      (ReedSolomon.code D 2 : Set (I → F))) (30 / 32) ≤ _ at h
    rw [two_hit_exact D hn m] at h
    have bad : (496 : ℕ∞) ≤ 495 := h.trans (by exact_mod_cast hi)
    exact (by decide : ¬ (496 : ℕ∞) ≤ 495) bad

/-- The two equations forced by adjacent ordinary leaves are inconsistent.
The written matching argument supplies these equations after Frobenius. -/
theorem frobenius_leaf_obstruction {v r : F} (hv : v ≠ 0) (hr : r ≠ 0)
    (h2 : (2 : F) ≠ 0) (square : v ^ 2 = -r)
    (frob : v ^ 31 = r ^ 15 * v) : False := by
  have hcalc : v ^ 31 = -(r ^ 15 * v) := by
    calc
      v ^ 31 = (v ^ 2) ^ 15 * v := by ring
      _ = -(r ^ 15 * v) := by rw [square]; ring
  have zero : (2 : F) * (r ^ 15 * v) = 0 := by linear_combination hcalc - frob
  exact (mul_ne_zero h2 (mul_ne_zero (pow_ne_zero _ hr) hv)) zero

/-- The same contradiction at every exponent congruent to 31 modulo 64.
For roots of order 32 the written Frobenius calculation gives the last input. -/
theorem frobenius_leaf_obstruction_mod {v r : F} (d : ℕ)
    (hv : v ≠ 0) (hr : r ≠ 0) (h2 : (2 : F) ≠ 0)
    (root : r ^ 32 = 1) (square : v ^ 2 = -r)
    (frob : v ^ (64 * d + 31) = r ^ 15 * v) : False := by
  have order : v ^ 64 = 1 := by
    calc
      v ^ 64 = (v ^ 2) ^ 32 := by ring
      _ = r ^ 32 := by rw [square]; ring
      _ = 1 := root
  have reduce : v ^ (64 * d + 31) = v ^ 31 := by
    rw [pow_add, pow_mul, order, one_pow, one_mul]
  exact frobenius_leaf_obstruction hv hr h2 square (reduce ▸ frob)

/-- Ordinary-degree and high-line charges imply the numerical three-hit cap. -/
theorem ordinary_charge_bound (L e w c high weight : ℕ)
    (pairs : 3 * L + e + weight = 496)
    (degrees : w + 2 * c ≤ 2 * e) (leaves : w ≤ e + c)
    (cover : 32 ≤ w + high) (charge : 3 * high ≤ 4 * weight) : L ≤ 157 := by
  omega

#print axioms three_hit_lower
#print axioms two_hit_exact
#print axioms resolution_eighty
#print axioms resolution_one_sixty
#print axioms local_degree
#print axioms local_packing
#print axioms affine_upper
#print axioms four_hit_upper
#print axioms three_hit_upper
#print axioms frobenius_leaf_obstruction
#print axioms ordinary_charge_bound
#print axioms frobenius_leaf_obstruction_mod
end ProximityGap.PrizeSmallLines
