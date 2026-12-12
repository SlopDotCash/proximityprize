/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaddedDeepMca
import ArkLib.Research.ProximityGap.Frontier.CarbonListConstBaseObstructions
import ArkLib.Research.ProximityGap.Frontier.CarbonListConstHalfBase256
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerMcaDescent

/-! # Four-rate MCA failure from padded divided differences

At length `2 ^ 30`, the failure counts are 520093697, 792723457, 926941185 and
1000341505. These are upper bounds on first failure, with no lower-bound hypothesis.
-/
set_option autoImplicit false
set_option maxRecDepth 10000
namespace ProximityGap.SponsorPaddedDeepMca
open Finset Code ProximityPrize
open scoped NNReal ENNReal

/-- Quotient lengths. -/
def base : Fin 4 → ℕ := ![256,256,256,512]

/-- Quotient dimensions after the divided difference. -/
def dim : Fin 4 → ℕ := ![128,64,32,32]

/-- Full fibers of agreement before padding. -/
def hits : Fin 4 → ℕ := ![131,66,34,34]

/-- Explicit upper bounds on first MCA failure for an arbitrary fiber size. -/
def errors (i : Fin 4) (m : ℕ) : ℕ := (base i - hits i - 1) * m + 1

/-- The challenge collisions cost less than the margin left by retaining twice the budget. -/
theorem room {q h j : ℕ} (hj : j ≤ 128) (hh : h ≤ 512) (hq : h < q) :
    let B := q / 2 ^ 128
    j * (2 * B + 1).choose 2 < (q-h) * (2 * B + 1-B) := by
  intro B
  have hb : B * 2 ^ 128 ≤ q := Nat.div_mul_le_self _ _
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  rw [show 2 * B + 1-B = B + 1 by omega]
  by_cases hz : B = 0
  · simp [hz, hq]
  have h1 : j * ((2 * B + 1)*2) ≤ q-h :=
    (Nat.mul_le_mul_right _ hj).trans (by omega)
  calc
    _ ≤ j * (((2 * B + 1)*2)*B) := by
      rw [Nat.mul_assoc (2 * B + 1)]
      exact Nat.mul_le_mul_left j (Nat.div_le_self _ _)
    _ = j * ((2 * B + 1)*2) * B := (Nat.mul_assoc ..).symm
    _ ≤ (q-h) * B := Nat.mul_le_mul_right B h1
    _ < (q-h) * (B + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

variable {J I F : Type} [Field F] [DecidableEq F] [Fintype J]

/-- A dimension-129 scalar quotient list from the shifted reciprocal-tree count. -/
theorem half_list [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E] (hn : Fintype.card J = 256) :
    ((2 ^ 131 : ℕ) : ℕ∞) < Lambda (ReedSolomon.code E 129 : Set (J → F))
      (((Fintype.card J - 131 : ℕ) : ℝ) / (Fintype.card J : ℝ)) := by
  have hc : 256 * 2 ^ 131 < (CarbonListConstBaseObstructions.flatSet 6 7 130).card := by
    exact CarbonListConstHalfBase256.count_depth6_130
  have h := CarbonListConstBaseObstructions.smooth_dyadic_flat_exceeds E
    (d := 6) (b := 129) (v := 7) (m := 1) (width := 1) (B := 2 ^ 131)
    (by decide) (by decide) (by decide) one_pos one_pos hn hc
  rw [show Fintype.card J - 131 = (4 * 2^6 - 129 - 3) * 1 + 1 by omega]
  refine h.trans_le (Lambda_le_of_injective_comp (ι := J) (A := Fin 1 → F) (B := F)
    (C := ListInterpolationBoundary.words E 129 1)
    (D := (ReedSolomon.code E 129 : Set (J → F))) (e := fun x => x 0) ?_ ?_ _)
  · intro x y hxy
    funext i
    rw [Subsingleton.elim i 0]
    exact hxy
  · intro c hc
    exact hc 0

/-- Source lists large enough for a common omitted coordinate at all four rates. -/
theorem source [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E] (i : Fin 4)
    (hn : Fintype.card J = base i) :
    ((2 ^ 131 : ℕ) : ℕ∞) < Lambda (ReedSolomon.code E (dim i+1) : Set (J → F))
      (((Fintype.card J - hits i : ℕ) : ℝ) / (Fintype.card J : ℝ)) := by
  classical
  let := Fintype.ofFinite F
  by_cases hz : i = 0
  · subst i
    exact half_list E hn
  have ht : hits i = dim i + 1 + 1 + 0 := by fin_cases i <;> first | rfl | contradiction
  rw [ht]
  apply SmoothDeepMcaThreshold.smooth_list_lower E (a := 0) (by omega)
  rw [hn, pow_zero, Nat.mul_one, Nat.choose_eq_descFactorial_div_factorial]
  fin_cases i <;> first | contradiction | decide

variable [Fintype F] [Fintype I] [Nonempty I]

/-- Every smooth domain of length `base i * m` in a finite field smaller than `2 ^ 256`
violates the MCA tolerance at `errors i m` errors. -/
theorem failure (D : I ↪ F) [ReedSolomon.Smooth D] (i : Fin 4) {m : ℕ} (hm : 0 < m)
    (hn : Fintype.card I = m * base i) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) i) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (errors i m)) := by
  classical
  have hp : ∃ b : ℕ, base i = 2 ^ b := ⟨if i = 3 then 9 else 8, by fin_cases i <;> decide⟩
  obtain ⟨V, size, mem, fib, ⟨sm⟩, _⟩ := SmoothPowerMcaDescent.exists_smooth_base D hm hn hp
  let := sm
  let E := Function.Embedding.subtype (· ∈ V)
  let π (x : I) : V := ⟨D x ^ m, mem x⟩
  have hV : Fintype.card V = base i := (Fintype.card_coe _).trans size
  have hf (v : V) : (univ.filter fun x => π x = v).card = m := by
    simpa [π,Subtype.ext_iff] using fib v v.property
  have hq : Fintype.card V < Fintype.card F := by
    obtain ⟨e,he⟩ := SmoothDomainMcaEquivalence.coset_equiv E
    have hz : (0 : F) ∉ V := by
      intro h
      exact (mul_ne_zero (ReedSolomon.Smooth.a E).ne_zero (e ⟨0,h⟩).val.ne_zero) (he ⟨0,h⟩).symm
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by rw [card_insert_of_notMem hz]; omega : V.card < (insert 0 V).card)
      (card_le_univ _)
  let B := Fintype.card F / 2 ^ 128
  have hB : B < 2 ^ 128 := by dsimp [B]; omega
  have hkeep : Fintype.card V * (2 * B) < (2 ^ 131+1) * (Fintype.card V - hits i) := by
    rw [hV]
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hB.le)).trans_lt
    fin_cases i <;> decide
  have hd : prizeDimension (ι := I) i = dim i * m := by
    rw [prizeDimension,hn,Nat.mul_div_assoc _ (by fin_cases i <;> decide),Nat.mul_comm]
    exact congrArg (· * m) (by fin_cases i <;> decide)
  have hδ : (1-gridPt (ι := I) (errors i m)) * (Fintype.card I : ℝ≥0) ≤
      ((hits i*m + (m - 1) : ℕ) : ℝ≥0) := by
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub]
    exact_mod_cast (show Fintype.card I - errors i m ≤ hits i*m + (m - 1) by
      rw [hn]; fin_cases i <;> norm_num [errors,base,hits] <;> omega)
  rw [hd,epsMCA_interleaved_eq]
  refine (FourRateSmoothMca128.prize_band _ Fintype.card_pos).2.trans_le
    (PaddedDeepMca.transfer D E π hm (j := dim i) (t := hits i) (L := 2 * B)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide)
      (by rw [hV]; fin_cases i <;> decide) (fun _ => rfl) hf (source E i hV) hkeep
      (room (by fin_cases i <;> decide) (by rw [hV]; fin_cases i <;> decide) hq) _ hδ)

/-- Failure counts in descending order of rate at the sponsor length. -/
def ceiling : Fin 4 → ℕ := ![520093697,792723457,926941185,1000341505]

/-- Upper bounds at the sponsor length, every admissible field and every positive width. -/
theorem production (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D]
    (field : Fintype.card F < 2 ^ 256) (i : Fin 4) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) i) :
        Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2 ^ 30)) (ceiling i)) := by
  let m := 2 ^ 30 / base i
  have he : ceiling i = errors i m := by fin_cases i <;> decide
  rw [he]
  exact failure D i (by fin_cases i <;> decide)
    (by rw [Fintype.card_fin]; fin_cases i <;> decide) field width

#print axioms room
#print axioms source
#print axioms failure
#print axioms production
end ProximityGap.SponsorPaddedDeepMca
