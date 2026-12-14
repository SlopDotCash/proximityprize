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
1000341505. The corresponding MCA errors strictly exceed the inverse powers of two
with exponents 125, 58, 124 and 89 respectively. The counts bound first failure from above.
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

/-- Exponents used in the four bad-label budgets. -/
def densityBits : Fin 4 → ℕ := ![125,58,124,89]

/-- Strict lower bounds on the scalar list sizes before we reserve a fiber. -/
def sourceFloor (i : Fin 4) : ℕ :=
  if i = 0 then 6333192075776136440857107281427975634943
  else ((base i).choose (hits i) - 1) / base i

/-- Retaining an extra eighth of the budget suffices even after pair collisions.
The final extra candidate makes the inequality strict for small budgets. -/
theorem density_room {q h j B : ℕ} (hj : j ≤ 128) (hh : h ≤ 512)
    (hq : h < q) (hb : 4096 * B ≤ q) :
    j * (B + B / 8 + 1).choose 2 < (q-h) * (B + B / 8 + 1-B) := by
  by_cases hz : B = 0
  · subst B
    simp [hq]
  have h1 : 8 * j * (2 * B + 1) ≤ q-h :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hj)).trans (by omega)
  have h2 : (B + B / 8 + 1).choose 2 ≤ (2 * B + 1) * B := by
    apply (Nat.choose_le_choose 2 (by omega : B + B / 8 + 1 ≤ 2 * B + 1)).trans
    rw [Nat.choose_two_right, Nat.add_sub_cancel,
      show (2 * B + 1) * (2 * B) = ((2 * B + 1) * B) * 2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    _ ≤ 8 * (j * ((2 * B + 1) * B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
    _ = 8 * j * (2 * B + 1) * B := by ring
    _ ≤ (q-h) * B := Nat.mul_le_mul_right _ h1
    _ < (q-h) * (8 * (B + B / 8 + 1-B)) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    _ = _ := by ring

/-- The retained list fits after reserving a fiber, throughout the field range. -/
theorem density_keep (i : Fin 4) {q : ℕ} (field : q < 2 ^ 256) :
    let B := q / 2 ^ densityBits i
    base i * (B + B / 8) < (sourceFloor i + 1) * (base i - hits i) := by
  intro B
  have hB : B ≤ 2 ^ (256 - densityBits i) := by
    dsimp only [B]
    fin_cases i <;> norm_num [densityBits] <;> omega
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add hB (Nat.div_le_div_right hB))).trans_lt
  simp only [sourceFloor, Nat.choose_eq_descFactorial_div_factorial]
  fin_cases i <;> decide

variable {J I F : Type} [Field F] [DecidableEq F] [Fintype J]

/-- A dimension-129 scalar quotient list from the shifted reciprocal-tree count. -/
theorem half_list_density [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E]
    (hn : Fintype.card J = 256) :
    (sourceFloor 0 : ℕ∞) < Lambda (ReedSolomon.code E 129 : Set (J → F))
      (((Fintype.card J - 131 : ℕ) : ℝ) / (Fintype.card J : ℝ)) := by
  have h := CarbonListConstBaseObstructions.smooth_dyadic_flat_exceeds E
    (d := 6) (b := 129) (v := 7) (m := 1) (width := 1) (B := sourceFloor 0)
    (by decide) (by decide) (by decide) one_pos one_pos hn
    CarbonListConstHalfBase256.count_depth6_130_density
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

/-- The previous common list threshold is available at every rate. -/
theorem sourceFloor_ge (i : Fin 4) : 2 ^ 131 ≤ sourceFloor i := by
  simp only [sourceFloor, Nat.choose_eq_descFactorial_div_factorial]
  fin_cases i <;> decide

/-- Original half-rate list bound. -/
theorem half_list [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E] (hn : Fintype.card J = 256) :
    ((2 ^ 131 : ℕ) : ℕ∞) < Lambda (ReedSolomon.code E 129 : Set (J → F))
      (((Fintype.card J - 131 : ℕ) : ℝ) / (Fintype.card J : ℝ)) :=
  lt_of_le_of_lt (by exact_mod_cast sourceFloor_ge 0) (half_list_density E hn)

/-- Source lists large enough for a common omitted coordinate at all four rates. -/
theorem source_density [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E] (i : Fin 4)
    (hn : Fintype.card J = base i) :
    (sourceFloor i : ℕ∞) < Lambda (ReedSolomon.code E (dim i+1) : Set (J → F))
      (((Fintype.card J - hits i : ℕ) : ℝ) / (Fintype.card J : ℝ)) := by
  classical
  let := Fintype.ofFinite F
  by_cases hz : i = 0
  · subst i
    exact half_list_density E hn
  have ht : hits i = dim i + 1 + 1 + 0 := by fin_cases i <;> first | rfl | contradiction
  rw [ht]
  apply SmoothDeepMcaThreshold.smooth_list_lower E (a := 0) (by omega)
  rw [hn, pow_zero, Nat.mul_one, Nat.choose_eq_descFactorial_div_factorial]
  simp only [sourceFloor, Nat.choose_eq_descFactorial_div_factorial]
  fin_cases i <;> first | contradiction | decide

/-- Original uniform list bound. -/
theorem source [Finite F] (E : J ↪ F) [ReedSolomon.Smooth E] (i : Fin 4)
    (hn : Fintype.card J = base i) :
    ((2 ^ 131 : ℕ) : ℕ∞) < Lambda (ReedSolomon.code E (dim i+1) : Set (J → F))
      (((Fintype.card J - hits i : ℕ) : ℝ) / (Fintype.card J : ℝ)) :=
  lt_of_le_of_lt (by exact_mod_cast sourceFloor_ge i) (source_density E i hn)

variable [Fintype F] [Fintype I] [Nonempty I]

/-- A quantitative count of bad labels, before relaxing the integer rounding. -/
theorem failure_count (D : I ↪ F) [ReedSolomon.Smooth D] (i : Fin 4) {m : ℕ} (hm : 0 < m)
    (hn : Fintype.card I = m * base i) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ((Fintype.card F / 2 ^ densityBits i + 1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤ epsMCA (F := F)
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
  let B := Fintype.card F / 2 ^ densityBits i
  have hB : 4096 * B ≤ Fintype.card F :=
    (Nat.mul_le_mul_right B (by fin_cases i <;> decide : 4096 ≤ 2 ^ densityBits i)).trans
      (Nat.mul_div_le _ _)
  have hkeep : Fintype.card V * (B + B / 8) <
      (sourceFloor i + 1) * (Fintype.card V - hits i) := by
    rw [hV]
    exact density_keep i field
  have hd : prizeDimension (ι := I) i = dim i * m := by
    rw [prizeDimension,hn,Nat.mul_div_assoc _ (by fin_cases i <;> decide),Nat.mul_comm]
    exact congrArg (· * m) (by fin_cases i <;> decide)
  have hδ : (1-gridPt (ι := I) (errors i m)) * (Fintype.card I : ℝ≥0) ≤
      ((hits i*m + (m - 1) : ℕ) : ℝ≥0) := by
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub]
    exact_mod_cast (show Fintype.card I - errors i m ≤ hits i*m + (m - 1) by
      rw [hn]; fin_cases i <;> norm_num [errors,base,hits] <;> omega)
  rw [hd,epsMCA_interleaved_eq]
  exact PaddedDeepMca.transfer D E π hm (j := dim i) (t := hits i) (L := B + B / 8)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by rw [hV]; fin_cases i <;> decide) (fun _ => rfl) hf (source_density E i hV) hkeep
    (density_room (by fin_cases i <;> decide) (by rw [hV]; fin_cases i <;> decide) hq hB) _ hδ

/-- Bad-label density exceeds the reciprocal of the rate-specific denominator. -/
theorem failure_density (D : I ↪ F) [ReedSolomon.Smooth D] (i : Fin 4) {m : ℕ} (hm : 0 < m)
    (hn : Fintype.card I = m * base i) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ((2 ^ densityBits i : ℕ) : ℝ≥0∞)⁻¹ < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) i) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (errors i m)) := by
  refine lt_of_lt_of_le ?_ (failure_count D i hm hn field width)
  have hq : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hd : 0 < 2 ^ densityBits i := by positivity
  have hz : ((2 ^ densityBits i : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd.ne'
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl hq) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (Or.inl hz) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast (show Fintype.card F < (Fintype.card F / 2 ^ densityBits i + 1) *
      2 ^ densityBits i by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hd)

/-- Every smooth domain of length `base i * m` in a finite field smaller than `2 ^ 256`
violates the MCA tolerance at `errors i m` errors. -/
theorem failure (D : I ↪ F) [ReedSolomon.Smooth D] (i : Fin 4) {m : ℕ} (hm : 0 < m)
    (hn : Fintype.card I = m * base i) (field : Fintype.card F < 2 ^ 256)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := I) i) : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) (errors i m)) := by
  refine (FourRateSmoothMca128.prize_band (Fintype.card F) Fintype.card_pos).2.trans_le
    (le_trans ?_ (failure_count D i hm hn field width))
  apply ENNReal.div_le_div_right
  exact_mod_cast Nat.add_le_add_right (Nat.div_le_div_left
    (by fin_cases i <;> decide : 2 ^ densityBits i ≤ 2 ^ 128)
    (by positivity : 0 < 2 ^ densityBits i) (a := Fintype.card F)) 1

/-- Failure counts in descending order of rate at the sponsor length. -/
def ceiling : Fin 4 → ℕ := ![520093697,792723457,926941185,1000341505]

/-- Strict density bounds at the sponsor length for every positive width. -/
theorem production_density (D : Fin (2 ^ 30) ↪ F) [ReedSolomon.Smooth D]
    (field : Fintype.card F < 2 ^ 256) (i : Fin 4) (width : ℕ) [NeZero width] :
    ((2 ^ densityBits i : ℕ) : ℝ≥0∞)⁻¹ < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2 ^ 30)) i) :
        Set (Fin (2 ^ 30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2 ^ 30)) (ceiling i)) := by
  let m := 2 ^ 30 / base i
  have he : ceiling i = errors i m := by fin_cases i <;> decide
  rw [he]
  exact failure_density D i (by fin_cases i <;> decide)
    (by rw [Fintype.card_fin]; fin_cases i <;> decide) field width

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

#print axioms density_room
#print axioms density_keep
#print axioms source_density
#print axioms failure_count
#print axioms failure_density
#print axioms production_density
#print axioms room
#print axioms source
#print axioms failure
#print axioms production
end ProximityGap.SponsorPaddedDeepMca
