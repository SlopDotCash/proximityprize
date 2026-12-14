/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PaddedDeepMca
import ArkLib.Research.ProximityGap.Frontier.SmoothDomainMcaEquivalence
import ArkLib.Research.ProximityGap.Frontier.SmoothPowerMcaDescent

/-! # Padded MCA failures over several field-size ranges

Adapt the power projection of `SponsorPaddedDeepMca.failure`. A single spare candidate
suffices for the divided difference when the quotient dimension is small and the field
has at most 2^244 elements. At half rate use a quotient of length 64 through
2^181 and a quotient of length 128 for the larger range.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

namespace ProximityGap.WindowPaddedMca
open Code Finset ProximityPrize
open scoped NNReal ENNReal

variable {J I F : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype J] [Fintype I]

/-- The field has enough evaluation points to separate a list of size just one
above the budget. The strict inequality also covers a zero budget. -/
theorem room {q h j : ℕ} (hj : j ≤ 64) (hh : h ≤ 256) (hq : h < q) (limit : q ≤ 2^244) :
    let B := q / 2^128
    j * (B+1).choose 2 < (q-h) * (B+1-B) := by
  intro B
  have hB : B * 2^128 ≤ q := Nat.div_mul_le_self _ _
  rw [show B+1-B = 1 by omega, Nat.mul_one, Nat.choose_two_right, Nat.add_sub_cancel]
  have hb : (B+1) * B ≤ (2^116+1) * B := Nat.mul_le_mul_right B (by omega)
  have hj' := Nat.mul_le_mul_right ((B+1) * B / 2) hj
  omega

/-- A quotient of length h contributes j+2 full fibers plus m−1 or m extra sites.
The count `A` is a strict lower bound for a list before reserving one fiber. -/
theorem bad_of_count [Nonempty I] (D : I ↪ F) [ReedSolomon.Smooth D]
    {m h j A B L k extra : ℕ} (hextra : extra ≤ 1)
    (hm : 0 < m) (hj : 0 < j)
    (ht : j+2 < h) (hn : Fintype.card I = m*h) (hp : ∃ b : ℕ, h = 2^b)
    (lo : j*m + extra ≤ k) (hi : k < (j+2)*m)
    (count : h*A < h.choose (j+2))
    (keep : h*L < (A+1)*(h-(j+2)))
    (separate : h < Fintype.card F →
      j * (L+1).choose 2 < (Fintype.card F-h)*(L+1-B))
    (width : ℕ) [NeZero width] :
    ((B+1 : ℕ) : ℝ≥0∞) / Fintype.card F ≤ epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) ((h-(j+3))*m+1-extra)) := by
  classical
  obtain ⟨V, size, mem, fib, ⟨sm⟩, _⟩ := SmoothPowerMcaDescent.exists_smooth_base D hm hn hp
  let := sm
  let E := Function.Embedding.subtype (· ∈ V)
  let π (x : I) : V := ⟨D x ^ m, mem x⟩
  have hV : Fintype.card V = h := (Fintype.card_coe _).trans size
  have hf (v : V) : (univ.filter fun x => π x = v).card = m := by
    simpa [π,Subtype.ext_iff] using fib v v.property
  have hq : Fintype.card V < Fintype.card F := by
    obtain ⟨e,he⟩ := SmoothDomainMcaEquivalence.coset_equiv E
    have hz : (0 : F) ∉ V := by
      intro h0
      exact (mul_ne_zero (ReedSolomon.Smooth.a E).ne_zero (e ⟨0,h0⟩).val.ne_zero) (he ⟨0,h0⟩).symm
    rw [Fintype.card_coe]
    exact lt_of_lt_of_le (by rw [card_insert_of_notMem hz]; omega : V.card < (insert 0 V).card)
      (card_le_univ _)
  have hlist := SmoothDeepMcaThreshold.smooth_list_lower E (k := j+1) (a := 0) (L := A)
    (by omega) (by simpa [hV] using count)
  have hδ : (1-gridPt (ι := I) ((h-(j+3))*m+1-extra)) * (Fintype.card I : ℝ≥0) ≤
      (((j+2)*m + (m - 1 + extra) : ℕ) : ℝ≥0) := by
    rw [tsub_mul,one_mul,gridPt_mul_card,← Nat.cast_tsub]
    have he : (h-(j+3))*m + (j+2)*m + m = Fintype.card I := by
      rw [← Nat.add_mul, ← Nat.succ_mul, hn, Nat.mul_comm m]
      congr 1
      omega
    exact_mod_cast (show Fintype.card I - ((h-(j+3))*m+1-extra) ≤ (j+2)*m + (m - 1 + extra) by omega)
  rw [epsMCA_interleaved_eq]
  exact PaddedDeepMca.transfer_padded D E π hextra hm (j := j) (t := j+2) (L := L)
      hj (by omega) (by omega) (fun _ => rfl) hf hlist (by rw [hV]; exact keep)
      (by rw [hV]; exact separate (by rwa [hV] at hq)) lo hi _ hδ

/-- Taking the retained list only one above the prize budget suffices for small fields. -/
theorem failure_of_count [Nonempty I] (D : I ↪ F) [ReedSolomon.Smooth D]
    {m h j A k extra : ℕ} (hextra : extra ≤ 1)
    (hm : 0 < m) (hj : 0 < j) (hshort : j ≤ 64) (hh : h ≤ 256)
    (ht : j+2 < h) (hn : Fintype.card I = m*h) (hp : ∃ b : ℕ, h = 2^b)
    (lo : j*m + extra ≤ k) (hi : k < (j+2)*m) (limit : Fintype.card F ≤ 2^244)
    (count : h*A < h.choose (j+2))
    (keep : h*(Fintype.card F / 2^128) < (A+1)*(h-(j+2)))
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (I → F)) ^⋈ (Fin width))
      (gridPt (ι := I) ((h-(j+3))*m+1-extra)) := by
  refine (FourRateSmoothMca128.prize_band _ Fintype.card_pos).2.trans_le
    (bad_of_count D hextra hm hj ht hn hp lo hi count keep (fun hq => room hshort hh hq limit) width)

/-- Quotient lengths in descending rate order. -/
def base : Fin 4 → ℕ := ![64,128,128,256]

/-- Dimensions after taking the divided difference. -/
def dim : Fin 4 → ℕ := ![32,32,16,16]

/-- First-failure upper bounds at block length 2^30. -/
def ceiling : Fin 4 → ℕ := ![486539265,780140545,914358273,994050049]

/-- Field-size exponents supported by the four quotient counts. -/
def fieldExponent : Fin 4 → ℕ := ![181,223,192,210]

/-- Each rate-specific estimate includes the common window. -/
theorem covers_window (i : Fin 4) : 2^181 ≤ (2:ℕ)^fieldExponent i := by
  fin_cases i <;> decide

/-- Use the whole product-fiber count at each rate. The admissible dimension
interval is measured before rounding the number of bad challenges. -/
theorem production_with_padding (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (i : Fin 4) (limit : Fintype.card F ≤ 2^fieldExponent i) {k extra : ℕ} (hextra : extra ≤ 1)
    (lo : prizeDimension (ι := Fin (2^30)) i + extra ≤ k) (hi : k < (dim i+2)*(2^30 / base i))
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k :
        Set (Fin (2^30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2^30)) (ceiling i - extra)) := by
  let m := 2^30 / base i
  have hd : prizeDimension (ι := Fin (2^30)) i = dim i * m := by
    rw [prizeDimension, Fintype.card_fin]
    unfold m
    fin_cases i <;> decide
  have he : ceiling i = (base i-(dim i+3))*m+1 := by unfold m; fin_cases i <;> decide
  rw [hd] at lo
  rw [he]
  let A := ((base i).choose (dim i+2) - 1) / base i
  have bound : Fintype.card F ≤ 2^244 :=
    limit.trans (by fin_cases i <;> decide)
  refine failure_of_count D (m := m) (h := base i) (j := dim i) (A := A) hextra
    (by unfold m; fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by rw [Fintype.card_fin]; unfold m; fin_cases i <;> decide)
    ⟨![6,7,7,8] i, by fin_cases i <;> decide⟩ lo hi bound ?_ ?_ width
  · unfold A
    rw [Nat.choose_eq_descFactorial_div_factorial]
    fin_cases i <;> decide
  · have hB : Fintype.card F / 2^128 ≤ 2^fieldExponent i / 2^128 :=
      Nat.div_le_div_right limit
    apply (Nat.mul_le_mul_left _ hB).trans_lt
    unfold A
    rw [Nat.choose_eq_descFactorial_div_factorial]
    fin_cases i <;> decide

/-- Exact-rate dimensions use all but one site of the reserved fiber. -/
theorem production_by_rate (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (i : Fin 4) (limit : Fintype.card F ≤ 2^fieldExponent i) {k : ℕ}
    (lo : prizeDimension (ι := Fin (2^30)) i ≤ k) (hi : k < (dim i+2)*(2^30 / base i))
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k :
        Set (Fin (2^30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2^30)) (ceiling i)) :=
  production_with_padding D i limit (extra := 0) (by decide) lo hi width

/-- All four sponsor dimensions, all smooth domains and every positive width.
No primality, prime count or exceptional set is needed in this field range. -/
theorem production_band (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (limit : Fintype.card F ≤ 2^181) (i : Fin 4) {k : ℕ}
    (lo : prizeDimension (ι := Fin (2^30)) i ≤ k) (hi : k < (dim i+2)*(2^30 / base i))
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k :
        Set (Fin (2^30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2^30)) (ceiling i)) :=
  production_by_rate D i (limit.trans (covers_window i)) lo hi width

/-- Specialize to the exact four prize dimensions. -/
theorem production (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (limit : Fintype.card F ≤ 2^181) (i : Fin 4) (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D (prizeDimension (ι := Fin (2^30)) i) :
        Set (Fin (2^30) → F)) ^⋈ (Fin width)) (gridPt (ι := Fin (2^30)) (ceiling i)) := by
  refine production_band D limit i le_rfl ?_ width
  rw [prizeDimension, Fintype.card_fin]
  fin_cases i <;> decide

/-- At half rate a longer quotient extends the field range beyond 2^181. -/
theorem half_244 (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (limit : Fintype.card F ≤ 2^244) {k extra : ℕ} (hextra : extra ≤ 1)
    (lo : prizeDimension (ι := Fin (2^30)) 0 + extra ≤ k) (hi : k < 66 * 2^23)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (Fin (2^30) → F)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2^30)) (511705089 - extra)) := by
  rw [prizeDimension, Fintype.card_fin] at lo
  let A := (Nat.choose 128 66 - 1) / 128
  refine failure_of_count D (m := 2^23) (h := 128) (j := 64) (A := A) hextra
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; decide) ⟨7, by decide⟩ lo hi limit ?_ ?_ width
  · simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · have hB : Fintype.card F / 2^128 ≤ 2^244 / 2^128 := Nat.div_le_div_right limit
    apply (Nat.mul_le_mul_left _ hB).trans_lt
    simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide

/-- At quarter rate a shorter quotient saves 25,165,824 errors up to 2^173. -/
theorem quarter_173 (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (limit : Fintype.card F ≤ 2^173) {k extra : ℕ} (hextra : extra ≤ 1)
    (lo : prizeDimension (ι := Fin (2^30)) 1 + extra ≤ k) (hi : k < 18 * 2^24)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (Fin (2^30) → F)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2^30)) (754974721 - extra)) := by
  rw [prizeDimension, Fintype.card_fin] at lo
  let A := (Nat.choose 64 18 - 1) / 64
  refine failure_of_count D (m := 2^24) (h := 64) (j := 16) (A := A) hextra
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; decide) ⟨6, by decide⟩ lo hi (limit.trans (by decide)) ?_ ?_ width
  · simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · have hB : Fintype.card F / 2^128 ≤ 2^173 / 2^128 := Nat.div_le_div_right limit
    apply (Nat.mul_le_mul_left _ hB).trans_lt
    simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide

/-- At rate one sixteenth a shorter quotient saves 12,582,912 errors up to 2^168. -/
theorem sixteenth_168 (D : Fin (2^30) ↪ F) [ReedSolomon.Smooth D]
    (limit : Fintype.card F ≤ 2^168) {k extra : ℕ} (hextra : extra ≤ 1)
    (lo : prizeDimension (ι := Fin (2^30)) 3 + extra ≤ k) (hi : k < 10 * 2^23)
    (width : ℕ) [NeZero width] :
    ((prizeThreshold : ℝ≥0) : ℝ≥0∞) < epsMCA (F := F)
      ((ReedSolomon.code D k : Set (Fin (2^30) → F)) ^⋈ (Fin width))
      (gridPt (ι := Fin (2^30)) (981467137 - extra)) := by
  rw [prizeDimension, Fintype.card_fin] at lo
  let A := (Nat.choose 128 10 - 1) / 128
  refine failure_of_count D (m := 2^23) (h := 128) (j := 8) (A := A) hextra
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [Fintype.card_fin]; decide) ⟨7, by decide⟩ lo hi (limit.trans (by decide)) ?_ ?_ width
  · simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide
  · have hB : Fintype.card F / 2^128 ≤ 2^168 / 2^128 := Nat.div_le_div_right limit
    apply (Nat.mul_le_mul_left _ hB).trans_lt
    simp only [A, Nat.choose_eq_descFactorial_div_factorial]
    decide

#print axioms half_244
#print axioms quarter_173
#print axioms sixteenth_168
#print axioms production_with_padding
#print axioms production_by_rate
#print axioms production_band
#print axioms room
#print axioms bad_of_count
#print axioms failure_of_count
#print axioms production

end ProximityGap.WindowPaddedMca
