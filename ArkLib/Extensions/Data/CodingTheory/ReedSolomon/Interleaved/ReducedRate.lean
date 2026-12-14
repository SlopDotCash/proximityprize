/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregor Mitscha-Baude, Alexander Hicks, Ilia Vlasov

Reduced-rate argument adapted from mitschabaude-bot/ArkLib at
93fd4833b88fb0b964a29d9ca8cbbcd7ca781ba4 and the canonical interleaving proof.
-/
import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved

/-!
# Reduced-rate Johnson bounds for interleaved Reed–Solomon codes

The strict bound on agreement allows `m - 1` in the rate while retaining dimension `m`
in the code. When `1 < m ≤ n`, the radius is strictly larger at the same slack. The list
bound grows as well. The argument applies to arbitrary injective evaluation domains and
all finite interleaving widths.
-/

namespace ReedSolomon.Interleaved

open NNReal

/-- An interleaved code of dimension `m` has the Johnson list bound at the reduced rate. -/
theorem interleavedCodeSet_isListDecodable_reducedRate {F : Type*} [Field F]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (domain : ι ↪ F) (m k : ℕ) (hm : 1 < m)
    (η : ℝ≥0) (hη : 0 < η) :
    Code.IsListDecodable
      (Code.interleavedCodeSet (κ := Fin k) (ReedSolomon.code domain m : Set (ι → F)))
      (1 - (ReedSolomon.sqrtRate (m - 1) domain) - η)
      (1 / (2 * η * (ReedSolomon.sqrtRate (m - 1) domain))) := by
  classical
  have hnpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hs : 0 < (ReedSolomon.sqrtRate (m - 1) domain : ℝ) :=
    ReedSolomon.sqrtRate_pos (Nat.sub_pos_of_lt hm)
  have hηR : (0 : ℝ) < (η : ℝ) := by exact_mod_cast hη
  refine Code.isListDecodable_of_forall_finset_card_le fun y T hT => ?_
  have hpair : ∀ c ∈ Code.interleavedCodeSet (κ := Fin k)
      (ReedSolomon.code domain m : Set (ι → F)), ∀ c' ∈ Code.interleavedCodeSet (κ := Fin k)
      (ReedSolomon.code domain m : Set (ι → F)), c ≠ c' →
      (Code.agree c c' : ℝ)
        ≤ (ReedSolomon.sqrtRate (m - 1) domain : ℝ) ^ 2 * (Fintype.card ι : ℝ) := by
    intro c hc c' hc' hne
    have h1 : Code.agree c c' ≤ min (m - 1) (Fintype.card ι) :=
      le_min (Nat.le_sub_one_of_lt (agree_lt_of_mem_interleavedCodeSet hc hc' hne))
        Code.agree_le_card
    have h2 : (Code.agree c c' : ℝ) ≤ min ((m - 1 : ℕ) : ℝ) (Fintype.card ι) := by
      exact_mod_cast h1
    rw [ReedSolomon.sqrtRate_sq, div_mul_cancel₀ _ (ne_of_gt hnpos)]
    exact h2
  have hbound := Code.card_le_of_pairwise_agree_le hs hηR hpair y T hT
  refine hbound.trans (le_of_eq ?_)
  push_cast
  ring

/-- At positive dimension at most the block length, lowering the rate index strictly
increases the real radius at fixed slack. -/
theorem radius_lt_reducedRate {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    (domain : ι ↪ F) {m : ℕ} (hm : 0 < m) (hle : m ≤ Fintype.card ι) (η : ℝ) :
    1 - (ReedSolomon.sqrtRate m domain : ℝ) - η <
      1 - (ReedSolomon.sqrtRate (m - 1) domain : ℝ) - η := by
  have hsq : (ReedSolomon.sqrtRate (m - 1) domain : ℝ) ^ 2 <
      (ReedSolomon.sqrtRate m domain : ℝ) ^ 2 := by
    rw [ReedSolomon.sqrtRate_sq, ReedSolomon.sqrtRate_sq,
      min_eq_left (show ((m - 1 : ℕ) : ℝ) ≤ Fintype.card ι by
        exact_mod_cast Nat.le_trans (Nat.sub_le m 1) hle),
      min_eq_left (show (m : ℝ) ≤ Fintype.card ι by exact_mod_cast hle)]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.sub_lt hm (by decide : 0 < 1))
      (by exact_mod_cast hm.trans_le hle)
  have ht : (ReedSolomon.sqrtRate (m - 1) domain : ℝ) <
      (ReedSolomon.sqrtRate m domain : ℝ) :=
    lt_of_not_ge fun hg => hsq.not_ge (pow_le_pow_left₀ (by positivity) hg 2)
  linarith

end ReedSolomon.Interleaved

#print axioms ReedSolomon.Interleaved.interleavedCodeSet_isListDecodable_reducedRate
#print axioms ReedSolomon.Interleaved.radius_lt_reducedRate
