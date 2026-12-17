/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import ArkLib.Research.ProximityGap.Frontier._G102PairConcentrationDepthFiveNoGo

/-!
# S16L07: depth five is out of reach of *every* pair statistic, even at square-root level

G102 (`_G102PairConcentrationDepthFiveNoGo.lean`) exhibits a set of about `2^30` naturals whose
pair-sum concentration is at the Stepanov level `2^22` and whose depth-5 equal-sum mass `J₅`
exceeds the production depth-5 Wick share.  Its witness, however, has additive energy
`E₂ ≈ 2^82 > (16/3)·n^{5/2}` and a rich-shift tail above the Szemerédi–Trotter profile, so it
leaves open whether the *full* pair package available for multiplicative subgroups
(Heath-Brown–Konyagin energy `E₂ ≪ n^{5/2}`, Szemerédi–Trotter/Stepanov rich-shift tails
`#{c : r(c) ≥ τ} ≪ n³/τ³`, the uniform Stepanov machinery of arXiv 2611.28533) could absorb
depth five.

**This file closes that loophole in the strongest form.**  The same Erdős–Turán ⊕ interval
hybrid, taken at `(b, M) = (33554393, 32)` (`b` prime, `|S| = 32·b ≈ 2^30 - 2^11`), has

* pair-sum concentration `≤ 64` (near-Sidon),
* additive energy `Σ_c r(c)² ≤ 64·|S|²` — square-root-scale cancellation at depth two, far
  below what is proved (or even true up to a constant) for `μ_{2^30}` — and hence every
  rich-shift tail `τ³·#{c : r(c) ≥ τ} ≤ 64³·#{c : r(c) ≥ 1}`,

and nevertheless `J₅(S) · C(110,5)² · 105! > 219‼ · (2^30)^5`, i.e. its depth-5 equal-sum mass
exceeds the **full** production Wick budget allotted to depth five (probe: by `2^{3.53}`).

Consequence: no envelope that sees only `|S|` and pair statistics (concentration, energy, the
whole pair-count distribution) can discharge depth five, **even if the true square-root-scale
pair statistics of `μ_n` were proved**.  A depth-five certificate must see the multiplicative
structure of `μ_n` at a level above pairs (triple concentration as in G103, or a bilinear
incidence statement on Γ-invariant weights as in `_S16L07BilinearSzTDepthFiveConsumer.lean`).

Probe: `scripts/probes/s16_l07_depth5_ledger.py` (Part F) →
`scripts/probes/_out_s16_l07_depth5_ledger.txt`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L07NearSidonDepthFiveNoGo

open Finset
open scoped Nat
open ArkLib.ProximityGap.Frontier.G102PairConcentrationDepthFiveNoGo

/-- The sum of pair counts over any window of targets is at most `|S|²`. -/
theorem sum_pairCount_le (S : Finset ℕ) (T : Finset ℕ) :
    ∑ c ∈ T, pairCount S c ≤ S.card ^ 2 := by
  classical
  unfold pairCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ q ∈ S ×ˢ S, ∑ c ∈ T, (if q.1 + q.2 = c then 1 else 0)
      ≤ ∑ _q ∈ S ×ˢ S, 1 := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp
    _ = S.card ^ 2 := by simp [Finset.card_product, sq]

/-- Pair energy over a target window is at most (max pair count) · `|S|²`. -/
theorem sum_pairCount_sq_le (S : Finset ℕ) (T : Finset ℕ) {M : ℕ}
    (hM : ∀ c, pairCount S c ≤ M) :
    ∑ c ∈ T, pairCount S c ^ 2 ≤ M * S.card ^ 2 := by
  calc ∑ c ∈ T, pairCount S c ^ 2 ≤ ∑ c ∈ T, M * pairCount S c := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [sq]
        exact Nat.mul_le_mul_right _ (hM c)
    _ = M * ∑ c ∈ T, pairCount S c := by rw [Finset.mul_sum]
    _ ≤ M * S.card ^ 2 := Nat.mul_le_mul_left _ (sum_pairCount_le S T)

/-- Every rich-shift tail of a set with pair concentration `≤ M` obeys
`τ³ · #{c ∈ T : pairCount c ≥ τ} ≤ M³ · |T|` (empty above `M`). -/
theorem rich_tail_le (S : Finset ℕ) (T : Finset ℕ) {M : ℕ}
    (hM : ∀ c, pairCount S c ≤ M) (τ : ℕ) :
    τ ^ 3 * (T.filter fun c => τ ≤ pairCount S c).card ≤ M ^ 3 * T.card := by
  by_cases hle : τ ≤ M
  · exact Nat.mul_le_mul (Nat.pow_le_pow_left hle 3) (Finset.card_filter_le _ _)
  · have hempty : (T.filter fun c => τ ≤ pairCount S c) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun c _ h => hle ?_
      exact h.trans (hM c)
    simp [hempty]

/-- Kernel inequality: the Cauchy–Schwarz floor of the near-Sidon hybrid at
`(b, M) = (33554393, 32)` exceeds the production depth-5 Wick share. -/
theorem nearSidon_depth5_kernel :
    (5 * (10 * 32 * 33554393 ^ 2 + 32) + 1) *
        (Nat.doubleFactorial 219 * (2 ^ 30) ^ 5)
      < ((33554393 * 32) ^ 5) ^ 2 * (Nat.choose 110 5 ^ 2 * (105)!) := by
  rw [choose_110_5]
  decide

theorem prime_33554393 : (33554393 : ℕ).Prime := by norm_num

/-- **Headline no-go (pair statistics at square-root level are insufficient at depth five).**
There is a set `S ⊂ ℕ` with `|S| = 32 · 33554393 ≤ 2^30`, pair-sum concentration at most `64`,
pair energy over its whole sum range at most `64 · |S|²`, every rich-shift tail bounded by
`64³ · (range size)`, and yet depth-5 equal-sum mass strictly above the production depth-5 share
of one full Wick budget at `(n, r) = (2^30, 110)`. -/
theorem depth5_nearSidon_pair_profile_no_go :
    ∃ S : Finset ℕ,
      S.card = 33554393 * 32 ∧ S.card ≤ 2 ^ 30 ∧
      (∀ c : ℕ, pairCount S c ≤ 64) ∧
      (∀ T : Finset ℕ, ∑ c ∈ T, pairCount S c ^ 2 ≤ 64 * S.card ^ 2) ∧
      (∀ T : Finset ℕ, ∀ τ : ℕ,
        τ ^ 3 * (T.filter fun c => τ ≤ pairCount S c).card ≤ 64 ^ 3 * T.card) ∧
      Nat.doubleFactorial 219 * (2 ^ 30) ^ 5 <
        equalSumTuplePairs 5 S * (Nat.choose 110 5 ^ 2 * (105)!) := by
  have hp : (33554393 : ℕ).Prime := prime_33554393
  have hM : (0 : ℕ) < 32 := by norm_num
  have hcard := card_hybrid hp.pos hM
  have hconc : ∀ c : ℕ, pairCount (hybrid 33554393 32) c ≤ 64 := by
    intro c
    have := pairCount_hybrid_le (p := 33554393) (M := 32) hp (by norm_num) hM c
    simpa using this
  refine ⟨hybrid 33554393 32, hcard, by rw [hcard]; norm_num, hconc,
    fun T => sum_pairCount_sq_le _ T hconc,
    fun T τ => rich_tail_le _ T hconc τ, ?_⟩
  have hfloor := cs_floor_of_bounded (s := 5)
    (L := 10 * 32 * 33554393 ^ 2 + 32) (S := hybrid 33554393 32) (hybrid_le hp.pos)
  rw [hcard] at hfloor
  set D : ℕ := 5 * (10 * 32 * 33554393 ^ 2 + 32) + 1 with hD
  set J : ℕ := equalSumTuplePairs 5 (hybrid 33554393 32) with hJ
  have hkernel := nearSidon_depth5_kernel
  rw [← hD] at hkernel
  have hchain : D * (Nat.doubleFactorial 219 * (2 ^ 30) ^ 5)
      < D * (J * (Nat.choose 110 5 ^ 2 * (105)!)) := by
    calc D * (Nat.doubleFactorial 219 * (2 ^ 30) ^ 5)
        < ((33554393 * 32) ^ 5) ^ 2 * (Nat.choose 110 5 ^ 2 * (105)!) := hkernel
      _ ≤ (D * J) * (Nat.choose 110 5 ^ 2 * (105)!) := Nat.mul_le_mul_right _ hfloor
      _ = D * (J * (Nat.choose 110 5 ^ 2 * (105)!)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hchain

end ArkLib.ProximityGap.Frontier.S16L07NearSidonDepthFiveNoGo

/-! ## Axiom audit -/
#print axioms ArkLib.ProximityGap.Frontier.S16L07NearSidonDepthFiveNoGo.sum_pairCount_le
#print axioms ArkLib.ProximityGap.Frontier.S16L07NearSidonDepthFiveNoGo.nearSidon_depth5_kernel
#print axioms
  ArkLib.ProximityGap.Frontier.S16L07NearSidonDepthFiveNoGo.depth5_nearSidon_pair_profile_no_go
