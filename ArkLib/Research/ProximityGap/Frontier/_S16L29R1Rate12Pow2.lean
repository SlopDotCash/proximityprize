/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29FpTransferGen
import ArkLib.Research.ProximityGap.Frontier._S16L29NumericGen

/-!
# Lane 29 — Theorem R1 at rate `1/2` for every `n = 2^ν ≥ 64`

**Headline (`r1_rate_half_pow2_charZero`).** Let `ν ≥ 6`, `n = 2^ν`, `k = n/2` (rate `1/2`),
agreement exactly `k + 1` (radius `e = k - 1`). Take any field of characteristic `0` with a
primitive `n`-th root of unity, and the domain `μ_n`.

1. Every list of `RS[F, μ_n, k]` has at most `P(n) = C(n, k-1)/n` codewords.
2. The bound is attained, by the product class.
3. A word with a non-rational centre has at most `(19/20) · P(n)` codewords.
4. Hence every maximiser has a rational centre (product class).

The proved range is all `ν ≥ 6`:

* `ν = 6` is `_S16L29R1Rate12N64`. There the constant is `0.94`, from kernel class counts.
* `ν ≥ 7` (`e ≥ 63`) is `r1_rate_half_pow2_of_ilBound`. It uses `numeric_gen` with the
  character class counts `cnt_range_odd` and `cnt_erase_zero_le`.

The general numeric step needs `e ≥ 63`. Below `n = 128` its crude constants fail, which is why
`n = 64` uses the exact DP counts instead.

**Over `𝔽_p` (`r1_rate_half_pow2_of_charP`).** The same holds, unconditionally, in every field
of characteristic `p > 12^(n/2)` containing a primitive `n`-th root of unity. This uses
`classifies_of_charP_gen` with `m = ν - 1`.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29R1

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP

variable {F : Type*} [Field F] [DecidableEq F]

/-- The general step, with the two class-count inputs as hypotheses (`n = 2e + 2`). -/
theorem r1_gen_of_counts {ζ : F} (e : ℕ) (he : 63 ≤ e) (hodd : Odd e)
    (hζ : IsPrimitiveRoot ζ (2 * e + 2))
    (hPc : ∀ s, s < 2 * e + 2 →
      (2 * e + 2) * cnt (2 * e + 2) (range (2 * e + 2)) e s = (2 * e + 2).choose e)
    (hAc : ∀ s, s < 2 * e + 2 →
      (2 * e + 2) * cnt (2 * e + 2) ((range (2 * e + 2)).erase 0) (e - 1) s
        ≤ (2 * e + 1).choose (e - 1) + (2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1)))
    (u : F → F) (hIL : ILBound (muSet ζ (2 * e + 2)) (synd (muSet ζ (2 * e + 2)) u) 3)
    (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem (muSet ζ (2 * e + 2)) u (e + 1) p) :
    L.card ≤ (2 * e + 2).choose e / (2 * e + 2) ∧
      (¬ HasRep (synd (muSet ζ (2 * e + 2)) u) e ∅ →
        20 * L.card ≤ 19 * ((2 * e + 2).choose e / (2 * e + 2))) := by
  have hN : 0 < 2 * e + 2 := by omega
  have hD := dom_muSet hζ hN
  set P := (2 * e + 2).choose e / (2 * e + 2) with hPdef
  have hcntP : ∀ s, s < 2 * e + 2 → cnt (2 * e + 2) (range (2 * e + 2)) e s = P := by
    intro s hs
    rw [hPdef, ← hPc s hs, Nat.mul_div_cancel_left _ hN]
  have hPmul : (2 * e + 2) * P = (2 * e + 2).choose e := by
    rw [← hcntP 0 hN]; exact hPc 0 hN
  have hE : 2 * e + 2 - (e + 1) - 1 = e := by omega
  -- a generic use of the numeric step
  have hnum := fun j Fc M S Lc hj1 hje hF hS hdc hLc =>
    numeric_gen e j Fc M S Lc P he hj1 hje hPmul hF hS hdc hLc
  rcases r1_core hD (k := e + 1) (by omega) (by omega) u 3 hIL L hL with
    h | ⟨hrat, z0, hz⟩ | ⟨hnr, j, y0, z0, Fc, M, S, hj1, hje, hy0, hLc, hS, hF, hdc⟩
  · have h20 := hnum 1 0 0 L.card L.card le_rfl (by omega) (by simp) h (by simp) (by simp)
    exact ⟨by omega, fun _ => h20⟩
  · rw [hE] at hz hrat
    refine ⟨hz.trans (card_class_le_gen hζ hN hodd P (fun s hs => (hcntP s hs).le) z0), ?_⟩
    exact fun h => absurd hrat h
  · rw [hE] at hje hF hdc
    set X := (2 * e + 1).choose (e - 1) + (2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1))
    have hB1 : ∀ s, s < 2 * e + 2 → cnt (2 * e + 2) ((range (2 * e + 2)).erase 0) (e - 1) s
        ≤ X / (2 * e + 2) := by
      intro s hs
      rw [Nat.le_div_iff_mul_le hN, mul_comm]
      exact hAc s hs
    have hF1 := hF.trans (card_anchor_class_le_gen hζ hN _ hB1 y0 z0 hy0)
    have hF2 : (2 * e + 2) * Fc ≤ X :=
      (Nat.mul_le_mul_left _ hF1).trans (Nat.mul_div_le X (2 * e + 2))
    have h20 := hnum j Fc M S L.card hj1 hje hF2 hS hdc hLc
    exact ⟨by omega, fun _ => h20⟩

/-- Theorem R1 at rate `1/2`, `n = 2^(μ+1)` with `μ ≥ 6` (so `n ≥ 128`), given `IL₃`. -/
theorem r1_rate_half_pow2_of_ilBound {ζ : F} (μ : ℕ) (hμ : 6 ≤ μ)
    (hζ : IsPrimitiveRoot ζ (2 ^ (μ + 1))) (u : F → F)
    (hIL : ILBound (muSet ζ (2 ^ (μ + 1))) (synd (muSet ζ (2 ^ (μ + 1))) u) 3)
    (L : Finset F[X]) (hL : ∀ p ∈ L, IsMem (muSet ζ (2 ^ (μ + 1))) u (2 ^ μ) p) :
    L.card ≤ (2 ^ (μ + 1)).choose (2 ^ μ - 1) / 2 ^ (μ + 1) ∧
      (¬ HasRep (synd (muSet ζ (2 ^ (μ + 1))) u) (2 ^ μ - 1) ∅ →
        20 * L.card ≤ 19 * ((2 ^ (μ + 1)).choose (2 ^ μ - 1) / 2 ^ (μ + 1))) := by
  have h64 : 64 ≤ 2 ^ μ := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) hμ
  obtain ⟨e, he⟩ : ∃ e, 2 ^ μ = e + 1 := ⟨2 ^ μ - 1, by omega⟩
  have hn : 2 ^ (μ + 1) = 2 * e + 2 := by rw [pow_succ, he]; ring
  have hodd : Odd e := by
    have : Odd (2 ^ μ - 1) :=
      Nat.Even.sub_odd (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
    rwa [he, Nat.add_sub_cancel] at this
  have hPc : ∀ s, s < 2 * e + 2 →
      (2 * e + 2) * cnt (2 * e + 2) (range (2 * e + 2)) e s = (2 * e + 2).choose e := by
    intro s hs
    have h := cnt_range_odd (ν := μ + 1) (by omega) (e := e) hodd (by omega) s (by omega)
    rwa [hn] at h
  have hAc : ∀ s, s < 2 * e + 2 →
      (2 * e + 2) * cnt (2 * e + 2) ((range (2 * e + 2)).erase 0) (e - 1) s
        ≤ (2 * e + 1).choose (e - 1) + (2 * e + 1) * ((2 * e + 2) * 2 ^ (e + 1)) := by
    intro s hs
    have h := cnt_erase_zero_le (ν := μ + 1) (m := e - 1) (by omega) s (by omega)
    rw [hn, show (2 * e + 2) / 2 = e + 1 by omega, show 2 * e + 2 - 1 = 2 * e + 1 by omega] at h
    exact h
  rw [hn] at hζ hIL hL ⊢
  rw [he] at hL ⊢
  rw [Nat.add_sub_cancel]
  exact r1_gen_of_counts e (by omega) hodd hζ hPc hAc u hIL L hL

/-- The product class is attained for `n = 2^(μ+1)`, `μ ≥ 1`. -/
theorem attained_pow2 {ζ : F} (μ : ℕ) (hμ : 1 ≤ μ) (hζ : IsPrimitiveRoot ζ (2 ^ (μ + 1))) :
    ∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ (μ + 1))) u (2 ^ μ) p) ∧
      L.card = (2 ^ (μ + 1)).choose (2 ^ μ - 1) / 2 ^ (μ + 1) := by
  have h2 : 2 ≤ 2 ^ μ := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) hμ
  have hn : 2 ^ (μ + 1) = 2 * 2 ^ μ := by rw [pow_succ]; ring
  have hodd : Odd (2 ^ μ - 1) :=
    Nat.Even.sub_odd (by omega) (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
  have hE : 2 ^ (μ + 1) - 2 ^ μ - 1 = 2 ^ μ - 1 := by omega
  have hN : 0 < 2 ^ (μ + 1) := by positivity
  have hPc : ∀ s, s < 2 ^ (μ + 1) → 2 ^ (μ + 1) * cnt (2 ^ (μ + 1)) (range (2 ^ (μ + 1)))
      (2 ^ μ - 1) s = (2 ^ (μ + 1)).choose (2 ^ μ - 1) :=
    fun s hs => cnt_range_odd (ν := μ + 1) (by omega) hodd (by omega) s hs
  have hcntP : ∀ s, s < 2 ^ (μ + 1) → cnt (2 ^ (μ + 1)) (range (2 ^ (μ + 1))) (2 ^ μ - 1) s
      = (2 ^ (μ + 1)).choose (2 ^ μ - 1) / 2 ^ (μ + 1) := by
    intro s hs
    rw [← hPc s hs, Nat.mul_div_cancel_left _ hN]
  obtain ⟨u, L, hL, hc⟩ := attained hζ (k := 2 ^ μ) (by omega) (by omega) (-1) (by norm_num)
  refine ⟨u, L, hL, ?_⟩
  rw [hE] at hc
  have h1 := card_class_le_gen hζ hN hodd _ (fun s hs => (hcntP s hs).le) (-1)
  have h2 := le_card_class_gen hζ hodd
  rw [hcntP 0 hN] at h2
  omega

/-- **Theorem R1 at rate `1/2` for every `n = 2^ν`, `ν ≥ 6`, agreement `n/2 + 1`, given `IL₃`
for the centres** (any field with a primitive `n`-th root of unity). -/
theorem r1_rate_half_pow2_all_of_ilBound {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν))
    (hIL : ∀ u : F → F, ILBound (muSet ζ (2 ^ ν)) (synd (muSet ζ (2 ^ ν)) u) 3) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      L.card ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) ∧
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      ¬ HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅ →
        20 * L.card ≤ 19 * ((2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν)) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν →
        HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅) := by
  obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + 1 := ⟨ν - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have hP0 : 0 < (2 ^ (μ + 1)).choose (2 ^ μ - 1) / 2 ^ (μ + 1) := by
    obtain ⟨u, L, hL, hc⟩ := attained_pow2 μ (by omega) hζ
    have hpos : 0 < (2 ^ (μ + 1)).choose (2 ^ μ - 1) :=
      Nat.choose_pos (by
        have : 2 ^ μ ≤ 2 ^ (μ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)
    have hN : 0 < 2 ^ (μ + 1) := by positivity
    have hodd : Odd (2 ^ μ - 1) :=
      Nat.Even.sub_odd (Nat.one_le_two_pow) (Nat.even_pow.mpr ⟨even_two, by omega⟩) odd_one
    have := cnt_range_odd (ν := μ + 1) (by omega) hodd (by
      have : 2 ^ μ ≤ 2 ^ (μ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega) 0 hN
    rw [← this, Nat.mul_div_cancel_left _ hN]
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero] at h0
    rw [h0, mul_zero] at this
    omega
  rcases Nat.lt_or_ge μ 6 with hlt | hge
  · -- `ν = 6`, i.e. `μ = 5`: from the `n = 64` file
    obtain rfl : μ = 5 := by omega
    norm_num at hζ hIL ⊢
    have hc : (64 : ℕ).choose 31 / 64 = 27767032438524099 := by
      rw [choose_64_31]
    rw [hc]
    refine ⟨fun u L hL => (r1_n64_of_ilBound hζ u (hIL u) L hL).1, ?_,
      fun u L hL hnr => ?_, fun u L hL hP => ?_⟩
    · obtain ⟨u, L, hL, hc'⟩ := attained hζ (n := 64) (k := 32) (by norm_num) (by norm_num)
        (-1) (by norm_num)
      refine ⟨u, L, hL, ?_⟩
      have h1 := card_class_le_P64 hζ (-1)
      have h2 := P64_le_card_class hζ
      norm_num at hc'
      omega
    · have := (r1_n64_of_ilBound hζ u (hIL u) L hL).2 hnr
      omega
    · by_contra hnr
      have := (r1_n64_of_ilBound hζ u (hIL u) L hL).2 hnr
      omega
  · refine ⟨fun u L hL => (r1_rate_half_pow2_of_ilBound μ hge hζ u (hIL u) L hL).1,
      attained_pow2 μ (by omega) hζ,
      fun u L hL => (r1_rate_half_pow2_of_ilBound μ hge hζ u (hIL u) L hL).2,
      fun u L hL hP => ?_⟩
    by_contra hnr
    have := (r1_rate_half_pow2_of_ilBound μ hge hζ u (hIL u) L hL).2 hnr
    omega

/-- **Theorem R1 at rate `1/2` for every `n = 2^ν ≥ 64`, agreement `n/2 + 1`, characteristic
`0` (unconditional).** -/
theorem r1_rate_half_pow2_charZero [CharZero F] {ζ : F} (ν : ℕ) (hν : 6 ≤ ν)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      L.card ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) ∧
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      ¬ HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅ →
        20 * L.card ≤ 19 * ((2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν)) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ p ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) p) →
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν →
        HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅) :=
  r1_rate_half_pow2_all_of_ilBound ν hν hζ (fun _ =>
    ilBound_charZero ν (muSet ζ (2 ^ ν)) (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

/-- **The same over every field of characteristic `p > 12^(n/2)`** containing a primitive `n`-th
root of unity, `n = 2^ν ≥ 64` (unconditional). -/
theorem r1_rate_half_pow2_of_charP {K : Type*} [Field K] [DecidableEq K] (p : ℕ) [CharP K p]
    {ζ : K} (ν : ℕ) (hν : 6 ≤ ν) (hp : 12 ^ (2 ^ (ν - 1)) < p)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) q) →
      L.card ≤ (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∃ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) q) ∧
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) q) →
      ¬ HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅ →
        20 * L.card ≤ 19 * ((2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν)) ∧
    (∀ (u : K → K) (L : Finset K[X]), (∀ q ∈ L, IsMem (muSet ζ (2 ^ ν)) u (2 ^ (ν - 1)) q) →
      L.card = (2 ^ ν).choose (2 ^ (ν - 1) - 1) / 2 ^ ν →
        HasRep (synd (muSet ζ (2 ^ ν)) u) (2 ^ (ν - 1) - 1) ∅) := by
  obtain ⟨m, rfl⟩ : ∃ m, ν = m + 1 := ⟨ν - 1, by omega⟩
  have hcl := classifies_of_charP_gen (m := m) (by omega) p (by simpa using hp) hζ
  exact r1_rate_half_pow2_all_of_ilBound (m + 1) hν hζ (fun _ =>
    ilBound_of_classifies (by omega) hζ hcl (muSet ζ (2 ^ (m + 1)))
      (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _)

#print axioms r1_rate_half_pow2_charZero
#print axioms r1_rate_half_pow2_of_charP

end ArkLib.ProximityGap.Frontier.S16L29R1
