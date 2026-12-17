/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSectionCap

/-! # Sharing the companion degree in section-height prices

A fixed Hasse price is affine in the actual plane degree, before integer
rounding. Two endpoint tests therefore certify its price on the whole interval.
This permits one companion-degree budget for all common factors together.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineSharedPrice
open Finset ReceivedLineSectionCap

/-- An affine inequality on an integer interval needs only its endpoints. -/
theorem affine_interval (A C K b m M : ℕ) (_hbm : b ≤ m) (hmM : m ≤ M)
    (_hb : A * b ≤ C * b + K) (hM : A * M ≤ C * M + K) :
    A * m ≤ C * m + K := by
  by_cases h : A ≤ C
  · exact (Nat.mul_le_mul_right m h).trans (Nat.le_add_right _ _)
  · have hA : A = C + (A - C) := by omega
    rw [hA, Nat.add_mul] at hM ⊢
    have hh := Nat.mul_le_mul_left (A - C) hmM
    omega

/-- Linear numerator coefficients for the actual logarithmic height charge. -/
def coefficients (s a n d W b ζ Δ den : ℕ) : ℕ × ℕ :=
  let g := 2 * b - 2
  let B := b * (b - 1)
  let rem := (g * W - B * d) -
    (2 * ζ * ((n - d) * b + W - Δ) - n * (ζ * (ζ + 1) + 1))
  ((g + 2 * b + 2 * s * b) * den + a * (g + 1) * n +
      s * (2 * rem * g + 2 * W),
    (B + s * b * (b + 1)) * den + a * B * n + s * 2 * rem * B)

/-- Before rounding, the section price has one linear numerator. -/
theorem section_affine (s a h r c ell D n d t W b ζ Δ m α β : ℕ)
    (hb : 2 ≤ b) (hbm : b ≤ m)
    (hprice : (coefficients s a n d W b ζ Δ
      ((D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1)).1 * m ≤
      ((D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1) *
        (α * m + β * b) +
      (coefficients s a n d W b ζ Δ
        ((D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1)).2) :
    sectionPrice s a h r c ell D n d t W m b ζ Δ ≤ α * m + β * b := by
  let den := (D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1
  let g := 2 * b - 2
  let B := b * (b - 1)
  let G := g * m - B
  let rem := (g * W - B * d) -
    (2 * ζ * ((n - d) * b + W - Δ) - n * (ζ * (ζ + 1) + 1))
  let bez := m * (m - 1) - (m - b) * (m - b - 1)
  have hg : g + 2 = 2 * b := by dsimp [g]; omega
  have hB : B + b = b * b := by
    dsimp [B]
    have := Nat.sub_add_cancel (show 1 ≤ b by omega)
    nlinarith
  have hG : G + B = g * m := by
    apply Nat.sub_add_cancel
    have := Nat.mul_le_mul_left g hbm
    nlinarith
  have hmb : m - b + b = m := Nat.sub_add_cancel hbm
  have hm : m - 1 + 1 = m := by omega
  have hbez : bez + b * (b + 1) = 2 * b * m := by
    by_cases he : m = b
    · subst m
      dsimp [bez]
      simp only [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
      nlinarith
    · have hmb' : m - b - 1 + 1 = m - b := by omega
      have hle : (m - b) * (m - b - 1) ≤ m * (m - 1) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      have heq := Nat.sub_add_cancel hle
      change bez + (m - b) * (m - b - 1) = m * (m - 1) at heq
      nlinarith
  have hid : den * (G + 2 * b * m + s * bez) +
      (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) +
      ((B + s * b * (b + 1)) * den + a * B * n + s * 2 * rem * B) =
      ((g + 2 * b + 2 * s * b) * den + a * (g + 1) * n +
        s * (2 * rem * g + 2 * W)) * m := by
    linear_combination (norm := ring_nf)
      den * hG + s * den * hbez + a * n * hG + s * 2 * rem * hG
  change ((g + 2 * b + 2 * s * b) * den + a * (g + 1) * n +
      s * (2 * rem * g + 2 * W)) * m ≤ den * (α * m + β * b) +
      ((B + s * b * (b + 1)) * den + a * B * n + s * 2 * rem * B) at hprice
  have hnum : den * (G + 2 * b * m + s * bez) +
      (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) ≤
      den * (α * m + β * b) := by
    omega
  have hfloor := Nat.div_mul_le_self
    (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) den
  have hh : den * (G + 2 * b * m + s * bez +
      (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) / den) ≤
      den * (α * m + β * b) := by nlinarith
  have hden : 0 < den := Nat.succ_pos _
  exact Nat.le_of_mul_le_mul_left hh hden

/-- Both endpoints include every small-total-degree fallback. -/
theorem all_degree_affine
    (low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (s a h r c ell D n d t W b ζ Δ M α β : ℕ)
    (hb : 2 ≤ b)
    (hroom : FixedHasseSectionCap.JetRoom s a h r c ell D n d t)
    (hguard : M * (M - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b)
    (hlow : (if b ≤ s * (s - 1) then low n d t W (s * (s - 1)) b else 0) ≤
      α * b + β * b)
    (hends : let den := (D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1
      let pair := coefficients s a n d W b ζ Δ den
      pair.1 * b ≤ den * (α * b + β * b) + pair.2 ∧
      pair.1 * M ≤ den * (α * M + β * b) + pair.2)
    (m : ℕ) (hbm : b ≤ m) (hmM : m ≤ M) :
    allDegreePrice low s a h r c ell D n d t W m b ζ Δ ≤ α * m + β * b := by
  have hg : m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b :=
    (Nat.mul_le_mul hmM (Nat.sub_le_sub_right hmM 1)).trans hguard
  apply (min_le_right _ _).trans
  rw [ite_eq_left ⟨hroom, hg⟩]
  apply max_le
  · apply section_affine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hbm
    rcases hends with ⟨h1, h2⟩
    simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc] at h1 h2 ⊢
    exact affine_interval _ _ _ b m M hbm hmM h1 h2
  · exact hlow.trans (Nat.add_le_add_right (Nat.mul_le_mul_left α hbm) _)

/-- A shared plane budget plus a value-degree budget pays every assigned label. -/
theorem shared_allocation {ι : Type*} (S : Finset ι) (b m cost : ι → ℕ)
    (α β l M : ℕ) (hb : ∑ i ∈ S, b i ≤ l) (hm : ∑ i ∈ S, m i ≤ M)
    (hc : ∀ i ∈ S, cost i ≤ α * m i + β * b i) :
    ∑ i ∈ S, cost i ≤ α * M + β * l := by
  apply (Finset.sum_le_sum hc).trans
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left α hm) (Nat.mul_le_mul_left β hb)

#print axioms section_affine
#print axioms all_degree_affine
#print axioms shared_allocation
end ArkLib.ProximityGap.Frontier.ReceivedLineSharedPrice
