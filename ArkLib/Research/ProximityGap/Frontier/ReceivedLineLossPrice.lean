/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedPrice
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineSharedHeight

/-! # Three-resource prices for actual received-line sections

The positive error loss is a shared resource, measured with a common integer
scale. Four corner tests certify the bilinear height majorant on every actual
plane degree and loss. No floating-point or geometric oracle enters the tests.
-/
set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.ReceivedLineLossPrice
open Finset ReceivedLineSectionCap ReceivedLineSharedPrice

/-- Both sides may have a constant term; no signed arithmetic is needed. -/
theorem affine_segment (A B C D x top : ℕ) (hx : x ≤ top)
    (h0 : B ≤ D) (hX : A * top + B ≤ C * top + D) :
    A * x + B ≤ C * x + D := by
  by_cases h : A ≤ C
  · exact Nat.add_le_add (Nat.mul_le_mul_right x h) h0
  · have he : A = C + (A - C) := by omega
    rw [he, Nat.add_mul] at hX ⊢
    have hm := Nat.mul_le_mul_left (A - C) hx
    omega

/-- Numerator certificate with an arbitrary integral scale and charge. -/
theorem section_scaled (s a h r c ell D n d t W b ζ Δ m scale charge : ℕ)
    (hb : 2 ≤ b) (hbm : b ≤ m)
    (hprice : let den := (D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1
      let pair := coefficients s a n d W b ζ Δ den
      scale * (pair.1 * m) ≤ den * charge + scale * pair.2) :
    scale * sectionPrice s a h r c ell D n d t W m b ζ Δ ≤ charge := by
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
  change scale * (((g + 2 * b + 2 * s * b) * den + a * (g + 1) * n +
      s * (2 * rem * g + 2 * W)) * m) ≤ den * charge +
      scale * ((B + s * b * (b + 1)) * den + a * B * n + s * 2 * rem * B) at hprice
  have hnum : scale * (den * (G + 2 * b * m + s * bez) +
      (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m))) ≤ den * charge := by
    nlinarith only [hid, hprice]
  have hfloor := Nat.div_mul_le_self
    (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) den
  have hh : den * (scale * (G + 2 * b * m + s * bez +
      (a * ((G + m) * n) + s * (2 * rem * G + 2 * W * m)) / den)) ≤ den * charge := by
    nlinarith only [hnum, Nat.mul_le_mul_left scale hfloor]
  exact Nat.le_of_mul_le_mul_left hh (Nat.succ_pos _)

/-- Coefficients of the affine height majorant, before rounding. -/
def lossCoefficients (s a n d e W b ζ den : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let g := 2 * b - 2
  let B := b * (b - 1)
  let base := (g * W - B * d) + n * (ζ * (ζ + 1) + 1) - 2 * ζ * (W + e * b)
  ((g + 2 * b + 2 * s * b) * den + a * (g + 1) * n + s * (2 * base * g + 2 * W),
    4 * s * ζ * g,
    (B + s * b * (b + 1)) * den + a * B * n + s * 2 * base * B,
    4 * s * ζ * B)

/-- The actual discounted height is bounded by the loss-priced height. -/
theorem numerator_le (s a n d t e W b ζ δ den m : ℕ)
    (hb : 2 ≤ b) (hbm : b ≤ m) (hdt : d ≤ t) (hte : t + e = n) :
    let actual := coefficients s a n d W b ζ ((t - d) * b + δ) den
    let major := lossCoefficients s a n d e W b ζ den
    actual.1 * m + (major.2.2.1 + major.2.2.2 * δ) ≤
      (major.1 + major.2.1 * δ) * m + actual.2 := by
  have he : (n - d) * b + W - ((t - d) * b + δ) = W + e * b - δ := by
    have h : n - d = (t - d) + e := by omega
    rw [h, Nat.add_mul]
    omega
  have hr := ReceivedLineSharedHeight.remainder_from_loss
    ((2 * b - 2) * W - b * (b - 1) * d) (2 * ζ) (W + e * b) (n * (ζ * (ζ + 1) + 1)) δ
  have hg : b * (b - 1) ≤ (2 * b - 2) * m := by
    have h1 : 2 * b - 2 = 2 * (b - 1) := by omega
    rw [h1]
    have h2 := Nat.mul_le_mul_right (b - 1) hbm
    nlinarith
  dsimp only [coefficients, lossCoefficients]
  rw [he]
  have hh := Nat.mul_le_mul_right ((2 * b - 2) * m - b * (b - 1)) hr
  have hge := Nat.sub_add_cancel hg
  have hh2 := Nat.mul_le_mul_left (2 * s) hh
  have he1 := congrArg (fun v => 2 * s * ((2 * b - 2) * W - b * (b - 1) * d-
    (2 * ζ * (W + e * b - δ) - n * (ζ * (ζ + 1) + 1))) * v) hge
  have he2 := congrArg (fun v => 2 * s * ((2 * b - 2) * W - b * (b - 1) * d+
    n * (ζ * (ζ + 1) + 1) - 2 * ζ * (W + e * b) + 2 * ζ * δ) * v) hge
  nlinarith only [hh2, he1, he2]

/-- A rectangle test for the bilinear height numerator. -/
theorem rectangle (C U K V den scale α β γ b m M δ T : ℕ)
    (hbm : b ≤ m) (hmM : m ≤ M) (hδ : δ ≤ T)
    (h00 : scale * (C * b) ≤ den * (α * b + β * b) + scale * K)
    (h10 : scale * (C * M) ≤ den * (α * M + β * b) + scale * K)
    (h01 : scale * ((C + U * T) * b) ≤ den * (α * b + β * b + γ * T) + scale * (K + V * T))
    (h11 : scale * ((C + U * T) * M) ≤ den * (α * M + β * b + γ * T) + scale * (K + V * T)) :
    scale * ((C + U * δ) * m) ≤ den * (α * m + β * b + γ * δ) + scale * (K + V * δ) := by
  have hedge (x : ℕ)
      (h0 : scale * (C * x) ≤ den * (α * x + β * b) + scale * K)
      (hT : scale * ((C + U * T) * x) ≤ den * (α * x + β * b + γ * T) + scale * (K + V * T)) :
      scale * ((C + U * δ) * x) ≤ den * (α * x + β * b + γ * δ) + scale * (K + V * δ) := by
    have hh := affine_segment (scale * U * x) (scale * C * x) (den * γ + scale * V)
      (den * (α * x + β * b) + scale * K) δ T hδ (by nlinarith only [h0]) (by nlinarith only [hT])
    nlinarith only [hh]
  have h1 := hedge b h00 h01
  have h2 := hedge M h10 h11
  have hh := affine_interval (scale * (C + U * δ)) (den * α)
    (den * (β * b + γ * δ) + scale * (K + V * δ)) b m M hbm hmM
    (by nlinarith only [h1]) (by nlinarith only [h2])
  nlinarith only [hh]

/-- All actual degrees, including the original low-plane fallback. -/
theorem all_degree_loss
    (low : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (s a h r c ell D n d t e W b ζ M T scale α β γ : ℕ)
    (hb : 2 ≤ b) (hdt : d ≤ t) (hte : t + e = n)
    (hroom : FixedHasseSectionCap.JetRoom s a h r c ell D n d t)
    (hguard : M * (M - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b)
    (hlow : scale * (if b ≤ s * (s - 1) then low n d t W (s * (s - 1)) b else 0) ≤ α * b + β * b)
    (hends : let den := (D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1
      let v := lossCoefficients s a n d e W b ζ den
      scale * (v.1 * b) ≤ den * (α * b + β * b) + scale * v.2.2.1 ∧
      scale * (v.1 * M) ≤ den * (α * M + β * b) + scale * v.2.2.1 ∧
      scale * ((v.1 + v.2.1 * T) * b) ≤ den * (α * b + β * b + γ * T) + scale * (v.2.2.1
        + v.2.2.2 * T) ∧
      scale * ((v.1 + v.2.1 * T) * M) ≤ den * (α * M + β * b + γ * T) + scale * (v.2.2.1
        + v.2.2.2 * T))
    (m δ : ℕ) (hbm : b ≤ m) (hmM : m ≤ M) (hδ : δ ≤ T) :
    scale * allDegreePrice low s a h r c ell D n d t W m b ζ ((t - d) * b + δ) ≤
      α * m + β * b + γ * δ := by
  have hg : m * (m - 1) ≤ max ((2 * b - 2) * W - b * (b - 1) * d) b :=
    (Nat.mul_le_mul hmM (Nat.sub_le_sub_right hmM 1)).trans hguard
  apply (Nat.mul_le_mul_left scale (min_le_right _ _)).trans
  rw [ite_eq_left ⟨hroom,hg⟩, mul_max]
  apply max_le
  · apply section_scaled _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hbm
    rcases hends with ⟨h00,h10,h01,h11⟩
    have hh := rectangle _ _ _ _ _ scale α β γ b m M δ T hbm hmM hδ h00 h10 h01 h11
    have hn := Nat.mul_le_mul_left scale (numerator_le s a n d t e W b ζ δ
      ((D - 1) / ((s + 2).choose 2 - h * (r + 2).choose 2) + 1) m hb hbm hdt hte)
    dsimp only at hh hn ⊢
    nlinarith only [hh, hn]
  · exact hlow.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left α hbm) _).trans
      (Nat.le_add_right _ _))

/-- Rational resource prices are summed before the final integer division. -/
theorem allocate {ι : Type*} (S : Finset ι) (cost m b δ : ι → ℕ)
    (scale α β γ M l T : ℕ) (hm : ∑ i ∈ S, m i ≤ M)
    (hb : ∑ i ∈ S, b i ≤ l) (hδ : ∑ i ∈ S, δ i ≤ T)
    (hc : ∀ i ∈ S, scale * cost i ≤ α * m i + β * b i + γ * δ i) :
    scale * (∑ i ∈ S, cost i) ≤ α * M + β * l + γ * T := by
  have hh := Finset.sum_le_sum hc
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  exact hh.trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left α hm) (Nat.mul_le_mul_left β hb))
    (Nat.mul_le_mul_left γ hδ))

#print axioms section_scaled
#print axioms numerator_le
#print axioms rectangle
#print axioms all_degree_loss
#print axioms allocate
end ArkLib.ProximityGap.Frontier.ReceivedLineLossPrice
