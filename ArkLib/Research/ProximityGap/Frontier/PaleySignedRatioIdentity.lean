/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PaleyTraceEndpoints

/-!
# The surviving sign at five sites

The two completed fourth moments share three sites. Normalization removes the
common pole and the final shared site from the character multiplier.
-/

namespace ProximityGap.PaleySignedRatioIdentity

open PaleyTraceEndpoints

variable {F : Type*} [Field F] [Fintype F] (χ : F → ℝ)
  (hm : ∀ x y : F, χ (x * y) = χ x * χ y)
  (hs : ∀ x : F, x ≠ 0 → χ (x ^ 2) = 1) (hz : χ 0 = 0)

include hm hs hz in
theorem normalize_short (a b c x : F) (hb : b ≠ a) (hc : c ≠ a) (hx : x ≠ a)
    (hcb : c ≠ b) :
    let s := (c - a)⁻¹ - (b - a)⁻¹
    quartic χ b c x a + 1 =
      χ ((a - x) * (b - c)) * legendre χ (((x - a)⁻¹ - (b - a)⁻¹) / s) := by
  intro s
  have hba := sub_ne_zero.mpr hb
  have hca := sub_ne_zero.mpr hc
  have hs0 : s ≠ 0 := by simp [s, sub_eq_zero, hcb]
  have haux : (a - b) * (a - c) * s = b - c := by
    unfold s
    field_simp; ring
  have hfac : (a - b) * (a - c) * (a - x) * s ^ 3 =
      ((a - x) * (b - c)) * s ^ 2 := by
    rw [← haux]
    ring
  have h := normalize χ hm hs hz b c x a hb hc hx hs0
  change quartic χ b c x a + 1 =
      χ ((a - b) * (a - c) * (a - x) * s ^ 3) *
        legendre χ (((x - a)⁻¹ - (b - a)⁻¹) / s) at h
  rw [hfac, hm _ (s ^ 2), hs s hs0, mul_one] at h
  exact h

include hm hs hz in
theorem product_sign (a b c d x : F) (hb : b ≠ a) (hc : c ≠ a) (hd : d ≠ a)
    (hx : x ≠ a) (hcb : c ≠ b) (hdb : d ≠ b) :
    let s := (c - a)⁻¹ - (b - a)⁻¹
    let u := ((x - a)⁻¹ - (b - a)⁻¹) / s
    let v := ((d - a)⁻¹ - (b - a)⁻¹) / s
    (quartic χ b c x a + 1) * (quartic χ b d x a + 1) =
      χ ((c - b) * (d - b)) * legendre χ u * legendre χ (u / v) := by
  intro s u v
  have hs0 : s ≠ 0 := by simp [s, sub_eq_zero, hcb]
  have huv : u / v = ((x - a)⁻¹ - (b - a)⁻¹) / ((d - a)⁻¹ - (b - a)⁻¹) :=
    div_div_div_cancel_right₀ hs0 _ _
  have hfac : χ ((a - x) * (b - c)) * χ ((a - x) * (b - d)) =
      χ ((c - b) * (d - b)) := by
    rw [← hm, show (a - x) * (b - c) * ((a - x) * (b - d)) =
      (a - x) ^ 2 * ((c - b) * (d - b)) by ring,
      hm, hs _ (sub_ne_zero.mpr hx.symm), one_mul]
  rw [normalize_short χ hm hs hz a b c x hb hc hx hcb,
    normalize_short χ hm hs hz a b d x hb hd hx hdb, huv, ← hfac]
  unfold u s
  ring

#print axioms normalize_short
#print axioms product_sign

end ProximityGap.PaleySignedRatioIdentity
