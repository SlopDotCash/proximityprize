/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineCoreFlagBounds

/-! # Small local integer certificates for actual full-core incidence bounds

The finite cases are site and core counts at length 32, never field elements.
All inequalities supplied to these certificates are proved from geometry in
AffineCoreFlagBounds and AffineCoreTriangleCharge.
-/
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace ProximityGap.AffineLocalPriceCertificates

/-- Four-core local surplus from pair flags and elementary degree bounds. -/
theorem four_core_price (s l N T : ℕ) (hs : 7 ≤ s) (upper : s ≤ 32)
    (pop : 4*l ≤ s*((s-1)/3))
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 4*l*((s-1)/3-1))
    (flags : 12*(s-4)*l ≤ 6*T) (anchors : 9*N ≤ 6*T) (supply : 27 ≤ T) :
    624+113*N ≤ 78*T := by
  have hl : l ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  interval_cases s <;> norm_num at pop stars flags hl
  all_goals interval_cases l <;> norm_num at pairs stars flags <;> omega

/-- Three-core local surplus, valid even for the Fano plane. -/
theorem three_core_price (s l N T : ℕ) (hs : 5 ≤ s) (upper : s ≤ 32)
    (pop : 3*l ≤ s*((s-1)/2))
    (small : s=5 → l ≤ 2)
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 3*l*((s-1)/2-1))
    (flags : 6*(s-3)*l ≤ 6*T) (anchors : 4*N ≤ 6*T) (supply : 8 ≤ T) :
    28+4*N ≤ 7*T := by
  have hl : l ≤ s*((s-1)/2)/3 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  interval_cases s <;> norm_num at pop stars flags small hl
  all_goals interval_cases l <;> norm_num at pairs stars flags <;> omega

#print axioms four_core_price
#print axioms three_core_price
end ProximityGap.AffineLocalPriceCertificates
