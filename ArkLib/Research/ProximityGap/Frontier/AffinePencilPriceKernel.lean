/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGeometricMcaBound

/-! # A simultaneous pencil, repeated-incidence and edge price

The finite cases involve only cardinalities. The companion geometric module
supplies every hypothesis directly from full cores of received rows.
-/
set_option autoImplicit false
set_option maxHeartbeats 32000000
namespace ProximityGap.AffinePencilPriceKernel

/-- The local integer certificate retains every characteristic. -/
theorem local_price (s l w N T H : ℕ) (hs : 6 ≤ s) (upper : s ≤ 32)
    (covered : w ≤ s) (incidence : H+w=4*l)
    (pop : 4*l ≤ w*((s-1)/3))
    (pairs : N ≤ l*(l-1)) (stars : N ≤ 4*l*((s-1)/3-1))
    (flags : 2*(s-4)*l ≤ T) (anchors : 3*N ≤ 2*T)
    (density : (s-1).choose 2 ≤ T)
    (tangents : ∀ a : ℕ, a ≤ 10 → 8*a*l ≤ N+a*(a+1)*w) :
    1248+1652*H+47*N ≤ 156*T+312*l*(s-4) := by
  have hl : l ≤ s*((s-1)/3)/4 := (Nat.le_div_iff_mul_le (by decide)).mpr
    (by simpa [Nat.mul_comm] using pop.trans (Nat.mul_le_mul_right _ covered))
  have t1 := tangents 1 (by decide)
  have t2 := tangents 2 (by decide)
  have t3 := tangents 3 (by decide)
  have t4 := tangents 4 (by decide)
  have t5 := tangents 5 (by decide)
  have t6 := tangents 6 (by decide)
  have t7 := tangents 7 (by decide)
  have t8 := tangents 8 (by decide)
  have t9 := tangents 9 (by decide)
  have t10 := tangents 10 (by decide)
  clear tangents
  interval_cases s <;> norm_num [Nat.choose] at pop stars flags density hl
  all_goals interval_cases l <;> norm_num at pairs stars flags incidence t1 t2 t3 t4 t5 t6 t7 t8 t9 t10
  all_goals omega

/-- The global site price, for all possible four-core degrees on 32 sites. -/
theorem site_price (d : ℕ) (hd : d ≤ 10) :
    2028*d ≤ 1652*(d-1)+47*(d*(d-1))+2592 := by
  interval_cases d <;> decide

#print axioms local_price
#print axioms site_price
end ProximityGap.AffinePencilPriceKernel
