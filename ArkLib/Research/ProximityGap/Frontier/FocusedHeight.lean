/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Init

/-! # Rational height cut for a positive deficit

Use B = mA + W and H = Δ(G) + w(G). The discounted degree estimate
is supplied in additive form to avoid truncated natural subtraction.
-/
set_option autoImplicit false
namespace ProximityGap.FocusedGradeBudget

/-- A positive deficit gives a positive shift. The last inequality
also accounts for a deficit that is exactly a multiple of the spacing. -/
theorem shift {u g l : Nat} (hu : 0 < u) (hg : 0 < g)
    (hl : l = (u + g - 1) / g) : 1 ≤ l ∧ u ≤ l * g ∧ l * g < u + g := by
  have lo := Nat.div_mul_le_self (u + g - 1) g
  have hi := Nat.lt_mul_div_succ (u + g - 1) hg
  rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at hi
  subst l
  refine ⟨(Nat.le_div_iff_mul_le hg).mpr ?_, ?_, ?_⟩ <;> omega

/-- A single slope works uniformly for every shifted monomial, including
the first shift. The final division is the floor of the whole numerator. -/
theorem height {D B H t d a b u g l : Nat}
    (hD : 0 < D) (hu : 0 < u) (hg : 0 < g) (hl : l = (u + g - 1) / g)
    (hs : a * D ≤ b * g) (hh : d * D ≤ H)
    (hdisc : D * t + u + l * H ≤ B) :
    1 ≤ l ∧ b * t + (b * d + a) * l ≤ b * (B + g) / D := by
  obtain ⟨hp, _, hcut⟩ := shift hu hg hl
  refine ⟨hp, (Nat.le_div_iff_mul_le hD).mpr ?_⟩
  have bound : D * t + l * (d * D) + l * g ≤ B + g := by
    have hd := Nat.mul_le_mul_left l hh
    omega
  calc
    (b * t + (b * d + a) * l) * D =
        b * (D * t + l * (d * D)) + l * (a * D) := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ ≤ b * (D * t + l * (d * D)) + l * (b * g) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left l hs) _
    _ = b * (D * t + l * (d * D) + l * g) := by
      rw [Nat.mul_add b (D * t + l * (d * D))]
      ac_rfl
    _ ≤ b * (B + g) := Nat.mul_le_mul_left b bound

#print axioms shift
#print axioms height

end ProximityGap.FocusedGradeBudget
