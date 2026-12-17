/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-! # Field-size gaps at all 84 candidate collision characteristics

The written norm computation determines a finite list of characteristics.
This module checks the subsequent field-size step directly. It also combines
an unrestricted cap of 71 with any conditional cap in the 62 to 70 window.
-/
set_option autoImplicit false

namespace ProximityGap.SixteenCubicCollisionWindow

/-- A candidate prime paired with the last exponent below the window. -/
def endpoints : List (ℕ × ℕ) :=
  [(3, 84), (5, 57), (7, 47), (17, 32), (23, 29), (31, 27),
   (41, 25), (47, 24), (79, 21), (97, 20), (113, 19), (127, 19),
   (191, 17), (193, 17), (223, 17), (239, 16), (241, 16), (257, 16),
   (271, 16), (337, 15), (353, 15), (367, 15), (383, 15), (401, 15),
   (431, 15), (433, 15), (449, 15), (463, 15), (479, 15), (577, 14),
   (593, 14), (607, 14), (641, 14), (673, 14), (719, 14), (751, 14),
   (769, 13), (863, 13), (881, 13), (911, 13), (929, 13), (977, 13),
   (991, 13), (1009, 13), (1039, 13), (1087, 13), (1103, 13), (1151, 13),
   (1153, 13), (1201, 13), (1217, 13), (1231, 13), (1249, 13), (1279, 12),
   (1297, 12), (1327, 12), (1361, 12), (1409, 12), (1423, 12), (1471, 12),
   (1487, 12), (1553, 12), (1567, 12), (1583, 12), (1601, 12), (1697, 12),
   (1759, 12), (1777, 12), (1823, 12), (1873, 12), (1889, 12), (1951, 12),
   (2081, 12), (2111, 12), (2143, 12), (2207, 12), (2273, 12), (2287, 12),
   (2399, 11), (2687, 11), (2879, 11), (3391, 11), (3407, 11), (4513, 11)]

def clear (r : ℕ × ℕ) : Prop :=
  0 < r.1 ∧ r.1 ^ r.2 < 62 * 2 ^ 128 ∧ 71 * 2 ^ 128 ≤ r.1 ^ (r.2 + 1)

instance (r : ℕ × ℕ) : Decidable (clear r) := by unfold clear; infer_instance

private theorem checked : endpoints.all (fun r => decide (clear r)) = true := by
  decide +kernel

theorem bounds (r : ℕ × ℕ) (hr : r ∈ endpoints) : clear r := by
  exact of_decide_eq_true ((List.all_eq_true.mp checked) r hr)

/-- Consecutive powers cannot straddle a purported power inside the gap. -/
theorem power_gap {p k e lo hi : ℕ} (hp : 0 < p)
    (hlo : p ^ k < lo) (hhi : hi ≤ p ^ (k + 1))
    (hl : lo ≤ p ^ e) (hu : p ^ e < hi) : False := by
  have h₁ : k < e := by
    by_contra! h
    exact hlo.not_ge (hl.trans (Nat.pow_le_pow_right hp h))
  have h₂ : e < k + 1 := by
    by_contra! h
    exact hu.not_ge (hhi.trans (Nat.pow_le_pow_right hp h))
  omega

/-- All field sizes in the indicated budget window avoid the entire list. -/
theorem characteristic_avoids {F : Type*} [Field F] [Fintype F]
    (hl : 62 ≤ Fintype.card F / 2 ^ 128) (hu : Fintype.card F / 2 ^ 128 < 71) :
    ringChar F ∉ endpoints.map Prod.fst := by
  obtain ⟨e, _, hq⟩ := FiniteField.card F (ringChar F)
  intro hm
  obtain ⟨r, hr, eq⟩ := List.mem_map.mp hm
  obtain ⟨hp, hlo, hhi⟩ := bounds r hr
  rw [hq, ← eq] at hl hu
  exact power_gap hp hlo hhi
    ((Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 128)).mp hl)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 128)).mp hu)

/-- The counts are abstract. Both geometric caps are explicit inputs. -/
theorem budget_assembly {F : Type*} [Field F] [Fintype F] {n m : ℕ}
    (hn : 62 ≤ n) (large : m ≤ 71)
    (small : ringChar F ∉ endpoints.map Prod.fst → m ≤ n)
    (hl : n ≤ Fintype.card F / 2 ^ 128) : m ≤ Fintype.card F / 2 ^ 128 := by
  by_cases h : 71 ≤ Fintype.card F / 2 ^ 128
  · exact large.trans h
  · exact (small (characteristic_avoids (hn.trans hl) (by omega))).trans hl

/-- A smooth-domain field size passing the new test but failing the previous
height test even with the largest possible orbit. -/
theorem concrete_example :
    Nat.Prime 2309 ∧ 2309 ^ 12 / 2 ^ 128 = (67 : ℕ) ∧
      2309 ^ 12 % 16 = (1 : ℕ) ∧ 2309 ^ 8 ≤ (2 : ℕ) ^ 160 := by
  norm_num

#print axioms concrete_example
#print axioms power_gap
#print axioms bounds
#print axioms characteristic_avoids
#print axioms budget_assembly

end ProximityGap.SixteenCubicCollisionWindow
