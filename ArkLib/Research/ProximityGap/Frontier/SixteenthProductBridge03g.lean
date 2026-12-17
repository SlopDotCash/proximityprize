/- Copyright (c) 2026 Proximity Prize Contributors. SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Guards for the product-contact production continuation. This does not
formalize the polynomial geometry or the full operational MCA theorem. -/
set_option autoImplicit false
namespace ProximityGap.SixteenthProductBridge03g

/-- A regular product's adaptive excess is valid throughout each degree window. -/
theorem adaptive_window (delta D eta excess : ℚ)
    (he : 3*excess ≤ delta-4*D) (hd : delta ≤ 4*D+3*eta) :
    excess ≤ eta := by linarith

/-- The actual combined degree is forced in both new quadratic classes. -/
theorem quadratic_six_seven (w z : ℕ)
    (hw : w=6 ∨ w=7) (hl : 4 ≤ z) (hu : 2*z ≤ w+2) : z=4 := by omega

/-- The new degree-28 class covers the range exposed below the Base tail. -/
theorem degree_twenty_eight (delta D : ℚ)
    (hd : 28*D ≤ delta) :
    (28*D ≤ delta ∧ delta ≤ 29*D) ∨ 29*D ≤ delta := by
  by_cases h : delta ≤ 29*D
  · exact Or.inl ⟨hd,h⟩
  · exact Or.inr (le_of_lt (lt_of_not_ge h))

/-- The old degree-20 quadratic source and the new tail share an endpoint. -/
theorem quadratic_window_join (delta D : ℚ) (hd : 20*D ≤ delta) :
    (20*D ≤ delta ∧ delta ≤ 24*D) ∨ 24*D ≤ delta := by
  by_cases h : delta ≤ 24*D
  · exact Or.inl ⟨hd,h⟩
  · exact Or.inr (le_of_lt (lt_of_not_ge h))

/-- Complementary coefficient classes must pay the larger alternative price. -/
theorem actual_class_price (cost dense sparse : ℚ)
    (h : cost ≤ dense ∨ cost ≤ sparse) : cost ≤ max dense sparse := by
  rcases h with h | h
  · exact h.trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- Two independently valid bounds may be minimized. -/
theorem two_valid_prices (cost old new : ℚ)
    (ho : cost ≤ old) (hn : cost ≤ new) : cost ≤ min old new := le_min ho hn

/-- The same quadratic fee covers both possible degree windows. -/
theorem common_quadratic_fee (cost old tail : ℚ)
    (h : cost ≤ old ∨ cost ≤ tail) (ht : tail ≤ old) : cost ≤ old := by
  rcases h with h | h
  · exact h
  · exact h.trans ht

/-- A last-degree-three factor never receives a quadratic graph price. -/
theorem cubic_routing (w a : ℕ) (hw : w ≤ 10) (ha : 3 ≤ a)
    (hs : 3*a ≤ w) : a=3 ∧ (w=9 ∨ w=10) := by omega

/-- The Ten bridge is contained in the actual ordinary auxiliary envelope. -/
theorem ten_envelope :
    (2000000000:ℕ) ≤ 8000000000 ∧ 169193 ≤ 611031 ∧
    52411 ≤ 221488 ∧ 17000 ≤ 55168 ∧ 27850 ≤ 109344 := by norm_num

/-- All adaptive windows overlap with integer endpoints at this degree. -/
theorem integer_window_joins :
    4*(67108863:ℕ)+3*(4*67108863/3)+2 ≥ 8*67108863 ∧
    4*(67108863:ℕ)+3*(5*67108863/3)+2 ≥ 9*67108863 ∧
    4*(67108863:ℕ)+3*(2*67108863)+2 ≥ 10*67108863 := by norm_num

/-- Integer-radius translation, separate from the written safety theorem. -/
theorem radius_arithmetic :
    (2^30:ℕ)-213571000=860170824 ∧
    (2^30:ℕ)-213571000+1=860170825 ∧
    (213590000:ℕ)-213571000=19000 := by norm_num

/-- The independently computed total fits the exact named-field label budget. -/
theorem budget_arithmetic :
    (150831107810736103671916902633102620539:ℕ) +
      3264079811222552756905251893798903946 =
      154095187621958656428822154526901524485 ∧
    (150831107810736103671916902633102620539:ℕ) <
      154095187621958656428822154526901524485 := by norm_num

#print axioms budget_arithmetic
#print axioms adaptive_window
#print axioms quadratic_six_seven
#print axioms degree_twenty_eight
#print axioms quadratic_window_join
#print axioms actual_class_price
#print axioms two_valid_prices
#print axioms common_quadratic_fee
#print axioms cubic_routing
#print axioms ten_envelope
#print axioms integer_window_joins
#print axioms radius_arithmetic
end ProximityGap.SixteenthProductBridge03g
