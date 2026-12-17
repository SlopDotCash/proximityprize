/- Copyright (c) 2026 Proximity Prize Contributors.
SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic

/-!
# An integral coefficient identity and the contact bootstrap

The companion e1-contact-tail.md gives the coefficient extraction and contact
interpretation. The operational endpoint uses a separate exact arithmetic verifier
and written geometry.
-/
set_option autoImplicit false
namespace ProximityGap.EighthContactTail

/-- Four coefficients of the free chart cancel the first two value variations.
The identity is integral and remains valid in every characteristic. -/
theorem four_coefficients {R : Type*} [CommRing R]
    (T C B E H : R) :
    T^2 * (C + T^3*B - T^2*E - 2*T^5*H)
      + (-T^4*E - 2*T^7*H)
      + T * (-T^4*B + 2*T^6*H)
      + 2*T * (T^3*E + T^6*H) = T^2*C := by
  ring

/-- The same identity preserves every ideal, in particular a contact power. -/
theorem contact_ideal {R : Type*} [CommRing R] (I : Ideal R)
    (T C B E H : R)
    (h₁ : C + T^3*B - T^2*E - 2*T^5*H ∈ I)
    (h₂ : -T^4*E - 2*T^7*H ∈ I)
    (h₃ : -T^4*B + 2*T^6*H ∈ I)
    (h₄ : T^3*E + T^6*H ∈ I) : T^2*C ∈ I := by
  rw [← four_coefficients T C B E H]
  exact I.add_mem (I.add_mem (I.add_mem (I.mul_mem_left _ h₁) h₂)
    (I.mul_mem_left _ h₃)) (I.mul_mem_left _ h₄)

/-- Coefficient orders imply the ordinary-order tail. -/
theorem coefficient_order {a s g : ℕ} (h : g ≤ a+s+2) : g-2 ≤ a+s := by
  omega

/-- Outside the good contact pair one extra unit suffices per marked site. -/
theorem hit_sum {ι : Type*} (S : Finset ι) (g c o : ι → ℚ)
    (h : ∀ x ∈ S, g x ≤ c x + 1 + o x) :
    (∑ x ∈ S, g x) ≤ (∑ x ∈ S, c x) + S.card + (∑ x ∈ S, o x) := by
  calc
    (∑ x ∈ S, g x) ≤ ∑ x ∈ S, (c x + 1 + o x) := Finset.sum_le_sum h
    _ = (∑ x ∈ S, c x) + S.card + (∑ x ∈ S, o x) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- The root budget for a nonzero coefficient improves the contact budget. -/
theorem improved_contact {sigma roots hits outside delta D : ℚ}
    (h₁ : sigma ≤ roots+hits+outside) (h₂ : roots ≤ delta-2*D) :
    sigma ≤ delta+hits-2*D+outside := by linarith

/-- The improved contact budget restores a positive determinant margin. -/
theorem positive_margin {margin tau ratio D outside : ℚ}
    (h₁ : -tau ≤ margin) (h₂ : tau < ratio*(D-outside)) :
    0 < margin+ratio*(D-outside) := by linarith

/-- Exact arithmetic at the target marking; no field model is asserted. -/
theorem target_margin :
    (0 : ℚ) < 17239/(400000+4*17239) *
      (134217727 - 1073741824*20200/897000) - 20200 := by norm_num

/-- The top quadratic third-jet coefficient has an ordinary tail of loss two. -/
theorem quadratic_coefficients {R : Type*} [CommRing R]
    (T P E H : R) :
    T^2*(P+T^3*E+T^6*H) + T*(-T^4*E-2*T^7*H) + T^8*H = T^2*P := by
  ring

/-- Only T-exponents zero and one need separate weighted-contact identities. -/
theorem weighted_tail {a s g : ℕ} (ha : 2 ≤ a) (h : g ≤ a+s+2) :
    g ≤ 2*a+s := by omega

/-- Charge the complete contact distribution and excess to the same margin. -/
theorem full_price_budget {n b c base lam excess beta drop margin : ℚ}
    (hE : 0 ≤ excess) (hprice : c*lam ≤ n*beta)
    (hlower : n*b-c*(base+lam*excess) ≤ margin)
    (hupper : margin ≤ n*(drop-beta*excess)) :
    n*b-c*base ≤ n*drop := by
  have hnonneg := mul_nonneg (sub_nonneg.mpr hprice) hE
  nlinarith

/-- A strict numeric surplus rules out the failed-auxiliary alternative. -/
theorem full_price_exclusion {n b c base lam excess beta drop margin : ℚ}
    (hE : 0 ≤ excess) (hprice : c*lam ≤ n*beta)
    (hlower : n*b-c*(base+lam*excess) ≤ margin)
    (hupper : margin ≤ n*(drop-beta*excess))
    (hstrict : n*drop < n*b-c*base) : False := by
  exact (not_le_of_gt hstrict) (full_price_budget hE hprice hlower hupper)

/-- The sharp threshold for the ordinary contact inequality used by this schedule.
Both sides are written without truncated natural subtraction. -/
theorem root_budget_iff (A : ℕ) :
    1073741824 * 321974000 + 886694 * (9 * 134217727) <
      886694 * (4 * A) + 1073741824 * A ↔ 321908206 ≤ A := by
  omega

/-- Prices for the original and complementary coefficient sections, counted once. -/
theorem extended_population :
    let n : ℕ := 1073741824
    let D : ℕ := 134217727
    let A : ℕ := 321908206
    let on := 558*((4*D+2)*9-2*D)+9*(n-A+1)
    let off := 1023*(2*D+2)+(n-A+1)
    on = 2553145229259 ∧ off = 275361305107 ∧
    on + off = 2828506534366 ∧ on + off < 3000000000000 ∧
    886694 * (4*A - 9*D) = n*(321974000-A) + 50654758 ∧
    n - A = 751833618 := by decide

/-- The verified maximum fits the sponsor budget at every larger prime. -/
theorem tolerance (p : ℕ)
    (hp : 52435875175126190479447740508185965837690552500527637822603658699938581184513 ≤ p) :
    154093508411226479031451819198004999490 * 2^128 ≤ p := by
  exact Nat.le_trans (by decide) hp

#print axioms root_budget_iff
#print axioms extended_population
#print axioms tolerance
#print axioms quadratic_coefficients
#print axioms weighted_tail
#print axioms full_price_budget
#print axioms full_price_exclusion
#print axioms four_coefficients
#print axioms contact_ideal
#print axioms coefficient_order
#print axioms hit_sum
#print axioms improved_contact
#print axioms positive_margin
#print axioms target_margin
end ProximityGap.EighthContactTail
