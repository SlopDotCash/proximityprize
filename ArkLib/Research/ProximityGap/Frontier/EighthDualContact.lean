/- Copyright (c) 2026 Proximity Prize Contributors.
SPDX-License-Identifier: MIT OR Apache-2.0 -/
import Mathlib.Tactic

/-!
# Two marked root budgets and a fifth-power coefficient

The companion proofs are in `two-root-budget.md` and `dual-contact-eighth.md`.
The chart, polynomial root counts and geometric proper-section theorem are
supplied in the written argument.
-/
set_option autoImplicit false
namespace ProximityGap.EighthDualContact

/-- Two independent root bounds can be charged in one marked-row inequality. -/
theorem marked_rows {ι : Type*} (S : Finset ι) (q g c : ι → ℚ)
    (M a b delta gamma D : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ x ∈ S, M - a * g x - b * c x ≤ q x)
    (hg : ∑ x ∈ S, g x ≤ delta + gamma)
    (hc : ∑ x ∈ S, c x ≤ delta - 2*D) :
    (S.card : ℚ)*M-a*(delta+gamma)-b*(delta-2*D) ≤ ∑ x ∈ S, q x := by
  have hsum := Finset.sum_le_sum hq
  simp only [Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul] at hsum
  simp_rw [← Finset.mul_sum] at hsum
  have hga := mul_le_mul_of_nonneg_left hg ha
  have hcb := mul_le_mul_of_nonneg_left hc hb
  linarith

/-- The old comparison retains a uniform gain at contacts through six. -/
theorem low_contact_gain (m i j A D delta : ℚ) :
    (m+5*i-j)*A-(i-j)*(delta+A-D)-j*(delta-2*D)
      - ((m+5*i)*A-i*(delta+A-D)) = j*D := by ring

/-- Two roots cause a piecewise affine order without separating the budget. -/
theorem cutoff_low (m i j g : ℚ) :
    m+5*i-j-(i-j)*g-j*(g-1) = m+(5-g)*i := by ring

theorem cutoff_high (m i j g : ℚ) :
    m+5*i-j-(i-j)*g-j*(g-2) = m+(5-g)*i+j := by ring

/-- The exact E3 endpoint comparison exceeds 64000 agreement units. -/
theorem e3_margin :
    (64000 : ℚ) <
      7145028516356701848166666008602962124618 /
        111348866038179228773371398370312745 := by norm_num

/-- The adjacent degree-ten endpoint has the same strict lower bound. -/
theorem e2d_margin :
    (64000 : ℚ) <
      2221736160539680763314479563596660356486 /
        34363461031789096998404821462355485 := by norm_num

/-- Every missing vertical order at a site off the linear core is paid.
The two contact implications use distinct chart identities. -/
theorem noncore_local (v g : ℕ) (c : ℚ)
    (hfour : 4 ≤ g → 4 ≤ 2*v) (hfive : 5 ≤ g → 5 ≤ 2*v)
    (h₀ : 0 ≤ c) (hlow : g < 4 → 2686000 ≤ c) (hedge : g = 4 → 886694 ≤ c) :
    3 * 886694 ≤ (v : ℚ) * 886694 + c := by
  rcases lt_trichotomy g 4 with h | h | h
  · have hv : 0 ≤ (v : ℚ) := by positivity
    linarith [hlow h]
  · have hv : 2 ≤ (v : ℚ) := by exact_mod_cast (show 2 ≤ v by omega)
    linarith [hedge h]
  · have hv : 3 ≤ (v : ℚ) := by exact_mod_cast (show 3 ≤ v by omega)
    linarith

/-- Noncore orders can be summed over the smaller set and charged on the full grid. -/
theorem noncore_count {ι : Type*} (S T : Finset ι) (hsub : T ⊆ S)
    (v c : ι → ℚ) (hv : ∀ i ∈ S, 0 ≤ v i) (hc : ∀ i ∈ S, 0 ≤ c i)
    (h : ∀ i ∈ T, 3 * 886694 ≤ v i * 886694 + c i) :
    (T.card : ℚ) * (3 * 886694) ≤ (∑ i ∈ S, v i) * 886694 + ∑ i ∈ S, c i := by
  calc
    _ = ∑ _i ∈ T, (3 * 886694 : ℚ) := by simp
    _ ≤ ∑ i ∈ T, (v i * 886694 + c i) := Finset.sum_le_sum h
    _ ≤ ∑ i ∈ S, (v i * 886694 + c i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      exact fun i hi _ => add_nonneg (mul_nonneg (hv i hi) (by norm_num)) (hc i hi)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Combining the two complementary-grid moments eliminates the unknown
degree of the horizontal factor against its multiplicity five. -/
theorem fifth_power_budget (m v c u excess A D drop : ℚ)
    (h₁ : A-D-u ≤ m)
    (h₂ : 2*A-3*D-(A-2*D)/1024-2*u ≤ m)
    (hdegree : v+5*u ≤ 3*D+excess)
    (hcount : m*(3*886694) ≤ v*886694+c)
    (hprice : c+886694*excess ≤ drop) :
    (5-1/512)*(A-2*D)*886694 ≤ drop := by
  linarith

/-- Exact comparison for the fifth-power exclusion. -/
theorem fifth_power_exclusion :
    (1073741824 : ℚ)*(321974000-321890000) <
      (5-1/512)*(321890000-2*134217727)*886694 := by norm_num

/-- Complete schedule arithmetic. The geometric maximum is an input to this check. -/
theorem endpoint_numbers :
    let A : ℕ := 321890000
    let n : ℕ := 1073741824
    let D : ℕ := 134217727
    558*((4*D+2)*9-2*D)+9*(n-A+1) = 2553145393113 ∧
    n-A = 751851824 ∧
    154092244649414417691014885355319220003 + 2942972544238737807269171582304482 =
      (154095187621958656428822154526901524485 : ℕ) := by decide

end ProximityGap.EighthDualContact
