/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.NearCapacity
import ArkLib.Data.CodingTheory.ProximityGap.KKH26PolyFieldCeiling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev

/-!
# From prime-weight estimates to coding-theory witnesses

The two endpoint estimates concern the actual Chebyshev sum in the class 1 modulo
the block length. They are explicit hypotheses. No zero-location or analytic
prime number theorem is imported here. See the accompanying research note.
-/

set_option autoImplicit false
namespace ArkLib.ProximityGap.Frontier.PrimeWindowTransfer

open Filter Finset Real CodingTheory ArkLib.ProximityGap.KKH26
open scoped NNReal ENNReal

noncomputable section

/-- Primes in the progression up to and including the real endpoint. -/
def primesTo (q : ℕ) (x : ℝ) : Finset ℕ :=
  (range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]

/-- Chebyshev's theta function in the residue class 1. -/
def theta (q : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ primesTo q x, log (p : ℝ)

private lemma mem_primesTo {q p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primesTo q x ↔ (p : ℝ) ≤ x ∧ p.Prime ∧ p ≡ 1 [MOD q] := by
  simp only [primesTo, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]

/-- A weight gain across the two endpoints lower bounds the closed window count.
The subtraction uses an open left endpoint, so an integral lower endpoint is harmless. -/
theorem weight_le_count (q : ℕ) (β : ℝ) (hx : 2 ≤ (q : ℝ) ^ β) :
    theta q (2 * (q : ℝ) ^ β) - theta q ((q : ℝ) ^ β) ≤
      ((tzWindow q β).card : ℝ) * log (2 * (q : ℝ) ^ β) := by
  let x := (q : ℝ) ^ β
  change 2 ≤ x at hx
  have hx0 : 0 ≤ x := by linarith
  have hx2 : 0 ≤ 2 * x := by linarith
  have hs : primesTo q x ⊆ primesTo q (2 * x) := by
    intro p hp
    obtain ⟨hle, h⟩ := (mem_primesTo hx0).mp hp
    exact (mem_primesTo hx2).mpr ⟨by linarith, h⟩
  let S := primesTo q (2 * x) \ primesTo q x
  have hsub : S ⊆ tzWindow q β := by
    intro p hp
    obtain ⟨hhi, hlo⟩ := mem_sdiff.mp hp
    obtain ⟨hb, hp', hr⟩ := (mem_primesTo hx2).mp hhi
    exact mem_tzWindow.mpr ⟨hp', hr, le_of_not_ge fun ha =>
      hlo ((mem_primesTo hx0).mpr ⟨ha, hp', hr⟩), hb⟩
  have hw : theta q (2 * x) - theta q x = ∑ p ∈ S, log (p : ℝ) :=
    sub_eq_iff_eq_add.mpr (sum_sdiff (f := fun p : ℕ => log (p : ℝ)) hs).symm
  rw [hw]
  have hlog : 0 ≤ log (2 * x) := log_nonneg (by linarith)
  have hup := sum_le_card_nsmul S (fun p : ℕ => log (p : ℝ)) (log (2 * x)) (by
    intro p hp
    obtain ⟨hp', _, _, hle⟩ := mem_tzWindow.mp (hsub hp)
    exact log_le_log (by exact_mod_cast hp'.pos) hle)
  rw [nsmul_eq_mul] at hup
  exact hup.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hlog)

/-- Only the upper error at the lower endpoint and the lower error at the upper
endpoint are needed. The signed formulation also handles unequal error bars. -/
theorem count_of_endpoints {q : ℕ} {β E₁ E₂ : ℝ} (hx : 2 ≤ (q : ℝ) ^ β)
    (lo : theta q ((q : ℝ) ^ β) - (q : ℝ) ^ β / q.totient ≤ E₁)
    (hi : 2 * (q : ℝ) ^ β / q.totient - theta q (2 * (q : ℝ) ^ β) ≤ E₂) :
    (q : ℝ) ^ β / q.totient - E₁ - E₂ ≤
      ((tzWindow q β).card : ℝ) * log (2 * (q : ℝ) ^ β) := by
  refine le_trans ?_ (weight_le_count q β hx)
  rw [mul_div_assoc] at hi
  linarith

/-- An analytic input uniform in the growing modulus. A theorem for each fixed
modulus with an unspecified starting point would not give this statement. -/
def UniformTheta : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ q : ℕ in atTop, ∀ x : ℝ, (q : ℝ) ≤ x →
    |theta q x - x / q.totient| ≤ C * √x * (log x) ^ 2

/-- Chebyshev's psi function counts all powers in the class. In particular,
a power may be congruent to one when its base is not. -/
def psi (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ 1 [MOD q], ArithmeticFunction.vonMangoldt n

/-- Removing the extra prime powers is uniform in the modulus. -/
theorem remove_powers (q : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    |psi q x - theta q x| ≤ 2 * √x * log x := by
  have hs : primesTo q x =
      (Ioc 0 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧ p ≡ 1 [MOD q]) := by
    ext p
    simp only [primesTo, mem_filter, mem_range, Nat.lt_succ_iff, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.1.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  apply le_trans _ (Chebyshev.psi_sub_theta_le hx)
  rw [psi, theta, hs, ← Real.norm_eq_abs, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  split_ifs <;> simp [*, ArithmeticFunction.vonMangoldt_apply_prime, abs_of_nonneg]

/-- A relaxed envelope for the explicit formula. This single analytic
assumption works both at the stated endpoints and for growing q. -/
def PsiEstimate : Prop :=
  ∀ q : ℕ, 2^30 ≤ q → ∀ x : ℝ, (q : ℝ) ≤ x →
    |psi q x - x / q.totient| ≤ 512 * √x * (log x)^2

theorem theta_of_psi (h : PsiEstimate) {q : ℕ} (hq : 2^30 ≤ q)
    {x : ℝ} (hx : (q:ℝ) ≤ x) :
    |theta q x - x / q.totient| ≤ 514 * √x * (log x)^2 := by
  have hx4 : 4 ≤ x :=
    le_trans (by exact_mod_cast (le_trans (by decide : 4 ≤ 2^30) hq)) hx
  have hl : 1 ≤ log x := by
    apply le_trans _ (log_le_log (by norm_num : (0:ℝ) < 4) hx4)
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  have h1 := remove_powers q (by linarith : 1 ≤ x)
  have h2 := h q hq x hx
  rw [abs_sub_comm] at h1
  apply (abs_sub_le _ (psi q x) _).trans
  apply (add_le_add h1 h2).trans
  have he := mul_le_mul_of_nonneg_left
    (show log x ≤ (log x)^2 by nlinarith) (by positivity : 0 ≤ 2 * √x)
  linarith

theorem uniform_of_psi (h : PsiEstimate) : UniformTheta :=
  ⟨514, by norm_num, (eventually_ge_atTop (2^30)).mono fun _ hq _ hx => theta_of_psi h hq hx⟩

#print axioms remove_powers
#print axioms uniform_of_psi

private lemma double_error {C x : ℝ} (hc : 0 < C) (hx : 2 ≤ x) :
    C * √(2 * x) * (log (2 * x)) ^ 2 ≤ 8 * (C * √x * (log x) ^ 2) := by
  have h0 : 0 < x := by linarith
  have hs : √(2 * x) ≤ 2 * √x := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (by positivity)
  have hl : log (2 * x) ≤ 2 * log x := by
    rw [log_mul (by norm_num) h0.ne']
    linarith [log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hl0 : 0 ≤ log (2 * x) := log_nonneg (by linarith)
  calc
    _ ≤ C * (2 * √x) * (2 * log x) ^ 2 := by gcongr
    _ = _ := by ring

private lemma room {β C : ℝ} (hβ : 2 < β) (hc : 0 < C) :
    ∀ᶠ q : ℕ in atTop,
      9 * (C * √((q : ℝ) ^ β) * (log ((q : ℝ) ^ β)) ^ 2) ≤
        (q : ℝ) ^ β / q.totient / 2 := by
  let s := 1/2 - β⁻¹
  have hb : 0 < β := by linarith
  have hs : 0 < s := by
    dsimp [s]
    rw [sub_pos, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hβ
  have hg := (isLittleO_log_rpow_rpow_atTop 2 hs).def
    (by positivity : (0 : ℝ) < 1 / (18 * C))
  have ht : Tendsto (fun q : ℕ => (q : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually hg, eventually_ge_atTop 2] with q h hq
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let x := (q : ℝ) ^ β
  have hx : 0 < x := by unfold x; positivity
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  change ‖(log x) ^ (2 : ℝ)‖ ≤ 1 / (18 * C) * ‖x ^ s‖ at h
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at h
  have he : x ^ s * √x * q = x := by
    have hq' : x ^ β⁻¹ = q := by
      dsimp [x]
      rw [← Real.rpow_mul hq0.le, mul_inv_cancel₀ hb.ne', Real.rpow_one]
    calc
      _ = x ^ s * x ^ (1 / 2 : ℝ) * x ^ β⁻¹ := by rw [hq', Real.sqrt_eq_rpow]
      _ = x := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx,
          show s + 1 / 2 + β⁻¹ = 1 by dsimp [s]; ring, Real.rpow_one]
  have hqφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hφ]
  change 9 * (C * √x * (log x) ^ 2) * 2 * q.totient ≤ x
  calc
    _ ≤ 9 * (C * √x * (1 / (18 * C) * x ^ s)) * 2 * q := by gcongr
    _ = x ^ s * √x * q := by field_simp; norm_num
    _ = x := he

/-- For every exponent strictly above two we retain at least half of the
main term, uniformly for all sufficiently large moduli. -/
theorem eventual_count (h : UniformTheta) {β : ℝ} (hβ : 2 < β) :
    ∀ᶠ q : ℕ in atTop,
      (q : ℝ) ^ β / q.totient / 2 ≤
        ((tzWindow q β).card : ℝ) * log (2 * (q : ℝ) ^ β) := by
  obtain ⟨C, hc, h⟩ := h
  filter_upwards [h, room hβ hc, eventually_ge_atTop 2] with q h he hq
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hx : (q : ℝ) ≤ (q : ℝ) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (q : ℝ)) (by linarith : (1 : ℝ) ≤ β)
  have hlow := (abs_le.mp (h _ hx)).2
  have hhigh := (abs_le.mp (h (2 * (q : ℝ) ^ β) (by linarith))).1
  have hcount := count_of_endpoints (h2.trans hx) hlow
    (sub_le_iff_le_add'.mpr (show 2 * (q : ℝ) ^ β / q.totient ≤
      theta q (2 * (q : ℝ) ^ β) + C * √(2 * (q : ℝ) ^ β) * (log (2 * (q : ℝ) ^ β)) ^ 2 by
        linarith))
  linarith [double_error hc (h2.trans hx)]

/-- This discharges the dyadic prime-window premise of the upstream
near-capacity theorem from the uniform analytic estimate alone. -/
theorem nearCapacityPrimeSupply (h : UniformTheta) (c : ℝ≥0) :
    NearCapacityPrimeSupply c := by
  let β := max ((c : ℝ) + 2) (12 / 5) + 1
  have hb : 2 < β := by
    dsimp [β]
    linarith [le_max_right ((c : ℝ) + 2) (12 / 5)]
  refine ⟨β, by dsimp [β]; linarith, fun K₀ => ?_⟩
  have ht : Tendsto (fun K : ℕ => 2 ^ K : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨K, hK, hcount⟩ := ((eventually_ge_atTop K₀).and
    (ht.eventually (eventual_count h hb))).exists
  let q := 2 ^ K
  have hφ : 0 < (q.totient : ℝ) :=
    by exact_mod_cast Nat.totient_pos.mpr (show 0 < q by unfold q; positivity)
  have hne : (tzWindow q β).Nonempty := by
    by_contra hn
    have hz : (tzWindow q β).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    change (q : ℝ) ^ β / q.totient / 2 ≤ ((tzWindow q β).card : ℝ) * _ at hcount
    rw [hz, Nat.cast_zero, zero_mul] at hcount
    have hq : 0 < q := by unfold q; positivity
    exact (not_le_of_gt (by positivity)) hcount
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hp, hr, hl, hu⟩ := mem_tzWindow.mp hp
  refine ⟨K, hK, p, hp, (Nat.modEq_iff_dvd' hp.one_le).mp hr.symm, ?_, ?_⟩
  · simpa [q] using hl
  · simpa [q] using hu

/-- The entire coding conclusion retains just the explicit analytic hypothesis. -/
theorem nearCapacity (h : UniformTheta) (c ρ : ℝ≥0) (hρ : 0 < ρ) (hhalf : ρ < 1 / 2) :
    NearCapacityCaLowerBound c ρ :=
  exists_rs_epsCa_large_near_capacity_of_primes c ρ hρ hhalf (nearCapacityPrimeSupply h c)

#print axioms eventual_count
#print axioms nearCapacityPrimeSupply
#print axioms nearCapacity

/-- The two values required from Lee, Corollary 1.1 (3), table 1 at log x₀ = 30.
The negative additive term is discarded. -/
def BandEstimate (x : ℝ) : Prop :=
  |theta (2^30) x - x / 2^29| ≤
    (log x / (8 * π) + log ((2 : ℝ)^30) / (2 * π) + 5.66833) * √x * log x

private lemma band_error {x : ℝ} (hx : 2 ≤ x) (hu : x ≤ 2^181) (he : BandEstimate x) :
    |theta (2^30) x - x / 2^29| ≤ 2^102 := by
  have hs : √x ≤ 2^91 := by rw [sqrt_le_iff]; constructor <;> linarith
  have hl : log x ≤ 126 := by
    have h := log_le_log (by linarith : 0 < x) hu
    rw [log_pow] at h
    push_cast at h
    linarith [Real.log_two_lt_d9]
  have hq : log ((2 : ℝ)^30) ≤ 21 := by
    rw [log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have ha : log x / (8 * π) ≤ 6 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hb : log ((2 : ℝ)^30) / (2 * π) ≤ 4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith [Real.pi_gt_three])
  have hl0 : 0 ≤ log x := log_nonneg (by linarith)
  apply he.trans
  calc
    _ ≤ (16 : ℝ) * 2^91 * 126 := by
      have h : log x / (8 * π) + log ((2 : ℝ)^30) / (2 * π) + 5.66833 ≤ 16 := by linarith
      gcongr
    _ ≤ _ := by norm_num

private lemma sixth_power : ((↑(2^30 : ℕ) : ℝ) ^ (6 : ℝ)) = 2^180 := by
  rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

private lemma supply_of_errors
    (lo : |theta (2^30) (2^180) - 2^180 / 2^29| ≤ 2^116)
    (hi : |theta (2^30) (2^181) - 2^181 / 2^29| ≤ 2^116) :
    TZPrimeSupply (2^30) 6 (2^144) := by
  have ha := (abs_le.mp lo).2
  have hb := (abs_le.mp hi).1
  have hx : (2 : ℝ) ≤ (↑(2^30 : ℕ) : ℝ) ^ (6 : ℝ) := by rw [sixth_power]; norm_num
  have hφ : ((Nat.totient (2^30) : ℕ) : ℝ) = 2^29 := by
    rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 30)]
    norm_num
  have h2 : (2 : ℝ) * 2^180 = 2^181 := by norm_num
  have hweight := count_of_endpoints (E₁ := 2^116) (E₂ := 2^116) hx
    (by rw [sixth_power, hφ]; exact ha)
    (by rw [sixth_power, hφ, h2]; linarith)
  rw [sixth_power, hφ, h2] at hweight
  have hlog : log ((2 : ℝ)^181) ≤ 126 := by
    rw [log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hcount := hweight.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
  constructor
  have h : (2 : ℝ)^144 ≤ ((tzWindow (2^30) 6).card : ℝ) := by
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 126)
    exact le_trans (by norm_num) hcount
  exact_mod_cast h

/-- At length 2^30 the two endpoint estimates supply at least 2^144 distinct
primes in the sixth-power window. -/
theorem production_supply (lo : BandEstimate (2^180)) (hi : BandEstimate (2^181)) :
    TZPrimeSupply (2^30) 6 (2^144) := by
  apply supply_of_errors
  · exact (band_error (by norm_num) (by norm_num) lo).trans (by norm_num)
  · exact (band_error (by norm_num) le_rfl hi).trans (by norm_num)

/-- The explicit prime-power estimate also supplies the required band.
The sharper constants of Lee are optional. -/
theorem supply_of_psi (h : PsiEstimate) : TZPrimeSupply (2^30) 6 (2^144) := by
  have aux (x : ℝ) (hx : 2^30 ≤ x) (hu : x ≤ 2^181) :
      |theta (2^30) x - x / 2^29| ≤ 2^116 := by
    have h0 : 1 ≤ x := by linarith
    have ht := theta_of_psi h (q := 2^30) le_rfl (show ((2^30:ℕ):ℝ) ≤ x by exact_mod_cast hx)
    rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 30)] at ht
    have hφ : (((2^(30-1) * (2-1):ℕ)):ℝ) = 2^29 := by norm_num
    rw [hφ] at ht
    have hs : √x ≤ 2^91 := by rw [sqrt_le_iff]; constructor <;> linarith
    have hl : log x ≤ 126 := by
      have hh := log_le_log (by linarith : 0 < x) hu
      rw [log_pow] at hh
      push_cast at hh
      linarith [Real.log_two_lt_d9]
    have hl0 := log_nonneg h0
    apply ht.trans
    calc
      _ ≤ (514:ℝ) * 2^91 * 126^2 := by gcongr
      _ ≤ _ := by norm_num
  exact supply_of_errors (aux _ (by norm_num) (by norm_num)) (aux _ (by norm_num) le_rfl)

#print axioms supply_of_psi
#print axioms production_supply

private lemma signed_count : 2^18 * Nat.choose (2^(7-1)) 18 = 944161106432643563520 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  decide

/-- A weighted version of the collision argument bounds the entire set of
exceptional primes at once. The parameter x is a lower cutoff. -/
theorem collision_budget {μ r : ℕ} {x : ℝ} (hμ : 1 ≤ μ) (hr : r ≤ 2^(μ-1)) (hx : 2 ≤ x) :
    ∃ B : Finset ℕ, (B.card : ℝ) ≤
        (((2 ^ r * (2 ^ (μ - 1)).choose r) ^ 2 : ℕ) : ℝ) *
          (log ((((2 : ℕ)^μ)^2^(μ-1) : ℕ) : ℝ) / log x) ∧
      ∀ p : ℕ, p.Prime → x ≤ p → p ∉ B →
        ∀ a ∈ sigData (2^(μ-1)) r, ∀ b ∈ sigData (2^(μ-1)) r, a ≠ b →
          ¬ (p : ℤ) ∣ collisionResultant μ a b := by
  classical
  let P := collisionPairs μ r
  let R := fun i : Fin P.card =>
    collisionResultant μ (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2
  have hR (i : Fin P.card) : R i ≠ 0 := by
    obtain ⟨ha, hb, hc⟩ := mem_collisionPairs.mp (P.equivFin.symm i).2
    exact collisionResultant_ne_zero hμ ha hb hc
  let M := ((2 : ℕ)^μ)^2^(μ-1)
  have hM (i : Fin P.card) : ((R i).natAbs : ℝ) ≤ M := by
    obtain ⟨ha, hb, _⟩ := mem_collisionPairs.mp (P.equivFin.symm i).2
    exact_mod_cast natAbs_collisionResultant_le hμ ha hb hr
  refine ⟨univ.biUnion fun i : Fin P.card => bigPrimeFactors x (R i),
    (card_biUnion_bigPrimeFactors_le hR hM hx).trans ?_, ?_⟩
  · have h1 : (1:ℝ) ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt (show 0 < M by unfold M; positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_collisionPairs_le_square μ r)
      (div_nonneg (log_nonneg h1) (log_nonneg (by linarith)))
  intro p hp hl hnot a ha b hb hab hd
  have hq : (a, b) ∈ P := mem_collisionPairs.mpr ⟨ha, hb, hab⟩
  let i := P.equivFin ⟨(a,b), hq⟩
  have hdiv : (p : ℤ) ∣ R i := by simpa [R, i] using hd
  exact hnot (mem_biUnion.mpr
    ⟨i, mem_univ _, mem_bigPrimeFactors.mpr ⟨hp, hdiv, hR i, hl⟩⟩)

set_option maxRecDepth 8192 in
private lemma one_tenth {t : ℕ}
    (ht : (t:ℝ) ≤ (944161106432643563520:ℝ)^2 * (64 * 7 / 180)) : 10 * t < 2^144 := by
  have hcost : (944161106432643563520:ℝ)^2 * (64 * 7 / 180) < (2:ℝ)^144 / 10 := by
    norm_num
  have hu := ht.trans_lt hcost
  rw [lt_div_iff₀ (by norm_num), mul_comm] at hu
  exact_mod_cast hu

/-- Outside a small exceptional set the threshold bound holds for every
generator of the prescribed order. This statement uses no prime supply. -/
theorem exception_budget :
    ∃ B : Finset ℕ, 10 * B.card < 2^144 ∧
      ∀ p ∈ tzWindow (2^30) 6, p ∉ B → ∀ (_ : Fact p.Prime) (g : ZMod p),
        orderOf g = 2^30 →
        _root_.ProximityGap.MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          (evalCode g (2^30) (2^27)) ((2 : ℝ≥0∞)^128)⁻¹ ≤ (55 : ℝ≥0) / 64 := by
  obtain ⟨B, hb, hall⟩ := collision_budget (μ := 7) (r := 18) (by decide) (by decide)
    (by norm_num : (2:ℝ) ≤ 2^180)
  refine ⟨B, ?_, ?_⟩
  · rw [signed_count, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      log_pow, log_pow, log_pow] at hb
    have ht : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
    push_cast at hb
    rw [← mul_assoc, mul_div_mul_right _ _ ht] at hb
    exact one_tenth hb
  intro p hpwin hnot hfact g hg
  obtain ⟨hp, _, hl, hu⟩ := mem_tzWindow.mp hpwin
  rw [sixth_power] at hl hu
  have hgood := hall p hp hl hnot
  have hu' : p ≤ 2^181 := by
    exact_mod_cast hu.trans (show (2 : ℝ) * 2^180 ≤ 2^181 by norm_num)
  have htol : ((2 : ℝ≥0∞)^128)⁻¹ <
      ((2^18 * Nat.choose (2^(7-1)) 18 : ℕ) : ℝ≥0∞) / (p : ℝ≥0∞) := by
    rw [signed_count, ENNReal.lt_div_iff_mul_lt (Or.inl (by exact_mod_cast hp.ne_zero)) (by simp)]
    have hp' : (p : ℝ≥0∞) ≤ 2^181 := by exact_mod_cast hu'
    apply lt_of_le_of_lt (mul_le_mul_right hp' _)
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_lt_iff (by simp) (by simp)]
    norm_num
  have hp' : 2^7 < p := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : (2:ℝ)^7 < 2^180) hl
  have hh := kkh26_mcaDeltaStar_le_of_not_dvd (n := 2^30) (μ := 7) (m := 2^23) (r := 18) (g := g)
    (by decide) (by decide) (by decide) hg hp' (by decide) (by decide) hgood _ htol
  apply hh.trans
  norm_num

/-- More than nine tenths of the splitting primes in the band have the
degree-cap n/8 bound at error tolerance 2⁻¹²⁸. -/
theorem degree_eighth_window (supply : TZPrimeSupply (2^30) 6 (2^144)) :
    ∃ G : Finset ℕ, G ⊆ tzWindow (2^30) 6 ∧
      9 * (tzWindow (2^30) 6).card < 10 * G.card ∧
      ∀ p ∈ G, ∀ (_ : Fact p.Prime) (g : ZMod p), orderOf g = 2^30 →
        _root_.ProximityGap.MCAThresholdLedger.mcaDeltaStar (F := ZMod p)
          (evalCode g (2^30) (2^27)) ((2 : ℝ≥0∞)^128)⁻¹ ≤ (55 : ℝ≥0) / 64 := by
  obtain ⟨B, hB, h⟩ := exception_budget
  refine ⟨tzWindow (2^30) 6 \ B, sdiff_subset, ?_, fun p hp =>
    h p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2⟩
  have hc := supply.le_card
  have hd := card_le_card_sdiff_add_card (s := tzWindow (2^30) 6) (t := B)
  omega

#print axioms exception_budget
#print axioms degree_eighth_window

end
end ArkLib.ProximityGap.Frontier.PrimeWindowTransfer
