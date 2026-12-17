/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors (swarm 2026-12-16, lane 29)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29ClassCountDP
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Basic

/-!
# Lane 29 — subset-sum class counts on `ℤ/2^ν` by characters

For `n = 2^ν` (`ν ≥ 1`), `cnt n A m s` is the number of `m`-subsets of `A ⊆ ℕ` (all `< n`)
whose sum is `≡ s (mod n)`.

* `cnt_range_odd` (**rotation/uniformity**): for odd `e ≤ n`,
  `n · cnt n (range n) e s = C(n, e)` for every residue `s`.
* `cnt_erase_zero_le` (**anchored classes**): for every `m < n` and `s`,
  `n · cnt n ((range n).erase 0) m s ≤ C(n-1, m) + (n-1)·n·2^(n/2)`.

Both come from one computation: `n · cnt = Σ_j ω^{-js} e_m(ω^{ja} : a ∈ A)` (orthogonality), and
for `j ≠ 0` the root `η = ω^j` has even order `d ∣ n`, so `∏_{a<n} (X + η^a) = (X^d - 1)^{n/d}`.
These replace kernel DPs, which do not scale: at `n = 128` the DP used more than 28 GB.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.S16L29DP

open Polynomial Finset

/-- `e_m(η^a : a ∈ A)`. -/
noncomputable def esum (A : Finset ℕ) (m : ℕ) (η : ℂ) : ℂ :=
  ∑ S ∈ A.powersetCard m, ∏ a ∈ S, η ^ a

/-! ## 1. Orthogonality -/

theorem dvd_add_sub_iff {n σ s : ℕ} (hs : s < n) : n ∣ σ + (n - s) ↔ σ % n = s := by
  constructor
  · rintro ⟨c, hc⟩
    have hc0 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h; omega
      · exact h
    have hmul : n * (c - 1) = n * c - n := Nat.mul_sub_one n c
    have hnc : n ≤ n * c := Nat.le_mul_of_pos_right n hc0
    have : σ = n * (c - 1) + s := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · intro h
    refine ⟨σ / n + 1, ?_⟩
    have := Nat.div_add_mod σ n
    rw [h] at this
    rw [mul_add, mul_one]
    omega

theorem sum_pow_root {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (σ s : ℕ)
    (hs : s < n) :
    ∑ j ∈ range n, (ω ^ (σ + (n - s))) ^ j = if σ % n = s then (n : ℂ) else 0 := by
  split_ifs with h
  · have h1 : ω ^ (σ + (n - s)) = 1 := (hω.pow_eq_one_iff_dvd _).mpr ((dvd_add_sub_iff hs).mpr h)
    simp [h1]
  · have h1 : ω ^ (σ + (n - s)) ≠ 1 := fun h' =>
      h ((dvd_add_sub_iff hs).mp ((hω.pow_eq_one_iff_dvd _).mp h'))
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self, zero_div]

theorem orth {ω : ℂ} {n : ℕ} (hω : IsPrimitiveRoot ω n) (_hn : 0 < n) (A : Finset ℕ) (m s : ℕ)
    (hs : s < n) :
    ((n * cnt n A m s : ℕ) : ℂ) = ∑ j ∈ range n, (ω ^ j) ^ (n - s) * esum A m (ω ^ j) := by
  simp only [esum, mul_sum]
  rw [sum_comm]
  have : ∀ S ∈ A.powersetCard m, ∑ j ∈ range n, (ω ^ j) ^ (n - s) * ∏ a ∈ S, (ω ^ j) ^ a
      = if S.sum id % n = s then (n : ℂ) else 0 := by
    intro S _
    rw [← sum_pow_root hω (S.sum id) s hs]
    refine sum_congr rfl (fun j _ => ?_)
    rw [prod_pow_eq_pow_sum, ← pow_add, ← pow_mul, ← pow_mul, mul_comm j, add_comm]
    rfl
  rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, cnt]
  push_cast
  ring

/-! ## 2. Coefficients of `∏ (X + η^a)` -/

theorem esum_eq_coeff (A : Finset ℕ) (m : ℕ) (hm : m ≤ A.card) (η : ℂ) :
    esum A m η = (∏ a ∈ A, (X + C (η ^ a))).coeff (A.card - m) := by
  rw [Finset.prod_X_add_C_coeff A (fun a => η ^ a) (Nat.sub_le _ _),
    Nat.sub_sub_self hm]
  rfl

theorem esum_one (A : Finset ℕ) (m : ℕ) : esum A m 1 = (A.card.choose m : ℂ) := by
  simp [esum, card_powersetCard]

theorem prod_X_sub_C_range {η : ℂ} {d : ℕ} (hd : 0 < d) (hη : IsPrimitiveRoot η d) :
    ∏ x ∈ range d, (X - C (η ^ x)) = X ^ d - 1 := by
  classical
  rw [X_pow_sub_one_eq_prod hd hη]
  have hinj : Set.InjOn (fun x : ℕ => η ^ x) (range d : Set ℕ) := fun a ha b hb h =>
    hη.pow_inj (mem_range.mp ha) (mem_range.mp hb) h
  have himg : (range d).image (fun x => η ^ x) = nthRootsFinset d (1 : ℂ) := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x, -, rfl⟩ := mem_image.mp hz
      rw [mem_nthRootsFinset hd, ← pow_mul, mul_comm, pow_mul, hη.pow_eq_one, one_pow]
    · rw [hη.card_nthRootsFinset, card_image_of_injOn hinj, card_range]
  rw [← himg, prod_image hinj]

theorem prod_X_add_C_range {η : ℂ} {d : ℕ} (hd : 0 < d) (hev : Even d)
    (hη : IsPrimitiveRoot η d) :
    ∏ x ∈ range d, (X + C (η ^ x)) = X ^ d - 1 := by
  have h := congrArg (fun p : ℂ[X] => p.comp (-X)) (prod_X_sub_C_range hd hη)
  simp only [sub_comp, X_pow_comp, one_comp] at h
  rw [Polynomial.prod_comp] at h
  simp only [sub_comp, X_comp, C_comp] at h
  have h2 : ∏ x ∈ range d, (-X - C (η ^ x)) = ∏ x ∈ range d, (-1 : ℂ[X]) * (X + C (η ^ x)) :=
    prod_congr rfl (fun x _ => by ring)
  rw [h2, prod_mul_distrib, prod_const, card_range, hev.neg_one_pow, one_mul,
    hev.neg_pow] at h
  exact h

theorem prod_X_add_C_range_mul {η : ℂ} {d : ℕ} (hd : 0 < d) (hev : Even d)
    (hη : IsPrimitiveRoot η d) (N : ℕ) :
    ∏ x ∈ range (d * N), (X + C (η ^ x)) = (X ^ d - 1) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [mul_add, mul_one, prod_range_add, ih, pow_succ]
      congr 1
      rw [← prod_X_add_C_range hd hev hη]
      refine prod_congr rfl (fun x _ => ?_)
      rw [pow_add, pow_mul, hη.pow_eq_one, one_pow, one_mul]

theorem coeff_X_pow_sub_one_pow (d N l : ℕ) :
    ((X ^ d - 1 : ℂ[X]) ^ N).coeff l
      = ∑ k ∈ range (N + 1), if l = d * k then (-1) ^ (N - k) * (N.choose k : ℂ) else 0 := by
  rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
  refine sum_congr rfl (fun k _ => ?_)
  have : (X ^ d) ^ k * (-1 : ℂ[X]) ^ (N - k) * (N.choose k : ℂ[X])
      = C ((-1) ^ (N - k) * (N.choose k : ℂ)) * X ^ (d * k) := by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, ← pow_mul]
    ring
  rw [this, coeff_C_mul_X_pow]

theorem norm_coeff_X_pow_sub_one_pow (d N l : ℕ) :
    ‖((X ^ d - 1 : ℂ[X]) ^ N).coeff l‖ ≤ 2 ^ N := by
  rw [coeff_X_pow_sub_one_pow]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ range (N + 1),
      ‖(if l = d * k then (-1) ^ (N - k) * (N.choose k : ℂ) else 0)‖ ≤ (N.choose k : ℝ) := by
    intro k _
    split_ifs
    · simp
    · simp
  refine (sum_le_sum this).trans ?_
  rw [← Nat.cast_sum, Nat.sum_range_choose]
  push_cast
  rfl

theorem coeff_X_pow_sub_one_pow_odd (d N l : ℕ) (hd : Even d) (hl : Odd l) :
    ((X ^ d - 1 : ℂ[X]) ^ N).coeff l = 0 := by
  rw [coeff_X_pow_sub_one_pow]
  refine sum_eq_zero (fun k _ => ?_)
  have : l ≠ d * k := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hl) (hd.mul_right k)
  simp [this]

/-! ## 3. Roots of unity of `2`-power order -/

theorem order_facts {ω : ℂ} {ν : ℕ} (hω : IsPrimitiveRoot ω (2 ^ ν)) {j : ℕ} (hj0 : 0 < j)
    (hj : j < 2 ^ ν) :
    ∃ d, 0 < d ∧ Even d ∧ d ∣ 2 ^ ν ∧ 2 * (2 ^ ν / d) ≤ 2 ^ ν ∧ IsPrimitiveRoot (ω ^ j) d := by
  set d := orderOf (ω ^ j)
  have hdvd : d ∣ 2 ^ ν := orderOf_dvd_of_pow_eq_one (by
    rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow])
  have hne : ω ^ j ≠ 1 := hω.pow_ne_one_of_pos_of_lt hj0.ne' hj
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hdi
    exact hne (orderOf_eq_one_iff.mp hdi)
  have hd0 : 0 < d := by rw [hdi]; positivity
  refine ⟨d, hd0, ?_, hdvd, ?_, IsPrimitiveRoot.orderOf _⟩
  · rw [hdi]; exact (Nat.even_pow.mpr ⟨even_two, hi0⟩)
  · obtain ⟨c, hc⟩ := hdvd
    have h2 : 2 ≤ d := by rw [hdi]; exact Nat.le_self_pow hi0 2
    rw [hc, Nat.mul_div_cancel_left _ hd0]
    nlinarith

theorem sum_range_split (f : ℕ → ℂ) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ range n, f j = f 0 + ∑ j ∈ Ico 1 n, f j := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hn]

/-! ## 4. Uniform classes for odd size -/

theorem esum_range_odd {ω : ℂ} {ν : ℕ} (hω : IsPrimitiveRoot ω (2 ^ ν)) (hν : 1 ≤ ν) {e : ℕ}
    (he : Odd e) (hen : e ≤ 2 ^ ν) {j : ℕ} (hj0 : 0 < j) (hj : j < 2 ^ ν) :
    esum (range (2 ^ ν)) e (ω ^ j) = 0 := by
  obtain ⟨d, hd0, hev, hdvd, -, hη⟩ := order_facts hω hj0 hj
  rw [esum_eq_coeff _ _ (by rw [card_range]; exact hen), card_range]
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, prod_X_add_C_range_mul hd0 hev hη, ← hc]
  apply coeff_X_pow_sub_one_pow_odd d c _ hev
  have hn : Even (2 ^ ν) := Nat.even_pow.mpr ⟨even_two, by omega⟩
  exact Nat.Even.sub_odd hen hn he

/-- **Rotation/uniformity.** For `n = 2^ν` and odd `e ≤ n`, every residue class of
`e`-subsets of `ℤ/n` has exactly `C(n, e)/n` elements. -/
theorem cnt_range_odd {ν : ℕ} (hν : 1 ≤ ν) {e : ℕ} (he : Odd e) (hen : e ≤ 2 ^ ν) (s : ℕ)
    (hs : s < 2 ^ ν) :
    2 ^ ν * cnt (2 ^ ν) (range (2 ^ ν)) e s = (2 ^ ν).choose e := by
  have hn : 0 < 2 ^ ν := by positivity
  have hω := Complex.isPrimitiveRoot_exp (2 ^ ν) hn.ne'
  have h := orth hω hn (range (2 ^ ν)) e s hs
  rw [sum_range_split _ hn, pow_zero, one_pow, one_mul, esum_one,
    card_range, sum_eq_zero (fun j hj => by
      rw [mem_Ico] at hj
      rw [esum_range_odd hω hν he hen (by omega) hj.2, mul_zero]), add_zero] at h
  exact_mod_cast h

/-! ## 5. Anchored classes -/

theorem norm_coeff_of_mul (Q R : ℂ[X]) (hQR : (X + C 1) * Q = R) (B : ℝ)
    (hR : ∀ l, ‖R.coeff l‖ ≤ B) : ∀ i, ‖Q.coeff i‖ ≤ (i + 1) * B := by
  have h0 : Q.coeff 0 = R.coeff 0 := by
    rw [← hQR, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul, one_mul, zero_add]
  have hs : ∀ i, Q.coeff (i + 1) = R.coeff (i + 1) - Q.coeff i := by
    intro i
    rw [← hQR, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, one_mul]
    ring
  intro i
  induction i with
  | zero => rw [h0]; simpa using hR 0
  | succ i ih =>
      rw [hs]
      refine (norm_sub_le _ _).trans ?_
      have := hR (i + 1)
      push_cast
      linarith

theorem norm_esum_erase_le {ω : ℂ} {ν : ℕ} (hω : IsPrimitiveRoot ω (2 ^ ν)) {m : ℕ}
    (hm : m < 2 ^ ν) {j : ℕ} (hj0 : 0 < j) (hj : j < 2 ^ ν) :
    ‖esum ((range (2 ^ ν)).erase 0) m (ω ^ j)‖ ≤ 2 ^ ν * 2 ^ (2 ^ ν / 2) := by
  obtain ⟨d, hd0, hev, hdvd, hle, hη⟩ := order_facts hω hj0 hj
  have hcard : ((range (2 ^ ν)).erase 0).card = 2 ^ ν - 1 := by
    rw [card_erase_of_mem (mem_range.mpr (by positivity)), card_range]
  rw [esum_eq_coeff _ _ (by rw [hcard]; omega), hcard]
  obtain ⟨c, hc⟩ := hdvd
  have hQR : (X + C 1) * ∏ a ∈ (range (2 ^ ν)).erase 0, (X + C ((ω ^ j) ^ a))
      = (X ^ d - 1) ^ c := by
    rw [← prod_X_add_C_range_mul hd0 hev hη c, ← hc]
    have := mul_prod_erase (range (2 ^ ν)) (fun x => X + C ((ω ^ j) ^ x))
      (mem_range.mpr (by positivity : 0 < 2 ^ ν))
    simpa using this
  have hcd : c = 2 ^ ν / d := by rw [hc, Nat.mul_div_cancel_left _ hd0]
  have hB := norm_coeff_of_mul _ _ hQR (2 ^ c) (norm_coeff_X_pow_sub_one_pow d c)
    (2 ^ ν - 1 - m)
  refine hB.trans ?_
  have h1 : ((2 ^ ν - 1 - m : ℕ) : ℝ) + 1 ≤ 2 ^ ν := by
    have : 2 ^ ν - 1 - m + 1 ≤ 2 ^ ν := by omega
    exact_mod_cast this
  have h2 : (2 : ℝ) ^ c ≤ 2 ^ (2 ^ ν / 2) := by
    apply pow_le_pow_right₀ (by norm_num)
    rw [hcd]; omega
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **Anchored classes.** For `n = 2^ν`, `m < n` and every residue `s`,
`n · #{m-subsets of ℤ/n ∖ {0} with sum ≡ s} ≤ C(n-1, m) + (n-1)·n·2^(n/2)`. -/
theorem cnt_erase_zero_le {ν : ℕ} {m : ℕ} (hm : m < 2 ^ ν) (s : ℕ) (hs : s < 2 ^ ν) :
    2 ^ ν * cnt (2 ^ ν) ((range (2 ^ ν)).erase 0) m s
      ≤ (2 ^ ν - 1).choose m + (2 ^ ν - 1) * (2 ^ ν * 2 ^ (2 ^ ν / 2)) := by
  have hn : 0 < 2 ^ ν := by positivity
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (2 ^ ν) :=
    ⟨_, Complex.isPrimitiveRoot_exp (2 ^ ν) hn.ne'⟩
  set A := (range (2 ^ ν)).erase 0
  set K := 2 ^ ν * cnt (2 ^ ν) A m s
  have h := orth hω hn A m s hs
  have hcard : A.card = 2 ^ ν - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hn), card_range]
  rw [sum_range_split _ hn, pow_zero, one_pow, one_mul, esum_one, hcard] at h
  have hrest : ‖∑ j ∈ Ico 1 (2 ^ ν), (ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j)‖
      ≤ ((2 ^ ν - 1 : ℕ) : ℝ) * (2 ^ ν * 2 ^ (2 ^ ν / 2)) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Ico 1 (2 ^ ν), ‖(ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j)‖
        ≤ 2 ^ ν * 2 ^ (2 ^ ν / 2) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [norm_mul, norm_pow, norm_pow, hω.norm'_eq_one hn.ne', one_pow, one_pow, one_mul]
      exact norm_esum_erase_le hω hm (by omega) hj.2
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hc : ((((K : ℕ) : ℝ) - (((2 ^ ν - 1).choose m : ℕ) : ℝ) : ℝ) : ℂ)
      = ∑ j ∈ Ico 1 (2 ^ ν), (ω ^ j) ^ (2 ^ ν - s) * esum A m (ω ^ j) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast, h]
    ring
  have hreal : ((K : ℕ) : ℝ) - (((2 ^ ν - 1).choose m : ℕ) : ℝ)
      ≤ ((2 ^ ν - 1 : ℕ) : ℝ) * (2 ^ ν * 2 ^ (2 ^ ν / 2)) := by
    have := hrest
    rw [← hc, Complex.norm_real, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hfin : ((K : ℕ) : ℝ)
      ≤ (((2 ^ ν - 1).choose m + (2 ^ ν - 1) * (2 ^ ν * 2 ^ (2 ^ ν / 2)) : ℕ) : ℝ) := by
    push_cast
    push_cast at hreal
    linarith
  exact_mod_cast hfin

#print axioms cnt_range_odd
#print axioms cnt_erase_zero_le

end ArkLib.ProximityGap.Frontier.S16L29DP
