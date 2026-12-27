/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Arbitrary targets for four-monomial cross ratios on mu_64 (`quarter-monomial-mu64.md`)

Standalone Mathlib-only formalization of the algebraic, combinatorial, and subgroup lemmas from
`docs/research/proximity-gap/quarter-monomial-mu64.md`:

1. **`noncollision_cross_ratio_identity`:** over any commutative ring `R`, expanding
   `(T0 - T1)(T2 - T3) - lam (T0 - T2)(T1 - T3)` yields complementary pairing coefficients
   `(-lam, 1, lam - 1)`, and for any scaling `c0, c1, c2, c3 : R`, the complementary products
   `A = v01 * v23`, `B = v02 * v13`, `C = v03 * v12` satisfy `(A + B - C)^2 = 4 * A * B`.
2. **`mu64_noncollision_fiber_threshold`:** for `m, f1, f2, f3 : ℕ` with `m ≤ 15`,
   `f1, f2, f3 ≤ m`, and `36 + 3 * m < 2 * (f1 + f2 + f3)`, proves `13 ≤ m ∧ 38 ≤ f1 + f2 + f3`,
   and if `f3 ≤ 11` then `(m, f1, f2, f3) = (15, 15, 15, 11)`.
3. **`cyclic_four_in_arc`:** for any `N, k : ℕ` with `4 ≤ k` and any `k` cyclic step gaps
   `g : Fin k → ℕ` summing to `N`, there is an index `i : Fin k` whose three-step cyclic arc
   `g i + g (i + 1) + g (i + 2)` has length at most `3 * N / k`. Specializes to `≤ 16` at
   `(N, k) = (64, 12)`.
4. **`merge_gain_le_mul`:** for any `a, b : ℕ`, proves `min a b ≤ a * b`.
5. **`repeated_exponent_forces_both_in_subgroup`:** in any commutative group `G` with a subgroup
   `H` containing `neg1 : G`, if at least three of the four target conditions
   `C * x^j = 1 ∨ D * x^k = neg1`, `C * x^j = neg1 ∨ D * x^k = 1`, `C * x^j = D * x^k`,
   `C * D * x^(j + k) = 1` are satisfiable with `x ∈ H`, then `C ∈ H ∧ D ∈ H`.

This file does NOT formalize the finite-field kernel census of the 575 tuples / 204 spectra, the
univariate specialization/degree-drop elimination over the first named prime, or the 3,284-case
repeated-exponent phase enumeration in `scripts/probes/probe_quarter_monomial_mu64.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterMonomialMu64

/-! ### 1. Cross-ratio pairing expansion and complementary product identity -/

theorem noncollision_cross_ratio_identity {R : Type*} [CommRing R]
    (T0 T1 T2 T3 lam c0 c1 c2 c3 : R) :
    (T0 - T1) * (T2 - T3) - lam * ((T0 - T2) * (T1 - T3)) =
      (-lam) * (T0 * T1 + T2 * T3) + 1 * (T0 * T2 + T1 * T3) +
        (lam - 1) * (T0 * T3 + T1 * T2) ∧
    let v01 := c0 * c1 * (-lam)
    let v23 := c2 * c3 * (-lam)
    let v02 := c0 * c2 * 1
    let v13 := c1 * c3 * 1
    let v03 := c0 * c3 * (lam - 1)
    let v12 := c1 * c2 * (lam - 1)
    let A := v01 * v23
    let B := v02 * v13
    let C := v03 * v12
    (A + B - C) ^ 2 = 4 * A * B := by
  constructor <;> ring

/-! ### 2. Degree and fiber-size thresholds on `mu_64` -/

theorem mu64_noncollision_fiber_threshold (m f1 f2 f3 : ℕ)
    (hm : m ≤ 15) (hf1 : f1 ≤ m) (hf2 : f2 ≤ m) (hf3 : f3 ≤ m)
    (hscore : 36 + 3 * m < 2 * (f1 + f2 + f3)) :
    (13 ≤ m ∧ 38 ≤ f1 + f2 + f3) ∧
    (f3 ≤ 11 → m = 15 ∧ f1 = 15 ∧ f2 = 15 ∧ f3 = 11) := by
  omega

/-! ### 3. Cyclic four-point arc pigeonhole -/

theorem cyclic_four_in_arc {N k : ℕ} (hk : 4 ≤ k)
    (g : Fin k → ℕ) (hsum : ∑ i : Fin k, g i = N) :
    ∃ i : Fin k,
      g i + g ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ +
        g ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ ≤ 3 * N / k := by
  have hk_pos : 0 < k := by omega
  let step1 : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(i.val + 1) % k, Nat.mod_lt _ hk_pos⟩
      invFun := fun i => ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
      left_inv := fun i => Fin.ext (by
        have hi := i.isLt
        have hmod : ((i.val + 1) % k + k - 1) % k = i.val := by
          by_cases h : i.val + 1 < k
          · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
          · have heq : i.val + 1 = k := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
            omega
        exact hmod)
      right_inv := fun i => Fin.ext (by
        have hi := i.isLt
        have hmod : ((i.val + k - 1) % k + 1) % k = i.val := by
          by_cases h : i.val = 0
          · rw [h, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
              show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [show i.val + k - 1 = (i.val - 1) + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < k by omega),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
        exact hmod) }
  have hs1 : ∑ i : Fin k, g (step1 i) = N := by
    rw [Equiv.sum_comp step1 g, hsum]
  have hs2 : ∑ i : Fin k, g (step1 (step1 i)) = N := by
    rw [Equiv.sum_comp step1 (fun x => g (step1 x)), hs1]
  have htot :
      ∑ i : Fin k, (g i + g (step1 i) + g (step1 (step1 i))) = 3 * N := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hs1, hs2]
    omega
  by_contra h
  push Not at h
  have hle :
      ∑ _i : Fin k, (3 * N / k + 1) ≤
        ∑ i : Fin k, (g i + g (step1 i) + g (step1 (step1 i))) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hstep2 :
        step1 (step1 i) = ⟨(i.val + 2) % k, Nat.mod_lt _ hk_pos⟩ := by
      apply Fin.ext
      change ((i.val + 1) % k + 1) % k = (i.val + 2) % k
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hstep2]
    exact Nat.succ_le_of_lt (h i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, htot] at hle
  have hdiv : 3 * N < k * (3 * N / k + 1) := by
    have hdm := Nat.div_add_mod (3 * N) k
    have hrm := Nat.mod_lt (3 * N) hk_pos
    nlinarith
  omega

theorem cyclic_four_in_arc_mu64_12 (g : Fin 12 → ℕ) (hsum : ∑ i : Fin 12, g i = 64) :
    ∃ i : Fin 12,
      g i + g ⟨(i.val + 1) % 12, Nat.mod_lt _ (by omega)⟩ +
        g ⟨(i.val + 2) % 12, Nat.mod_lt _ (by omega)⟩ ≤ 16 := by
  simpa using cyclic_four_in_arc (N := 64) (k := 12) (by omega) g hsum

/-! ### 4. Merging-pair gain bound -/

theorem merge_gain_le_mul (a b : ℕ) : min a b ≤ a * b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · exact (min_le_right a b).trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha))

/-! ### 5. Repeated exponents force both scalars into the subgroup -/

theorem repeated_exponent_at_most_two_if_outside {G : Type*} [CommGroup G]
    (H : Subgroup G) (neg1 C D : G) (hneg : neg1 ∈ H) (j k : ℤ)
    (hout : ¬ (C ∈ H ∧ D ∈ H)) :
    let s0 := ∃ x ∈ H, C * x ^ j = 1 ∨ D * x ^ k = neg1
    let s1 := ∃ x ∈ H, C * x ^ j = neg1 ∨ D * x ^ k = 1
    let s2 := ∃ x ∈ H, C * x ^ j = D * x ^ k
    let s3 := ∃ x ∈ H, C * D * x ^ (j + k) = 1
    (¬ s0 ∧ ¬ s1) ∨ (¬ s2 ∧ ¬ s3) := by
  by_cases hC : C ∈ H
  · right
    have hD : D ∉ H := fun hd => hout ⟨hC, hd⟩
    constructor
    · rintro ⟨x, hx, heq⟩
      have hDx : D * x ^ k ∈ H := heq ▸ H.mul_mem hC (H.zpow_mem hx j)
      have : D * x ^ k * (x ^ k)⁻¹ ∈ H := H.mul_mem hDx (H.inv_mem (H.zpow_mem hx k))
      exact hD (by simpa [mul_assoc] using this)
    · rintro ⟨x, hx, heq⟩
      have hinv : (C * x ^ (j + k))⁻¹ ∈ H := H.inv_mem (H.mul_mem hC (H.zpow_mem hx (j + k)))
      have hDeq : D = (C * x ^ (j + k))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        calc
          D * (C * x ^ (j + k)) = C * D * x ^ (j + k) := by
            rw [← mul_assoc, mul_comm D C]
          _ = 1 := heq
      exact hD (hDeq ▸ hinv)
  · by_cases hD : D ∈ H
    · right
      constructor
      · rintro ⟨x, hx, heq⟩
        have hCx : C * x ^ j ∈ H := heq.symm ▸ H.mul_mem hD (H.zpow_mem hx k)
        have : C * x ^ j * (x ^ j)⁻¹ ∈ H := H.mul_mem hCx (H.inv_mem (H.zpow_mem hx j))
        exact hC (by simpa [mul_assoc] using this)
      · rintro ⟨x, hx, heq⟩
        have hinv : (D * x ^ (j + k))⁻¹ ∈ H := H.inv_mem (H.mul_mem hD (H.zpow_mem hx (j + k)))
        have hCeq : C = (D * x ^ (j + k))⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          calc
            C * (D * x ^ (j + k)) = C * D * x ^ (j + k) := by rw [← mul_assoc]
            _ = 1 := heq
        exact hC (hCeq ▸ hinv)
    · left
      constructor
      · rintro ⟨x, hx, hCx | hDx⟩
        · exact hC ((eq_inv_of_mul_eq_one_left hCx) ▸ H.inv_mem (H.zpow_mem hx j))
        · exact hD ((eq_mul_inv_of_mul_eq hDx) ▸ H.mul_mem hneg (H.inv_mem (H.zpow_mem hx k)))
      · rintro ⟨x, hx, hCx | hDx⟩
        · exact hC ((eq_mul_inv_of_mul_eq hCx) ▸ H.mul_mem hneg (H.inv_mem (H.zpow_mem hx j)))
        · exact hD ((eq_inv_of_mul_eq_one_left hDx) ▸ H.inv_mem (H.zpow_mem hx k))

theorem repeated_exponent_forces_both_in_subgroup {G : Type*} [CommGroup G]
    (H : Subgroup G) (neg1 C D : G) (hneg : neg1 ∈ H) (j k : ℤ)
    (hthree :
      let s0 := ∃ x ∈ H, C * x ^ j = 1 ∨ D * x ^ k = neg1
      let s1 := ∃ x ∈ H, C * x ^ j = neg1 ∨ D * x ^ k = 1
      let s2 := ∃ x ∈ H, C * x ^ j = D * x ^ k
      let s3 := ∃ x ∈ H, C * D * x ^ (j + k) = 1
      (s0 ∧ s1 ∧ s2) ∨ (s0 ∧ s1 ∧ s3) ∨ (s0 ∧ s2 ∧ s3) ∨ (s1 ∧ s2 ∧ s3)) :
    C ∈ H ∧ D ∈ H := by
  by_contra hout
  rcases repeated_exponent_at_most_two_if_outside H neg1 C D hneg j k hout with
    ⟨hn0, hn1⟩ | ⟨hn2, hn3⟩
  · rcases hthree with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h1, _, _⟩
    · exact hn0 h0
    · exact hn0 h0
    · exact hn0 h0
    · exact hn1 h1
  · rcases hthree with ⟨_, _, h2⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
    · exact hn2 h2
    · exact hn3 h3
    · exact hn2 h2
    · exact hn2 h2

end ArkLib.Research.ProximityGap.Frontier.QuarterMonomialMu64
