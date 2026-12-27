import Mathlib.Tactic

/-!
# DyadicFullFiberDegreeSpectrum

Standalone algebraic and counting identities from `dyadic-full-fiber-degree-spectrum.md`.
Covers:
- The quartic coefficient ratio `q_{jk} = (t_j - t_k) / (t_j⁻¹ - t_k⁻¹) = -t_j * t_k`
  for distinct nonzero `t_j, t_k`, and `t / t⁻¹ = t^2` when one label is zero.
- Degree-five distinctness of root products `P_i` in a nontrivial linear dependence.
- Degree-ten second divided differences of `u^2` (equal to `1`) and `u⁻¹` (equal to `T`).
- Degree-ten obstruction identity `E_2 - (1 + λ + λ⁻¹) * T = λ * (A^2 + A*B + B^2)`.
- Impossibility of `x^2 + x + 1 = 0` inside any dyadic root-of-unity group (`x^(2^k) = 1`)
  in characteristic not equal to `3`.
- Attainment grid-size inequalities for `d = 2^a` and `d = 3 * 2^a`.

Note: This file does not formalize the 70,216-parametrization degree-5 search or
the full three-fiber dichotomy theorem.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.DyadicFullFiberDegreeSpectrum

/-- Quartic ratio identity when both odd-pair labels are nonzero. -/
theorem qjk_both_nonzero {K : Type*} [Field K] {tj tk : K}
    (hj : tj ≠ 0) (hk : tk ≠ 0) (hjk : tj ≠ tk) :
    (tj - tk) / (tj⁻¹ - tk⁻¹) = -(tj * tk) := by
  have hd : tj⁻¹ - tk⁻¹ ≠ 0 := by
    intro h
    exact hjk (inv_injective (sub_eq_zero.mp h))
  field_simp [hj, hk, hd]
  ring

/-- Quartic ratio identity when only one odd-pair label is nonzero. -/
theorem qjk_one_nonzero {K : Type*} [Field K] {t : K} (ht : t ≠ 0) :
    t / t⁻¹ = t ^ 2 := by
  field_simp [ht]

/-- In a linear dependence of three monic locators with nonzero third coefficient,
    equality of the first two constant terms forces all three to be equal. -/
theorem locator_products_distinct {K : Type*} [Field K]
    {c1 c2 c3 P1 P2 P3 : K}
    (hc3 : c3 ≠ 0)
    (hsum : c1 + c2 + c3 = 0)
    (hprod : c1 * P1 + c2 * P2 + c3 * P3 = 0)
    (heq : P1 = P2) :
    P2 = P3 := by
  subst heq
  have h : c3 * (P3 - P1) = 0 := by
    linear_combination hprod - P1 * hsum
  rcases mul_eq_zero.mp h with h3 | hp
  · exact absurd h3 hc3
  · exact (sub_eq_zero.mp hp).symm

/-- Second divided difference of `u ↦ u^2` at three distinct points equals `1`. -/
theorem second_div_diff_sq {K : Type*} [Field K] {u1 u2 u3 : K}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    (u1 ^ 2 - u2 ^ 2) / ((u1 - u2) * (u1 - u3))
      - (u2 ^ 2 - u3 ^ 2) / ((u2 - u3) * (u1 - u3)) = 1 := by
  have d12 : u1 - u2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : u1 - u3 ≠ 0 := sub_ne_zero.mpr h13
  have d23 : u2 - u3 ≠ 0 := sub_ne_zero.mpr h23
  field_simp [d12, d13, d23]
  ring

/-- Second divided difference of `u ↦ u⁻¹` at three distinct nonzero points equals
    `(u1 * u2 * u3)⁻¹`. -/
theorem second_div_diff_inv {K : Type*} [Field K] {u1 u2 u3 : K}
    (h1 : u1 ≠ 0) (h2 : u2 ≠ 0) (h3 : u3 ≠ 0)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    (u1⁻¹ - u2⁻¹) / ((u1 - u2) * (u1 - u3))
      - (u2⁻¹ - u3⁻¹) / ((u2 - u3) * (u1 - u3)) = (u1 * u2 * u3)⁻¹ := by
  have d12 : u1 - u2 ≠ 0 := sub_ne_zero.mpr h12
  have d13 : u1 - u3 ≠ 0 := sub_ne_zero.mpr h13
  have d23 : u2 - u3 ≠ 0 := sub_ne_zero.mpr h23
  field_simp [h1, h2, h3, d12, d13, d23]
  ring

/-- Degree-ten second-coefficient identity: with `T = λ * A * B`,
    `E_2(A, B, λ*A, λ*B) - (1 + λ + λ⁻¹) * T = λ * (A^2 + A*B + B^2)`. -/
theorem degree_ten_e2_identity {K : Type*} [Field K] {A B lam : K} (hlam : lam ≠ 0) :
    let E2 := A * B + A * (lam * A) + A * (lam * B)
      + B * (lam * A) + B * (lam * B) + (lam * A) * (lam * B)
    let T := lam * A * B
    E2 - (1 + lam + lam⁻¹) * T = lam * (A ^ 2 + A * B + B ^ 2) := by
  intro E2 T
  dsimp [E2, T]
  field_simp [hlam]
  ring

/-- No element of a dyadic root-of-unity group satisfies `x^2 + x + 1 = 0` when `char K ≠ 3`. -/
theorem no_prim_cube_root_in_dyadic {K : Type*} [Field K] {x : K} {k : ℕ}
    (hchar : (3 : K) ≠ 0) (hdyad : x ^ (2 ^ k) = 1) (hcube : x ^ 2 + x + 1 = 0) :
    False := by
  have h3 : x ^ 3 = 1 := by
    have : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
    rw [hcube, mul_zero] at this
    exact sub_eq_zero.mp this
  have hpow : ∀ n : ℕ, x ^ (2 ^ n) = x ∨ x ^ (2 ^ n) = x ^ 2 := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [pow_succ, pow_mul]
      rcases ih with h | h
      · right; rw [h]
      · left
        rw [h]
        calc (x ^ 2) ^ 2 = x ^ 3 * x := by ring
          _ = x := by rw [h3, one_mul]
  rcases hpow k with h1 | h2
  · rw [hdyad] at h1
    have h3z : (3 : K) = 0 := by
      rw [← h1] at hcube
      linear_combination hcube
    exact hchar h3z
  · rw [hdyad] at h2
    have hx : x = 1 := by
      calc x = x ^ 3 * x := by rw [h3, one_mul]
        _ = (x ^ 2) ^ 2 := by ring
        _ = 1 := by rw [← h2]; norm_num
    have h3z : (3 : K) = 0 := by
      rw [hx] at hcube
      linear_combination hcube
    exact hchar h3z

/-- Attainment grid bound for `d = 2^a`: `3 * 2^a ≤ 2^b` implies `4 * 2^a ≤ 2^b`. -/
theorem attainment_pow2_grid {a b : ℕ} (h : 3 * 2 ^ a ≤ 2 ^ b) :
    4 * 2 ^ a ≤ 2 ^ b := by
  have hab : a < b := by
    by_contra hc
    have hba : b ≤ a := Nat.le_of_not_lt hc
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hba
    have hpos : 0 < 2 ^ a := by positivity
    omega
  have hab2 : a + 2 ≤ b := by
    by_contra hc
    have hba : b = a + 1 := by omega
    subst hba
    have hpow : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have hpos : 0 < 2 ^ a := by positivity
    omega
  calc 4 * 2 ^ a = 2 ^ (a + 2) := by ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab2

/-- Attainment grid bound for `d = 3 * 2^a`: `9 * 2^a ≤ 2^b` implies `16 * 2^a ≤ 2^b`. -/
theorem attainment_three_pow2_grid {a b : ℕ} (h : 9 * 2 ^ a ≤ 2 ^ b) :
    16 * 2 ^ a ≤ 2 ^ b := by
  have hpos : 0 < 2 ^ a := by positivity
  have hab4 : a + 4 ≤ b := by
    by_contra hc
    have hba : b ≤ a + 3 := by omega
    have hle : 2 ^ b ≤ 2 ^ (a + 3) := Nat.pow_le_pow_right (by decide) hba
    have heq : 2 ^ (a + 3) = 8 * 2 ^ a := by ring
    omega
  calc 16 * 2 ^ a = 2 ^ (a + 4) := by ring
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hab4

end ArkLib.Research.ProximityGap.Frontier.DyadicFullFiberDegreeSpectrum
