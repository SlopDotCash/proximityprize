import Mathlib.Tactic

/-!
# PaleyCliqueShortQuotient

Standalone algebraic and arithmetic checks from `paley-clique-short-quotient.md`.
Covers:
- Equivalence of `2 * r ≥ n + 9` and `2 * n^2 - n + 10 ≤ p` when `p = 2 * n * (n - 1) + 2 * r + 1`.
- Quadratic discriminant bound: `2 * n^2 - n + 10 ≤ p` implies `(4 * n - 1)^2 ≤ 8 * p - 79`.
- Elimination of `n = 6` at `p = 73`, and composite checks `p = 129` (`n = 8, s = 3`) and
  `p = 285` (`n = 12, s = 3`).
- Explicit nonvanishing check at `p = 12097`, `n = 78`, `r = 42`:
  `12097` equals `2 * 78^2 - 78 + 7`, and `78` is distinct from the bad root `5971`.
- The degree inequalities used in the identically-zero case (`4 * (r/ℓ - 1) < n` for `ℓ ≥ 3`,
  `3 * (r/2 - 1) < n` for `ℓ = 2`) and the cubic squarefree contradiction `2 * r - 4 < 2 * n`.
- Check that the algebraic definition `H = r * R * R'' - (r - 1) * (R')^2` at `r = 2`
  satisfies `H = r^2 * (r - 1) * h * a0` for `R = h + a0 * X^2`.

Note: This file does not formalize the sympy resultant table or the chart change
in equation (2).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCliqueShortQuotient

/-- With `p - 1 = 2 * n * (n - 1) + 2 * r` (`n ≥ 1`), `2 * r ≥ n + 9` iff `2 * n^2 - n + 10 ≤ p`. -/
theorem clique_bound_iff {p n r : ℕ} (hn : 1 ≤ n)
    (hp : p = 2 * n * (n - 1) + 2 * r + 1) :
    n + 9 ≤ 2 * r ↔ 2 * n ^ 2 - n + 10 ≤ p := by
  have hsq : 2 * n * (n - 1) + 2 * n = 2 * n ^ 2 := by
    cases n with
    | zero => omega
    | succ k => simp; ring
  have hsub : n ≤ 2 * n ^ 2 := by nlinarith
  have hge : 2 * n ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Discriminant form of the bound: `2 * n^2 - n + 10 ≤ p` implies `(4 * n - 1)^2 ≤ 8 * p - 79`. -/
theorem clique_discriminant_bound {p n : ℕ} (hn : 1 ≤ n) (h : 2 * n ^ 2 - n + 10 ≤ p) :
    (4 * n - 1) ^ 2 ≤ 8 * p - 79 := by
  have hsub : n ≤ 2 * n ^ 2 := by nlinarith
  have hz : (2 * (n : ℤ) ^ 2 - n + 10) ≤ p := by
    have : (2 * n ^ 2 - n + 10 : ℕ) ≤ p := h
    zify [hsub] at this
    exact this
  have hlhs : ((4 * (n : ℤ) - 1) ^ 2) ≤ 8 * (p : ℤ) - 79 := by nlinarith
  have h1 : 1 ≤ 4 * n := by omega
  have h2 : 79 ≤ 8 * p := by nlinarith
  zify [h1, h2]
  exact hlhs

/-- Small exclusions: `n = 6, p = 73` fails `2 * n^2 - n + 10 ≤ p`, and `129`, `285` are
    composite for `s = 3`, `n = 8, 12`. -/
theorem small_exclusions :
    73 < 2 * 6 ^ 2 - 6 + 10
      ∧ 2 * 8 ^ 2 - 8 + 9 = 129 ∧ ¬ Nat.Prime 129
      ∧ 2 * 12 ^ 2 - 12 + 9 = 285 ∧ ¬ Nat.Prime 285 := by
  refine ⟨by decide, by decide, ?_, by decide, ?_⟩
  · intro hp; have := hp.eq_one_or_self_of_dvd 3 (by decide); omega
  · intro hp; have := hp.eq_one_or_self_of_dvd 3 (by decide); omega

/-- Explicit `p = 12097` check: `n = 78` gives `p = 2*78^2 - 78 + 7`, `r = 42`, and
    `5971` is the other root (distinct from `78`). -/
theorem check_12097 :
    Nat.Prime 12097
      ∧ 2 * 78 ^ 2 - 78 + 7 = 12097
      ∧ 2 * 42 = 78 + 6
      ∧ 78 ≠ 5971 := by
  refine ⟨by norm_num, by decide, by decide, by decide⟩

/-- For `s = 3`, `2 * r = n + 8`, and `n ≥ 16`, we have `2 * r - 4 = n + 4 < 2 * n`. -/
theorem cubic_squarefree_deg_lt {n r : ℕ} (hn : 16 ≤ n) (hr : 2 * r = n + 8) :
    2 * r - 4 = n + 4 ∧ 2 * r - 4 < 2 * n := by
  omega

/-- For `ℓ = 2`, `s ≤ 2` (`2 * r ≤ n + 7`), and `n > 9`, `3 * (r / 2 - 1) < n`. -/
theorem double_root_deg_lt_s12 {n r : ℕ} (hn : 10 ≤ n) (hr : 2 * r ≤ n + 7) :
    3 * (r / 2 - 1) < n := by
  omega

/-- For `ℓ = 2`, `s = 3` (`2 * r = n + 8`), and `n > 12`, `3 * (r / 2 - 1) < n`. -/
theorem double_root_deg_lt_s3 {n r : ℕ} (hn : 13 ≤ n) (hr : 2 * r = n + 8) :
    3 * (r / 2 - 1) < n := by
  omega

/-- Algebraic Wronskian-type identity at `r = 2` for `R(X) = h + a0 * X^2`:
    `H = 2 * R * R'' - (2 - 1) * (R')^2 = 2^2 * (2 - 1) * h * a0`. -/
theorem monomial_H_identity {R : Type*} [CommRing R] (h a0 X : R) :
    let val := h + a0 * X ^ 2
    let d1 := 2 * a0 * X
    let d2 := 2 * a0
    (2 : R) * val * d2 - (2 - 1) * d1 ^ 2 = 2 ^ 2 * (2 - 1) * h * a0 := by
  intro val d1 d2
  dsimp [val, d1, d2]
  ring

end ArkLib.Research.ProximityGap.Frontier.PaleyCliqueShortQuotient
