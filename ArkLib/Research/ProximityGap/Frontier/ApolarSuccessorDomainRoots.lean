/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Removing fixed domain roots at the half-rate successor (`apolar-successor-domain-roots.md`)

Standalone Mathlib-only formalization of the shortened error/dimension inequalities, the
two-scalar affine-head matching lemma, the `b <= h / 4` and `j = 1` / `2 <= j < h / 4`
five-label bounds on `n' = 4 h - c`, and the `n = 2^30` parameter checks from
`docs/research/proximity-gap/apolar-successor-domain-roots.md`:

1. **`shortened_domain_bounds`:** for `h >= 9`, `4 ∣ h`, and `0 < c < h`, putting `n = 4 h`,
   `k = 2 h`, `e = h + 1`, `n' = 4 h - c`, proves:
   - `n' - (3 h - 1 - c) = e` (so every shortened nonzero residual has `>= e` errors outside `C`),
   - `k <= n' - e` (forcing uniqueness of any exceptional codeword on `H'`),
   - `5 b <= e + b → b <= h / 4`,
   - `3 (e + 1) + 1 < 4 h - 1` (singleton case at `j = 1`),
   - `n' / 2 < 2 h` (nonsingleton count at `2 <= j < h / 4`),
   - `(4 h - 1) + 1 = n` (room for the one exceptional scalar).
2. **`affine_head_matches_rows`:** over any field `K`, if `P0 + t1 * P1 = w0 + t1 * w1` and
   `P0 + t2 * P1 = w0 + t2 * w1` with `t1 != t2`, proves `P0 = w0 ∧ P1 = w1`.
3. **`shortened_witness_residual`:** over any commutative ring `R`, verifies that after
   dividing out `G_C` and subtracting `S_0 + t * S_1`, `(P_t - (S_0 + t S_1)) * f -
   (N_0 - f S_0 + t (N_1 - f S_1)) = P_t * f - (N_0 + t N_1)` (and dividing a joint explanation
   back preserves both rows).
4. **`apolar_domain_roots_params`:** verifies `h = 2^28`, `n = 4 h = 2^30`, `k = 2 h = 2^29`,
   `e = h + 1 = 268,435,457`, `4 ∣ h`, and `9 <= h`.

This file does NOT formalize the off-domain five-label theorem itself, the Cauchy-Schwarz
squared-weight bound at `j = h / 4`, the `c = h` boundary case, or `RankReview.listAnswer`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.ApolarSuccessorDomainRoots

/-! ### 1. Shortened length, error, and five-label arithmetic bounds -/

theorem shortened_domain_bounds (h c b : ℕ)
    (hh : 9 ≤ h) (h4 : 4 ∣ h) (hc0 : 0 < c) (hch : c < h) :
    let n : ℕ := 4 * h
    let k : ℕ := 2 * h
    let e : ℕ := h + 1
    let n' : ℕ := 4 * h - c
    n' - (3 * h - 1 - c) = e ∧
    k ≤ n' - e ∧
    (5 * b ≤ e + b → b ≤ h / 4) ∧
    3 * (e + 1) + 1 < 4 * h - 1 ∧
    n' / 2 < 2 * h ∧
    (4 * h - 1) + 1 = n := by
  dsimp only
  refine ⟨by omega, by omega, ?_, by omega, by omega, by omega⟩
  intro hb
  rcases h4 with ⟨m, rfl⟩
  omega

/-! ### 2. Two distinct scalars on an affine head fix both rows on `C` -/

theorem affine_head_matches_rows {K : Type*} [Field K]
    (P0 P1 w0 w1 t1 t2 : K) (hne : t1 ≠ t2)
    (h1 : P0 + t1 * P1 = w0 + t1 * w1)
    (h2 : P0 + t2 * P1 = w0 + t2 * w1) :
    P0 = w0 ∧ P1 = w1 := by
  have hdiff : (t1 - t2) * (P1 - w1) = 0 := by linear_combination h1 - h2
  have hP1 : P1 = w1 := by
    have hsub : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
    have := (mul_eq_zero.mp hdiff).resolve_left hsub
    exact sub_eq_zero.mp this
  subst hP1
  exact ⟨by linear_combination h1, rfl⟩

/-! ### 3. Residual invariance under subtracting interpolants `S0, S1` -/

theorem shortened_witness_residual {R : Type*} [CommRing R]
    (Pt N0 N1 f S0 S1 t : R) :
    (Pt - (S0 + t * S1)) * f - ((N0 - f * S0) + t * (N1 - f * S1)) =
      Pt * f - (N0 + t * N1) := by
  ring

/-! ### 4. Exact `n = 2^30` parameters -/

theorem apolar_domain_roots_params :
    let h : ℕ := 2 ^ 28
    4 * h = 2 ^ 30 ∧
    2 * h = 2 ^ 29 ∧
    h + 1 = 268435457 ∧
    4 ∣ h ∧
    9 ≤ h := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.ApolarSuccessorDomainRoots
