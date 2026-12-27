/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Four arbitrary polynomial heads at the second-prime budget (`four-arbitrary-head-cap.md`)

Standalone Mathlib-only formalization of the core-multiplicity inequalities, per-head label
capacity bounds, the four-head core lower bound, and both production endpoint rows from
`docs/research/proximity-gap/four-arbitrary-head-cap.md`:

1. **`noncollinear_triple_multiplicity`:** for a site lying in `j ≤ 4` of the four cores,
   summing `max 0 (c - 1)` over the `4` triples (where a site in `j` cores lies in `C(j, 3)`
   size-3 triples, `C(j, 2) * C(4 - j, 1)` size-2 triples, etc.) yields `0, 0, 2, 5, 8` for
   `j = 0, 1, 2, 3, 4`, which satisfies `2 * (j : ℤ) - 2 ≤ tripleSum j` (and `0 ≤ tripleSum j`).
2. **`collinear_union_pair_bound`:** for every `j : ℕ`, proves
   `2 * (j : ℤ) - 3 ≤ ((j * (j - 1) / 2 : ℕ) : ℤ)` (so summing over all covered sites gives
   `2 * I - 3 * U ≤ 6 * d`, i.e. `3 * U ≥ 2 * I - 6 * d`).
3. **`head_label_capacity_bound`:** for `n e c L : ℕ` with `e ≤ n`, `t = n - e`, and
   `L * max 1 (t - c) ≤ n - c`:
   - `L ≤ e + 1`,
   - if `c ≤ t - 2`, then `L ≤ 1 + e / 2`.
4. **`four_head_production_endpoints`:** verifies both table rows at `n = 2 ^ 30`:
   - Rate `1/8` (`d = n / 8 - 1`, `e = 671088639`): `3 * e + 4 ≤ 2 * n`,
     `L0 = 2 * n + 1 - 3 * (e + 1) = 134217729`, `e / (L0 - 1) = 4`,
     and `(3 * (t - 1) + t - 4) - (n + 4 * d) = 1` (contradicts `I ≤ n + 4 * d`).
   - Rate `1/4` (`d = n / 4 - 1`, `e = 536870911`): `4 * (e + 1) ≤ 2 * n`,
     `L0 = 536870913`, `e / (L0 - 1) = 0`,
     and `(3 * (t - 1) + t) - (n + 4 * d) = 5`.
5. **`four_head_core_lower_bound`:** for `n e L0 c0 c1 c2 c3 : ℕ` with `e ≤ n`, `2 ≤ L0`,
   `c0, c1, c2 ≥ n - e - 1`, `L0 * max 1 (n - e - c3) ≤ n - c3`, and `c3 ≤ n`, proves
   `3 * (n - e - 1) + (n - e) - e / (L0 - 1) ≤ c0 + c1 + c2 + c3`.

This file does NOT formalize the triple-determinant vanishing proof over the function field, the
collinear primitive-vector decomposition, the fresh-site assignment constructing disjoint fresh
sets, or `scripts/probes/probe_many_head_seam_attack.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.FourArbitraryHeadCap

/-! ### 1. Core multiplicity inequalities -/

def tripleContribution (j : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 5
  | _ => 8

theorem noncollinear_triple_multiplicity (j : ℕ) (hj : j ≤ 4) :
    2 * (j : ℤ) - 2 ≤ (tripleContribution j : ℤ) ∧
    (j = 2 → tripleContribution j = 2) ∧
    (j = 3 → tripleContribution j = 5) ∧
    (j = 4 → tripleContribution j = 8) := by
  interval_cases j <;> decide

theorem collinear_union_pair_bound (j : ℕ) :
    2 * (j : ℤ) - 3 ≤ ((j * (j - 1) / 2 : ℕ) : ℤ) := by
  by_cases hj : j ≤ 4
  · interval_cases j <;> decide
  · have h5 : 5 ≤ j := by omega
    have hmul : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
      have hev : Even (j * (j - 1)) := by
        rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · refine ⟨k * (2 * k - 1), ?_⟩
          cases k with
          | zero => simp
          | succ k => ring_nf
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      rcases hev with ⟨m, hm⟩
      omega
    have hsq : 4 * j ≤ j * (j - 1) + 6 := by
      have hj1 : j - 1 + 1 = j := by omega
      nlinarith
    omega

/-! ### 2. Per-head label capacity bounds -/

theorem head_label_capacity_bound (n e c L : ℕ) (he : e ≤ n) (hc : c ≤ n)
    (hcap : L * max 1 (n - e - c) ≤ n - c) :
    L ≤ e + 1 ∧ (c + 2 ≤ n - e → L ≤ 1 + e / 2) := by
  constructor
  · by_cases hct : c ≤ n - e
    · have h1 : L * max 1 (n - e - c) = L * max 1 (n - e - c) := rfl
      by_cases hzero : n - e - c = 0
      · have : max 1 (n - e - c) = 1 := by omega
        rw [this, mul_one] at hcap; omega
      · have hpos : 1 ≤ n - e - c := by omega
        have : max 1 (n - e - c) = n - e - c := by omega
        rw [this] at hcap
        have : n - c = (n - e - c) + e := by omega
        by_contra hgt
        have hL : e + 2 ≤ L := by omega
        nlinarith
    · have : max 1 (n - e - c) = 1 := by omega
      rw [this, mul_one] at hcap; omega
  · intro h2
    have hm : max 1 (n - e - c) = n - e - c := by omega
    rw [hm] at hcap
    have hge2 : 2 ≤ n - e - c := by omega
    have hnc : n - c = (n - e - c) + e := by omega
    by_contra hgt
    have hL : e / 2 + 2 ≤ L := by omega
    have hdiv : e ≤ 2 * (e / 2) + 1 := by omega
    nlinarith

/-! ### 3. Four-head core lower bound and production endpoint rows -/

theorem four_head_core_lower_bound (n e L0 c0 c1 c2 c3 : ℕ)
    (he : e ≤ n) (hL0 : 2 ≤ L0)
    (h0 : n - e - 1 ≤ c0) (h1 : n - e - 1 ≤ c1) (h2 : n - e - 1 ≤ c2)
    (h3 : L0 * max 1 (n - e - c3) ≤ n - c3) (hc3 : c3 ≤ n) :
    3 * (n - e - 1) + (n - e) - e / (L0 - 1) ≤ c0 + c1 + c2 + c3 := by
  have hc3_lb : n - e - e / (L0 - 1) ≤ c3 := by
    by_cases hct : n - e ≤ c3
    · exact le_trans (Nat.sub_le _ _) hct
    · set x : ℕ := n - e - c3
      have hx1 : 1 ≤ x := by omega
      have hm : max 1 (n - e - c3) = x := by omega
      rw [hm] at h3
      have hnc : n - c3 = x + e := by omega
      have hmul : (L0 - 1) * x ≤ e := by
        have hLx : L0 * x = (L0 - 1) * x + x := by
          have : L0 = (L0 - 1) + 1 := by omega
          conv_lhs => rw [this]
          ring
        omega
      have hle : x ≤ e / (L0 - 1) := by
        exact (Nat.le_div_iff_mul_le (by omega : 0 < L0 - 1)).mpr (by rw [mul_comm]; exact hmul)
      omega
  omega

theorem four_head_production_endpoints :
    let n : ℕ := 2 ^ 30
    (let d8 : ℕ := n / 8 - 1; let e8 : ℕ := 671088639; let t8 : ℕ := n - e8
      let L08 : ℕ := 2 * n + 1 - 3 * (e8 + 1)
      3 * e8 + 4 ≤ 2 * n ∧ L08 = 134217729 ∧ e8 / (L08 - 1) = 4 ∧
      (3 * (t8 - 1) + t8 - 4) = n + 4 * d8 + 1) ∧
    (let d4 : ℕ := n / 4 - 1; let e4 : ℕ := 536870911; let t4 : ℕ := n - e4
      let L04 : ℕ := 2 * n + 1 - 3 * (e4 + 1)
      4 * (e4 + 1) ≤ 2 * n ∧ L04 = 536870913 ∧ e4 / (L04 - 1) = 0 ∧
      (3 * (t4 - 1) + t4) = n + 4 * d4 + 5) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.FourArbitraryHeadCap
