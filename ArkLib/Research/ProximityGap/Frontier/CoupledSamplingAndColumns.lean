/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.NonfullFamily

/-!
# Sampling, exchange-charge column bounds, and cut-slack accounting

Stacked on `NonfullFamily.lean` (PR R, `#5240`). Formalizes the remaining analytic
and combinatorial lemmas of `docs/research/proximity-gap/coupled-half-fibres.md`:

1. **Sampling without median loss (`cube_slice_convex_decomp`, `card_le_of_expected_excess`):**
   every vector `p : ι → ℚ` with `0 ≤ p i ≤ 1` and `∑ i, p i = N` is a convex combination
   (over `ℚ`) of indicator vectors of `N`-element subsets, so if every message has hit
   weight at least `S - 125` (`N ≤ S`), any uniform upper bound on
   `∑_m max 0 (x_m(T) - (N - 125) + 1)` over `|T| = N` bounds `|M|`.
2. **Exact column counts and overlaps (`nearCols_card_eq_columns`,
   `common_nearCols_card_eq_mul`):** for `H₁, H₂ ⊆ U` with `|H₁| = x`, `|H₂| = y`,
   `3 ≤ a`, `a ≤ x`, `a ≤ y`, and `|H₁ ∩ H₂| = a - 3`, the family
   `nearCols U a H = {C ⊆ U | |C| = a - 1 ∧ a - 2 ≤ |C ∩ H|}` has exact size
   `NonfullFamily.columns |U| a x` and overlap `(x - a + 3) * (y - a + 3)`.
3. **Exchange-charge reduction and Cauchy–Schwarz (`exchange_sum_uv_le`,
   `sum_excess_le_fullExactQ`):** proves that
   `∑ C(u, 3) * C(v, 3) / (v - 2) ≤ 4 * C(x, a) * C(N - x, 2)` (for `3 ≤ a ≤ x`) implies
   `∑ u * v ≤ 36 * C(N - x, 2) * C(x, a - 2) / C(a, 2)`, hence (via
   `NonfullFamily.columns_pair_bound`) `∑ m_C^2 ≤ (1 + 36 * C(N - a, 2) / w) * ∑ m_C`,
   and by Cauchy–Schwarz bounds the total positive excess by `NonfullFamily.fullExactQ`.
4. **Recursion with slack (`active_hit_step_bound`, `coupled_cut_slack_bounds`):**
   active-hit averaging into `((127 + i - d) * C₀ + 2 * d * max C₀ C₁) / (i + 2 + d)`
   and rank-loss accounting `0 ≤ s' ≤ s ∧ |d' - (d - b)| ≤ s - s'`.

Note: Complements PRs R/S/T/U by formalizing the analytic reductions behind `fullExactQ`
and the `coupled(i, s, d)` recurrence. Connecting the BLS exchange triple computation
(`≤ 8` / `≤ 252`), the `m = 2` exceptional line, and `RankReview.listAnswer` remains open.
-/

set_option autoImplicit false

namespace ProximityGap.CoupledSamplingAndColumns

open Finset ProximityGap.NonfullFamily
open scoped BigOperators

section Sampling

/-- A convex combination of `N`-subset indicators representing `p : ι → ℚ`. -/
structure SubsetDist {ι : Type*} [DecidableEq ι] [Fintype ι] (N : ℕ) (p : ι → ℚ) where
  w : Finset ι → ℚ
  nonneg : ∀ T ∈ Finset.univ.powersetCard N, 0 ≤ w T
  sum_one : ∑ T ∈ Finset.univ.powersetCard N, w T = 1
  marginal : ∀ i : ι,
    ∑ T ∈ (Finset.univ.powersetCard N).filter (fun T => i ∈ T), w T = p i

private lemma exists_two_frac {ι : Type*} [Fintype ι]
    {N : ℕ} {p : ι → ℚ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (hsum : ∑ i : ι, p i = (N : ℚ))
    {a : ι} (ha0 : 0 < p a) (ha1 : p a < 1) :
    ∃ b : ι, b ≠ a ∧ 0 < p b ∧ p b < 1 := by
  classical
  by_contra hnone
  push Not at hnone
  have hint : ∀ i, i ≠ a → p i = 0 ∨ p i = 1 := by
    intro i hi
    by_cases hp : p i = 0
    · exact Or.inl hp
    · right
      have hpos : 0 < p i := lt_of_le_of_ne (h0 i) (Ne.symm hp)
      exact le_antisymm (h1 i) (hnone i hi hpos)
  set S : Finset ι := (Finset.univ.erase a).filter (fun i => p i = 1)
  have hrest : ∑ i ∈ Finset.univ.erase a, p i = (S.card : ℚ) := by
    rw [show S = (Finset.univ.erase a).filter (fun i => p i = 1) from rfl]
    calc ∑ i ∈ Finset.univ.erase a, p i
        = ∑ i ∈ Finset.univ.erase a, if p i = 1 then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := (Finset.mem_erase.mp hi).1
          rcases hint i hne with hz | ho
          · simp [hz]
          · simp [ho]
      _ = ((Finset.univ.erase a).filter (fun i => p i = 1)).card := by simp
  have hsplit : p a + (S.card : ℚ) = (N : ℚ) := by
    have := Finset.add_sum_erase Finset.univ p (Finset.mem_univ a)
    linarith
  have hnat : (S.card : ℚ) < (N : ℚ) ∧ (N : ℚ) < (S.card : ℚ) + 1 := by
    constructor <;> linarith
  have hnat' : S.card < N ∧ N < S.card + 1 := by exact_mod_cast hnat
  omega

/-- Every vector in the cube slice `{p ∈ [0, 1]^ι : ∑ p_i = N}` is a `ℚ`-convex
combination of indicator vectors of `N`-element subsets. -/
theorem cube_slice_convex_decomp {ι : Type*} [DecidableEq ι] [Fintype ι]
    (N : ℕ) : ∀ (k : ℕ) (p : ι → ℚ),
      (Finset.univ.filter fun i => 0 < p i ∧ p i < 1).card ≤ k →
      (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1) → (∑ i : ι, p i = (N : ℚ)) →
      Nonempty (SubsetDist N p) := by
  intro k
  induction k with
  | zero =>
    intro p hk h0 h1 hsum
    have hno : ∀ i, p i = 0 ∨ p i = 1 := by
      intro i
      have hcard0 : (Finset.univ.filter fun j => 0 < p j ∧ p j < 1).card = 0 := by omega
      have hnot : i ∉ Finset.univ.filter fun j => 0 < p j ∧ p j < 1 := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
      by_cases hz : p i = 0
      · exact Or.inl hz
      · right; exact le_antisymm (h1 i) (hnot (lt_of_le_of_ne (h0 i) (Ne.symm hz)))
    set T0 : Finset ι := Finset.univ.filter fun i => p i = 1
    have hTcard : T0.card = N := by
      have hsumT : ∑ i : ι, p i = (T0.card : ℚ) := by
        calc ∑ i : ι, p i = ∑ i : ι, if p i = 1 then (1 : ℚ) else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rcases hno i with hz | ho
              · simp [hz]
              · simp [ho]
          _ = (T0.card : ℚ) := by simp [T0]
      exact_mod_cast hsumT.symm.trans hsum
    have hmem0 : T0 ∈ Finset.univ.powersetCard N :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩
    refine ⟨⟨fun T => if T = T0 then 1 else 0, ?_, ?_, ?_⟩⟩
    · intro T _; split_ifs <;> norm_num
    · simp [Finset.sum_ite_eq', hmem0]
    · intro i
      simp only [Finset.sum_ite_eq', Finset.mem_filter, hmem0, true_and]
      rcases hno i with hz | ho
      · simp [T0, hz]
      · simp [T0, ho]
  | succ k' ih =>
    intro p hk h0 h1 hsum
    set Fset := Finset.univ.filter fun i => 0 < p i ∧ p i < 1
    by_cases hFempty : Fset.card = 0
    · exact ih p (by dsimp only [Fset] at hFempty; omega) h0 h1 hsum
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hFempty)
      simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨b, hba, hb0, hb1⟩ := exists_two_frac h0 h1 hsum ha.1 ha.2
      set e1 : ℚ := min (p a) (1 - p b)
      set e2 : ℚ := min (1 - p a) (p b)
      have he1 : 0 < e1 := lt_min ha.1 (sub_pos.mpr hb1)
      have he2 : 0 < e2 := lt_min (sub_pos.mpr ha.2) hb0
      set p1 : ι → ℚ := fun i =>
        if i = a then p a - e1 else if i = b then p b + e1 else p i
      set p2 : ι → ℚ := fun i =>
        if i = a then p a + e2 else if i = b then p b - e2 else p i
      have hp1_0 : ∀ i, 0 ≤ p1 i := by
        intro i; dsimp only [p1]; split_ifs with hia hib
        · have : e1 ≤ p a := min_le_left _ _; linarith
        · linarith
        · exact h0 i
      have hp1_1 : ∀ i, p1 i ≤ 1 := by
        intro i; dsimp only [p1]; split_ifs with hia hib
        · linarith
        · have : e1 ≤ 1 - p b := min_le_right _ _; linarith
        · exact h1 i
      have hp2_0 : ∀ i, 0 ≤ p2 i := by
        intro i; dsimp only [p2]; split_ifs with hia hib
        · linarith
        · have : e2 ≤ p b := min_le_right _ _; linarith
        · exact h0 i
      have hp2_1 : ∀ i, p2 i ≤ 1 := by
        intro i; dsimp only [p2]; split_ifs with hia hib
        · have : e2 ≤ 1 - p a := min_le_left _ _; linarith
        · linarith
        · exact h1 i
      have hp1_sum : ∑ i : ι, p1 i = (N : ℚ) := by
        have hdiff : ∑ i : ι, (p1 i - p i) = 0 := by
          have : ∀ i : ι, p1 i - p i =
              (if i = a then -e1 else 0) + (if i = b then e1 else 0) := by
            intro i; dsimp only [p1]
            by_cases hia : i = a
            · subst hia; simp [hba.symm]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp [this, Finset.sum_add_distrib]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hp2_sum : ∑ i : ι, p2 i = (N : ℚ) := by
        have hdiff : ∑ i : ι, (p2 i - p i) = 0 := by
          have : ∀ i : ι, p2 i - p i =
              (if i = a then e2 else 0) + (if i = b then -e2 else 0) := by
            intro i; dsimp only [p2]
            by_cases hia : i = a
            · subst hia; simp [hba.symm]
            · by_cases hib : i = b
              · subst hib; simp [hia]
              · simp [hia, hib]
          simp [this, Finset.sum_add_distrib]
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hsub1 : (Finset.univ.filter fun i => 0 < p1 i ∧ p1 i < 1) ⊂ Fset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, ?_⟩
        · simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hia : i = a
          · subst hia; exact ha
          · by_cases hib : i = b
            · subst hib; exact ⟨hb0, hb1⟩
            · simpa [p1, hia, hib] using hi
        · intro heq
          rcases min_cases (p a) (1 - p b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have he1_eq : e1 = p a := hmin
            have hnot : a ∉ Finset.univ.filter fun i => 0 < p1 i ∧ p1 i < 1 := by
              simp [p1, he1_eq]
            rw [heq] at hnot; exact hnot (by simp [Fset, ha])
          · have he1_eq : e1 = 1 - p b := hmin
            have hnot : b ∉ Finset.univ.filter fun i => 0 < p1 i ∧ p1 i < 1 := by
              simp [p1, hba, he1_eq]
            rw [heq] at hnot; exact hnot (by simp [Fset, hb0, hb1])
      have hsub2 : (Finset.univ.filter fun i => 0 < p2 i ∧ p2 i < 1) ⊂ Fset := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun i hi => ?_, ?_⟩
        · simp only [Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hia : i = a
          · subst hia; exact ha
          · by_cases hib : i = b
            · subst hib; exact ⟨hb0, hb1⟩
            · simpa [p2, hia, hib] using hi
        · intro heq
          rcases min_cases (1 - p a) (p b) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · have he2_eq : e2 = 1 - p a := hmin
            have hnot : a ∉ Finset.univ.filter fun i => 0 < p2 i ∧ p2 i < 1 := by
              simp [p2, he2_eq]
            rw [heq] at hnot; exact hnot (by simp [Fset, ha])
          · have he2_eq : e2 = p b := hmin
            have hnot : b ∉ Finset.univ.filter fun i => 0 < p2 i ∧ p2 i < 1 := by
              simp [p2, hba, he2_eq]
            rw [heq] at hnot; exact hnot (by simp [Fset, hb0, hb1])
      have hc1 : (Finset.univ.filter fun i => 0 < p1 i ∧ p1 i < 1).card ≤ k' := by
        have := Finset.card_lt_card hsub1; omega
      have hc2 : (Finset.univ.filter fun i => 0 < p2 i ∧ p2 i < 1).card ≤ k' := by
        have := Finset.card_lt_card hsub2; omega
      obtain ⟨d1⟩ := ih p1 hc1 hp1_0 hp1_1 hp1_sum
      obtain ⟨d2⟩ := ih p2 hc2 hp2_0 hp2_1 hp2_sum
      set s := e1 + e2
      have hs : 0 < s := by linarith
      set α : ℚ := e2 / s
      set β : ℚ := e1 / s
      have hα : 0 ≤ α := div_nonneg he2.le hs.le
      have hβ : 0 ≤ β := div_nonneg he1.le hs.le
      have hαβ : α + β = 1 := by
        dsimp only [α, β, s]; field_simp [hs.ne']; ring
      refine ⟨⟨fun T => α * d1.w T + β * d2.w T, ?_, ?_, ?_⟩⟩
      · intro T hT; exact add_nonneg (mul_nonneg hα (d1.nonneg T hT))
          (mul_nonneg hβ (d2.nonneg T hT))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, d1.sum_one, d2.sum_one]
        linarith
      · intro i
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          d1.marginal i, d2.marginal i]
        dsimp only [p1, p2, α, β, s]
        split_ifs with hia hib
        · subst hia; field_simp [hs.ne']; ring
        · subst hib; field_simp [hs.ne']; ring
        · field_simp [hs.ne']; ring

/-- Sampling without median loss: if `0 < S`, `N ≤ S`, `∀ i, 0 ≤ w i ≤ 1`, `∑ w i = S`,
and every `m ∈ M` has hit weight `∑_i h m i ≥ S - 125` (`0 ≤ h m i ≤ w i`), then any
uniform upper bound `B` on `∑_{m ∈ M} max 0 (∑_{i ∈ T} h m i / w i - (N - 125) + 1)`
over `|T| = N` bounds `M.card`. -/
theorem card_le_of_expected_excess {ι μ : Type*} [Fintype ι]
    (M : Finset μ) (N : ℕ) (S : ℚ) (w : ι → ℚ)
    (hit : μ → ι → ℚ) (B : ℚ)
    (hS : 0 < S) (hNS : (N : ℚ) ≤ S)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∀ i, w i ≤ 1) (hwS : ∑ i : ι, w i = S)
    (hhit : ∀ m ∈ M, ∑ i : ι, hit m i ≥ S - 125)
    (hbnd : ∀ T ∈ Finset.univ.powersetCard N,
      ∑ m ∈ M, max 0 ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1) ≤ B)
    (hhit_zero : ∀ m ∈ M, ∀ i, w i = 0 → hit m i = 0) :
    (M.card : ℚ) ≤ B := by
  classical
  set p : ι → ℚ := fun i => (N : ℚ) * w i / S
  have hp0 : ∀ i, 0 ≤ p i := fun i => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw0 i)) hS.le
  have hp1 : ∀ i, p i ≤ 1 := fun i => by
    dsimp only [p]; rw [div_le_iff₀ hS]
    calc (N : ℚ) * w i ≤ S * w i := mul_le_mul_of_nonneg_right hNS (hw0 i)
      _ ≤ S * 1 := mul_le_mul_of_nonneg_left (hw1 i) hS.le
      _ = 1 * S := by ring
  have hpsum : ∑ i : ι, p i = (N : ℚ) := by
    dsimp only [p]; simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hwS]; field_simp [hS.ne']
  obtain ⟨D⟩ := cube_slice_convex_decomp N (Fintype.card ι) p
    (Finset.card_le_univ _) hp0 hp1 hpsum
  have hexp_m : ∀ m ∈ M,
      ∑ T ∈ Finset.univ.powersetCard N, D.w T * (∑ i ∈ T, hit m i / w i) ≥ (N : ℚ) - 125 := by
    intro m hm
    have hswap : ∑ T ∈ Finset.univ.powersetCard N, D.w T * (∑ i ∈ T, hit m i / w i) =
        ∑ i : ι, (hit m i / w i) *
          (∑ T ∈ (Finset.univ.powersetCard N).filter (fun T => i ∈ T), D.w T) := by
      calc ∑ T ∈ Finset.univ.powersetCard N, D.w T * (∑ i ∈ T, hit m i / w i)
          = ∑ T ∈ Finset.univ.powersetCard N,
              ∑ i : ι, if i ∈ T then D.w T * (hit m i / w i) else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ i : ι, ∑ T ∈ Finset.univ.powersetCard N,
              if i ∈ T then D.w T * (hit m i / w i) else 0 := Finset.sum_comm
        _ = ∑ i : ι, (hit m i / w i) *
              (∑ T ∈ (Finset.univ.powersetCard N).filter (fun T => i ∈ T), D.w T) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => mul_comm _ _
    rw [hswap]
    have hterm : ∀ i : ι, (hit m i / w i) * p i = (N : ℚ) / S * hit m i := by
      intro i
      by_cases hwi : w i = 0
      · simp [hwi, hhit_zero m hm i hwi]
      · dsimp only [p]; field_simp [hwi, hS.ne']
    have hsum_eq : ∑ i : ι, (hit m i / w i) *
        (∑ T ∈ (Finset.univ.powersetCard N).filter (fun T => i ∈ T), D.w T) =
        (N : ℚ) / S * ∑ i : ι, hit m i := by
      calc _ = ∑ i : ι, (hit m i / w i) * p i := by
            refine Finset.sum_congr rfl fun i _ => by rw [D.marginal i]
        _ = ∑ i : ι, (N : ℚ) / S * hit m i := Finset.sum_congr rfl fun i _ => hterm i
        _ = (N : ℚ) / S * ∑ i : ι, hit m i := (Finset.mul_sum _ _ _).symm
    rw [hsum_eq]
    have hge : (N : ℚ) / S * (S - 125) ≤ (N : ℚ) / S * ∑ i : ι, hit m i :=
      mul_le_mul_of_nonneg_left (hhit m hm) (div_nonneg (Nat.cast_nonneg _) hS.le)
    have hrat : (N : ℚ) - 125 ≤ (N : ℚ) / S * (S - 125) := by
      rw [show (N : ℚ) / S * (S - 125) = (N : ℚ) - 125 * ((N : ℚ) / S) by
        field_simp [hS.ne']]
      have : (N : ℚ) / S ≤ 1 := (div_le_iff₀ hS).mpr (by linarith)
      linarith
    linarith
  have h1 : (M.card : ℚ) ≤ ∑ T ∈ Finset.univ.powersetCard N,
      D.w T * (∑ m ∈ M, max 0 ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1)) := by
    calc (M.card : ℚ) = ∑ _m ∈ M, (1 : ℚ) := by simp
      _ ≤ ∑ m ∈ M, ∑ T ∈ Finset.univ.powersetCard N,
            D.w T * max 0 ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have he := hexp_m m hm
          calc (1 : ℚ)
              ≤ (∑ T ∈ Finset.univ.powersetCard N, D.w T * (∑ i ∈ T, hit m i / w i)) -
                  ((N : ℚ) - 125) + 1 := by linarith
            _ = ∑ T ∈ Finset.univ.powersetCard N,
                  D.w T * ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1) := by
                simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_mul, D.sum_one, one_mul]
            _ ≤ ∑ T ∈ Finset.univ.powersetCard N,
                  D.w T * max 0 ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1) :=
                Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (le_max_right _ _)
                  (D.nonneg T hT)
      _ = ∑ T ∈ Finset.univ.powersetCard N,
            D.w T * (∑ m ∈ M, max 0 ((∑ i ∈ T, hit m i / w i) - ((N : ℚ) - 125) + 1)) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun T _ => (Finset.mul_sum _ _ _).symm
  calc (M.card : ℚ)
      ≤ ∑ T ∈ Finset.univ.powersetCard N, D.w T * B :=
        h1.trans (Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (hbnd T hT)
          (D.nonneg T hT))
    _ = B := by rw [← Finset.sum_mul, D.sum_one, one_mul]

end Sampling

section ColumnsAndExchange

/-- The `(a - 1)`-subsets of `U` containing at least `a - 2` elements of `H`. -/
def nearCols {α : Type*} [DecidableEq α] (U : Finset α) (a : ℕ) (H : Finset α) :
    Finset (Finset α) :=
  (U.powersetCard (a - 1)).filter fun C => a - 2 ≤ (C ∩ H).card

/-- Exact count of occupied columns: `(nearCols U a H).card = columns U.card a H.card`. -/
theorem nearCols_card_eq_columns {α : Type*} [DecidableEq α] {U H : Finset α} {a : ℕ}
    (ha : 2 ≤ a) (hHU : H ⊆ U) :
    (nearCols U a H).card = columns U.card a H.card := by
  have hpart : nearCols U a H =
      ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 2) ∪
      ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 1) := by
    ext C; simp only [nearCols, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hCU, hCc⟩, hle⟩
      have hhi : (C ∩ H).card ≤ a - 1 := (Finset.card_le_card Finset.inter_subset_left).trans hCc.le
      by_cases h : (C ∩ H).card = a - 1
      · exact Or.inr ⟨⟨hCU, hCc⟩, h⟩
      · exact Or.inl ⟨⟨hCU, hCc⟩, by omega⟩
    · rintro (⟨h, h1⟩ | ⟨h, h2⟩) <;> exact ⟨h, by omega⟩
  have hdisj : Disjoint
      ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 2)
      ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 1) := by
    rw [Finset.disjoint_left]
    intro C h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have h1 : ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 2).card =
      Nat.choose H.card (a - 2) * (U.card - H.card) := by
    have heq : ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 2) =
        ((H.powersetCard (a - 2)) ×ˢ (U \ H)).image (fun p => insert p.2 p.1) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
        Finset.mem_product, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hCU, hCc⟩, hIc⟩
        have hsd : (C \ H).card = 1 := by
          have := Finset.card_sdiff_add_card_inter C H; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hsd
        have hym : y ∈ C \ H := by rw [hy]; simp
        have hyC := (Finset.mem_sdiff.mp hym).1
        have hyH := (Finset.mem_sdiff.mp hym).2
        refine ⟨(C ∩ H, y), ⟨⟨Finset.inter_subset_right, hIc⟩, ⟨hCU hyC, hyH⟩⟩, ?_⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_inter]
        constructor
        · rintro (rfl | ⟨hzC, _⟩)
          · exact hyC
          · exact hzC
        · intro hzC
          by_cases hzH : z ∈ H
          · exact Or.inr ⟨hzC, hzH⟩
          · left; have : z ∈ C \ H := Finset.mem_sdiff.mpr ⟨hzC, hzH⟩
            rw [hy] at this; exact Finset.mem_singleton.mp this
      · rintro ⟨⟨A, y⟩, ⟨⟨hAH, hAc⟩, ⟨hyU, hyH⟩⟩, rfl⟩
        have hyA : y ∉ A := fun h => hyH (hAH h)
        have hinter : insert y A ∩ H = A := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hzA, hzH⟩
            · exact (hyH hzH).elim
            · exact hzA
          · intro hzA; exact ⟨Or.inr hzA, hAH hzA⟩
        refine ⟨⟨Finset.insert_subset hyU (hAH.trans hHU), ?_⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hyA, hAc]; omega
        · rw [hinter, hAc]
    have hinj : Set.InjOn (fun p : Finset α × α => insert p.2 p.1)
        ((H.powersetCard (a - 2)) ×ˢ (U \ H) : Finset (Finset α × α)) := by
      rintro ⟨A1, y1⟩ h1 ⟨A2, y2⟩ h2 heq
      dsimp only at heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powersetCard,
        Finset.mem_sdiff] at h1 h2
      have hi1 : insert y1 A1 ∩ H = A1 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, hzH⟩
          · exact (h1.2.2 hzH).elim
          · exact hz
        · intro hz; exact ⟨Or.inr hz, h1.1.1 hz⟩
      have hi2 : insert y2 A2 ∩ H = A2 := by
        ext z; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hz, hzH⟩
          · exact (h2.2.2 hzH).elim
          · exact hz
        · intro hz; exact ⟨Or.inr hz, h2.1.1 hz⟩
      have hA : A1 = A2 := by rw [← hi1, ← hi2, heq]
      have hy : y1 = y2 := by
        have hm : y1 ∈ insert y2 A2 := by rw [← heq]; simp
        rcases Finset.mem_insert.mp hm with rfl | hmem
        · rfl
        · exact (h1.2.2 (h2.1.1 hmem)).elim
      exact Prod.ext hA hy
    rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product,
      Finset.card_powersetCard, Finset.card_sdiff_of_subset hHU]
  have h2 : ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 1).card =
      Nat.choose H.card (a - 1) := by
    have heq : ((U.powersetCard (a - 1)).filter fun C => (C ∩ H).card = a - 1) =
        H.powersetCard (a - 1) := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hCc⟩, hIc⟩
        refine ⟨?_, hCc⟩
        have hsub : C ∩ H = C := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← hsub]; exact Finset.inter_subset_right
      · rintro ⟨hCH, hCc⟩
        refine ⟨⟨hCH.trans hHU, hCc⟩, ?_⟩
        rw [Finset.inter_eq_left.mpr hCH, hCc]
    rw [heq, Finset.card_powersetCard]
  rw [hpart, Finset.card_union_of_disjoint hdisj, h1, h2]; rfl

/-- Exact overlap of occupied columns for two hit sets with `|H₁ ∩ H₂| = a - 3`:
`(nearCols U a H₁ ∩ nearCols U a H₂).card = (|H₁| - a + 3) * (|H₂| - a + 3)`. -/
theorem common_nearCols_card_eq_mul {α : Type*} [DecidableEq α] {U H₁ H₂ : Finset α} {a : ℕ}
    (ha : 3 ≤ a) (hH1 : H₁ ⊆ U) (hH2 : H₂ ⊆ U) (hint : (H₁ ∩ H₂).card = a - 3) :
    (nearCols U a H₁ ∩ nearCols U a H₂).card =
      (H₁.card - (a - 3)) * (H₂.card - (a - 3)) := by
  set I := H₁ ∩ H₂
  set P1 := H₁ \ I
  set P2 := H₂ \ I
  have hdisj12 : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have h1 := (Finset.mem_sdiff.mp hz1).1
    have h2 := (Finset.mem_sdiff.mp hz2).1
    exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mpr ⟨h1, h2⟩)
  have heq : nearCols U a H₁ ∩ nearCols U a H₂ =
      (P1 ×ˢ P2).image (fun p => insert p.1 (insert p.2 I)) := by
    ext C; simp only [nearCols, Finset.mem_inter, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hCU, hCc⟩, h1⟩, ⟨_, h2⟩⟩
      have hC_sub_union : C ∩ (H₁ ∪ H₂) ⊆ C := Finset.inter_subset_left
      have hcard_u : (C ∩ H₁).card + (C ∩ H₂).card =
          (C ∩ (H₁ ∪ H₂)).card + (C ∩ I).card := by
        have hu : C ∩ (H₁ ∪ H₂) = (C ∩ H₁) ∪ (C ∩ H₂) := Finset.inter_union_distrib_left C H₁ H₂
        have hi : (C ∩ H₁) ∩ (C ∩ H₂) = C ∩ I := by
          ext z; simp [I]; tauto
        rw [hu, ← hi, Finset.card_union_add_card_inter]
      have hCI_le : (C ∩ I).card ≤ a - 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans hint.le
      have hCU_le : (C ∩ (H₁ ∪ H₂)).card ≤ a - 1 :=
        (Finset.card_le_card hC_sub_union).trans hCc.le
      have hCI_eq : (C ∩ I).card = a - 3 := by omega
      have h1_eq : (C ∩ H₁).card = a - 2 := by omega
      have h2_eq : (C ∩ H₂).card = a - 2 := by omega
      have hCU_eq : (C ∩ (H₁ ∪ H₂)).card = a - 1 := by omega
      have hI_sub_C : I ⊆ C := by
        have hsub : C ∩ I = I :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← hsub]; exact Finset.inter_subset_left
      have hC_sub_u : C ⊆ H₁ ∪ H₂ := by
        have hsub : C ∩ (H₁ ∪ H₂) = C :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        rw [← hsub]; exact Finset.inter_subset_right
      have hcp1 : (C ∩ P1).card = 1 := by
        have hd : Disjoint (C ∩ I) (C ∩ P1) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
            (Finset.mem_inter.mp hz1).2
        have hun : (C ∩ I) ∪ (C ∩ P1) = C ∩ H₁ := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, P1, Finset.mem_sdiff]
          constructor
          · rintro (⟨hzC, hzI⟩ | ⟨hzC, hzH1, _⟩)
            · exact ⟨hzC, (Finset.mem_inter.mp hzI).1⟩
            · exact ⟨hzC, hzH1⟩
          · rintro ⟨hzC, hzH1⟩
            by_cases hzI : z ∈ I
            · exact Or.inl ⟨hzC, hzI⟩
            · exact Or.inr ⟨hzC, hzH1, hzI⟩
        have := Finset.card_union_of_disjoint hd
        rw [hun, h1_eq, hCI_eq] at this; omega
      have hcp2 : (C ∩ P2).card = 1 := by
        have hd : Disjoint (C ∩ I) (C ∩ P2) := by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz2).2).2
            (Finset.mem_inter.mp hz1).2
        have hun : (C ∩ I) ∪ (C ∩ P2) = C ∩ H₂ := by
          ext z; simp only [Finset.mem_union, Finset.mem_inter, P2, Finset.mem_sdiff]
          constructor
          · rintro (⟨hzC, hzI⟩ | ⟨hzC, hzH2, _⟩)
            · exact ⟨hzC, (Finset.mem_inter.mp hzI).2⟩
            · exact ⟨hzC, hzH2⟩
          · rintro ⟨hzC, hzH2⟩
            by_cases hzI : z ∈ I
            · exact Or.inl ⟨hzC, hzI⟩
            · exact Or.inr ⟨hzC, hzH2, hzI⟩
        have := Finset.card_union_of_disjoint hd
        rw [hun, h2_eq, hCI_eq] at this; omega
      obtain ⟨x1, hx1⟩ := Finset.card_eq_one.mp hcp1
      obtain ⟨x2, hx2⟩ := Finset.card_eq_one.mp hcp2
      have hx1m : x1 ∈ C ∩ P1 := by rw [hx1]; simp
      have hx2m : x2 ∈ C ∩ P2 := by rw [hx2]; simp
      refine ⟨(x1, x2), ⟨(Finset.mem_inter.mp hx1m).2, (Finset.mem_inter.mp hx2m).2⟩, ?_⟩
      ext z; simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | rfl | hzI)
        · exact (Finset.mem_inter.mp hx1m).1
        · exact (Finset.mem_inter.mp hx2m).1
        · exact hI_sub_C hzI
      · intro hzC
        by_cases hzI : z ∈ I
        · exact Or.inr (Or.inr hzI)
        · rcases Finset.mem_union.mp (hC_sub_u hzC) with hzH1 | hzH2
          · left
            have : z ∈ C ∩ P1 := Finset.mem_inter.mpr ⟨hzC, Finset.mem_sdiff.mpr ⟨hzH1, hzI⟩⟩
            rw [hx1] at this; exact Finset.mem_singleton.mp this
          · right; left
            have : z ∈ C ∩ P2 := Finset.mem_inter.mpr ⟨hzC, Finset.mem_sdiff.mpr ⟨hzH2, hzI⟩⟩
            rw [hx2] at this; exact Finset.mem_singleton.mp this
    · rintro ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
      have hx1H1 := (Finset.mem_sdiff.mp hx1).1
      have hx1I := (Finset.mem_sdiff.mp hx1).2
      have hx2H2 := (Finset.mem_sdiff.mp hx2).1
      have hx2I := (Finset.mem_sdiff.mp hx2).2
      have hx12 : x1 ≠ x2 := fun h => by
        subst h; exact Finset.disjoint_left.mp hdisj12 hx1 hx2
      have hx1H2 : x1 ∉ H₂ := fun h => hx1I (Finset.mem_inter.mpr ⟨hx1H1, h⟩)
      have hx2H1 : x2 ∉ H₁ := fun h => hx2I (Finset.mem_inter.mpr ⟨h, hx2H2⟩)
      have hsubU : insert x1 (insert x2 I) ⊆ U :=
        Finset.insert_subset (hH1 hx1H1)
          (Finset.insert_subset (hH2 hx2H2) (Finset.inter_subset_left.trans hH1))
      have hcardC : (insert x1 (insert x2 I)).card = a - 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hx12, hx1I]),
          Finset.card_insert_of_notMem hx2I, hint]; omega
      have hci1 : (insert x1 (insert x2 I) ∩ H₁).card = a - 2 := by
        have : insert x1 (insert x2 I) ∩ H₁ = insert x1 I := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hzI, hzH1⟩
            · exact Or.inl rfl
            · exact (hx2H1 hzH1).elim
            · exact Or.inr hzI
          · rintro (rfl | hzI)
            · exact ⟨Or.inl rfl, hx1H1⟩
            · exact ⟨Or.inr (Or.inr hzI), (Finset.mem_inter.mp hzI).1⟩
        rw [this, Finset.card_insert_of_notMem hx1I, hint]; omega
      have hci2 : (insert x1 (insert x2 I) ∩ H₂).card = a - 2 := by
        have : insert x1 (insert x2 I) ∩ H₂ = insert x2 I := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | rfl | hzI, hzH2⟩
            · exact (hx1H2 hzH2).elim
            · exact Or.inl rfl
            · exact Or.inr hzI
          · rintro (rfl | hzI)
            · exact ⟨Or.inr (Or.inl rfl), hx2H2⟩
            · exact ⟨Or.inr (Or.inr hzI), (Finset.mem_inter.mp hzI).2⟩
        rw [this, Finset.card_insert_of_notMem hx2I, hint]; omega
      dsimp only
      exact ⟨⟨⟨hsubU, hcardC⟩, by omega⟩, ⟨⟨hsubU, hcardC⟩, by omega⟩⟩
  have hinj : Set.InjOn (fun p : α × α => insert p.1 (insert p.2 I))
      (P1 ×ˢ P2 : Finset (α × α)) := by
    rintro ⟨x1, x2⟩ h1 ⟨y1, y2⟩ h2 heq
    dsimp only at heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h1 h2
    have hx1 : x1 = y1 := by
      have hm : x1 ∈ insert y1 (insert y2 I) := by rw [← heq]; simp
      rcases Finset.mem_insert.mp hm with rfl | hm2
      · rfl
      · rcases Finset.mem_insert.mp hm2 with rfl | hmI
        · exact (Finset.disjoint_left.mp hdisj12 h1.1 h2.2).elim
        · exact ((Finset.mem_sdiff.mp h1.1).2 hmI).elim
    have hx2 : x2 = y2 := by
      have hm : x2 ∈ insert y1 (insert y2 I) := by rw [← heq]; simp
      rcases Finset.mem_insert.mp hm with rfl | hm2
      · exact (Finset.disjoint_left.mp hdisj12 h2.1 h1.2).elim
      · rcases Finset.mem_insert.mp hm2 with rfl | hmI
        · rfl
        · exact ((Finset.mem_sdiff.mp h1.2).2 hmI).elim
    exact Prod.ext hx1 hx2
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_product,
    Finset.card_sdiff_of_subset Finset.inter_subset_left,
    Finset.card_sdiff_of_subset Finset.inter_subset_right, hint]

/-- Exchange-charge reduction to `∑ u * v`:
`∑ C(u, 3) * C(v, 3) / (v - 2) ≤ 4 * C(x, a) * C(N - x, 2)` implies
`∑ u * v ≤ 36 * C(N - x, 2) * C(x, a - 2) / C(a, 2)`. -/
theorem exchange_sum_uv_le {μ : Type*} (nbrs : Finset μ) (vOf : μ → ℕ)
    {N a x : ℕ} (ha : 3 ≤ a) (hax : a ≤ x)
    (hv : ∀ m ∈ nbrs, 3 ≤ vOf m)
    (hexch : ∑ m ∈ nbrs,
      ((Nat.choose (x - (a - 3)) 3 * Nat.choose (vOf m) 3 : ℕ) : ℚ) /
        (((vOf m - 2 : ℕ) : ℚ)) ≤
      (4 * Nat.choose x a * Nat.choose (N - x) 2 : ℕ)) :
    ∑ m ∈ nbrs, (((x - (a - 3)) * vOf m : ℕ) : ℚ) ≤
      ((36 * Nat.choose (N - x) 2 * Nat.choose x (a - 2) : ℕ) : ℚ) /
        ((Nat.choose a 2 : ℕ) : ℚ) := by
  set u := x - (a - 3)
  have hu3 : 3 ≤ u := by dsimp only [u]; omega
  have h1 : (((u - 1) * (u - 2) : ℕ) : ℚ) / 18 * ∑ m ∈ nbrs, ((u * vOf m : ℕ) : ℚ) ≤
      ∑ m ∈ nbrs, ((Nat.choose u 3 * Nat.choose (vOf m) 3 : ℕ) : ℚ) /
        ((vOf m - 2 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hvm : 3 ≤ vOf m := hv m hm
    have hcu : 6 * Nat.choose u 3 = u * (u - 1) * (u - 2) := by
      have hdesc : Nat.descFactorial u 3 = u * (u - 1) * (u - 2) := by
        simp [Nat.descFactorial]; ring
      rw [Nat.choose_eq_descFactorial_div_factorial, hdesc]
      have hdvd : 6 ∣ u * (u - 1) * (u - 2) := by
        rw [← hdesc, show 6 = Nat.factorial 3 by decide]
        exact Nat.factorial_dvd_descFactorial u 3
      rw [show Nat.factorial 3 = 6 by decide]; exact Nat.mul_div_cancel' hdvd
    have hcv : 6 * Nat.choose (vOf m) 3 = vOf m * (vOf m - 1) * (vOf m - 2) := by
      have hdesc : Nat.descFactorial (vOf m) 3 = vOf m * (vOf m - 1) * (vOf m - 2) := by
        simp [Nat.descFactorial]; ring
      rw [Nat.choose_eq_descFactorial_div_factorial, hdesc]
      have hdvd : 6 ∣ vOf m * (vOf m - 1) * (vOf m - 2) := by
        rw [← hdesc, show 6 = Nat.factorial 3 by decide]
        exact Nat.factorial_dvd_descFactorial (vOf m) 3
      rw [show Nat.factorial 3 = 6 by decide]; exact Nat.mul_div_cancel' hdvd
    have hvpos : (0 : ℚ) < ((vOf m - 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < vOf m - 2)
    have hcvq : (Nat.choose (vOf m) 3 : ℚ) / ((vOf m - 2 : ℕ) : ℚ) =
        ((vOf m * (vOf m - 1) : ℕ) : ℚ) / 6 := by
      rw [div_eq_div_iff hvpos.ne' (by norm_num : (6 : ℚ) ≠ 0)]
      have hnat : 6 * Nat.choose (vOf m) 3 = vOf m * (vOf m - 1) * (vOf m - 2) := hcv
      have : (6 : ℚ) * (Nat.choose (vOf m) 3 : ℚ) =
          ((vOf m * (vOf m - 1) : ℕ) : ℚ) * ((vOf m - 2 : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
    have hcuq : (Nat.choose u 3 : ℚ) = ((u * (u - 1) * (u - 2) : ℕ) : ℚ) / 6 := by
      have : (6 : ℚ) * (Nat.choose u 3 : ℚ) = ((u * (u - 1) * (u - 2) : ℕ) : ℚ) := by
        exact_mod_cast hcu
      linarith
    rw [show ((Nat.choose u 3 * Nat.choose (vOf m) 3 : ℕ) : ℚ) / ((vOf m - 2 : ℕ) : ℚ) =
        (Nat.choose u 3 : ℚ) * ((Nat.choose (vOf m) 3 : ℚ) / ((vOf m - 2 : ℕ) : ℚ)) by
          push_cast; ring, hcvq, hcuq]
    have h2v : (2 : ℚ) ≤ ((vOf m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ vOf m - 1)
    have hnn : (0 : ℚ) ≤ (((u - 1) * (u - 2) : ℕ) : ℚ) * ((u * vOf m : ℕ) : ℚ) / 36 :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
    calc (((u - 1) * (u - 2) : ℕ) : ℚ) / 18 * ((u * vOf m : ℕ) : ℚ)
        = ((((u - 1) * (u - 2) : ℕ) : ℚ) * ((u * vOf m : ℕ) : ℚ) / 36) * 2 := by ring
      _ ≤ ((((u - 1) * (u - 2) : ℕ) : ℚ) * ((u * vOf m : ℕ) : ℚ) / 36) *
            ((vOf m - 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_left h2v hnn
      _ = ((u * (u - 1) * (u - 2) : ℕ) : ℚ) / 6 * (((vOf m * (vOf m - 1) : ℕ) : ℚ) / 6) := by
          push_cast; ring
  have hupos : (0 : ℚ) < (((u - 1) * (u - 2) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hca2 : (0 : ℚ) < (Nat.choose a 2 : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ a)
  have hbinom_id : 2 * Nat.choose a 2 * Nat.choose x a =
      (u - 1) * (u - 2) * Nat.choose x (a - 2) := by
    have ha2 : 2 * Nat.choose a 2 = a * (a - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
    have hs1 : Nat.choose x (a - 1) * (a - 1) = Nat.choose x (a - 2) * (x - (a - 2)) := by
      simpa [show a - 2 + 1 = a - 1 by omega] using Nat.choose_succ_right_eq x (a - 2)
    have hs2 : Nat.choose x a * a = Nat.choose x (a - 1) * (x - (a - 1)) := by
      simpa [show a - 1 + 1 = a by omega] using Nat.choose_succ_right_eq x (a - 1)
    have h1u : x - (a - 2) = u - 1 := by dsimp only [u]; omega
    have h2u : x - (a - 1) = u - 2 := by dsimp only [u]; omega
    rw [h1u] at hs1; rw [h2u] at hs2
    calc 2 * Nat.choose a 2 * Nat.choose x a
        = (a - 1) * (Nat.choose x a * a) := by rw [ha2]; ring
      _ = (u - 2) * (Nat.choose x (a - 1) * (a - 1)) := by rw [hs2]; ring
      _ = (u - 1) * (u - 2) * Nat.choose x (a - 2) := by rw [hs1]; ring
  have hmul : (((u - 1) * (u - 2) : ℕ) : ℚ) / 18 * ∑ m ∈ nbrs, ((u * vOf m : ℕ) : ℚ) ≤
      ((4 * Nat.choose x a * Nat.choose (N - x) 2 : ℕ) : ℚ) := h1.trans hexch
  rw [le_div_iff₀ hca2]
  have hq_id : 2 * (Nat.choose a 2 : ℚ) * (Nat.choose x a : ℚ) =
      (((u - 1) * (u - 2) : ℕ) : ℚ) * (Nat.choose x (a - 2) : ℚ) := by exact_mod_cast hbinom_id
  have hstep : (((u - 1) * (u - 2) : ℕ) : ℚ) *
      ((∑ m ∈ nbrs, ((u * vOf m : ℕ) : ℚ)) * (Nat.choose a 2 : ℚ)) ≤
      (((u - 1) * (u - 2) : ℕ) : ℚ) *
        ((36 * Nat.choose (N - x) 2 * Nat.choose x (a - 2) : ℕ) : ℚ) := by
    have h18 : (((u - 1) * (u - 2) : ℕ) : ℚ) * (∑ m ∈ nbrs, ((u * vOf m : ℕ) : ℚ)) ≤
        72 * (Nat.choose x a : ℚ) * (Nat.choose (N - x) 2 : ℚ) := by
      push_cast at hmul ⊢; linarith
    have hm := mul_le_mul_of_nonneg_right h18 hca2.le
    calc _ = ((((u - 1) * (u - 2) : ℕ) : ℚ) * (∑ m ∈ nbrs, ((u * vOf m : ℕ) : ℚ))) *
            (Nat.choose a 2 : ℚ) := by ring
      _ ≤ 72 * (Nat.choose x a : ℚ) * (Nat.choose (N - x) 2 : ℚ) * (Nat.choose a 2 : ℚ) := hm
      _ = 36 * (2 * (Nat.choose a 2 : ℚ) * (Nat.choose x a : ℚ)) *
            (Nat.choose (N - x) 2 : ℚ) := by ring
      _ = 36 * ((((u - 1) * (u - 2) : ℕ) : ℚ) * (Nat.choose x (a - 2) : ℚ)) *
            (Nat.choose (N - x) 2 : ℚ) := by rw [hq_id]
      _ = _ := by push_cast; ring
  exact le_of_mul_le_mul_left hstep hupos

/-- Cauchy–Schwarz excess bound connecting column occupancies directly to
`NonfullFamily.fullExactQ j N extra`. -/
theorem sum_excess_le_fullExactQ {α μ : Type*} [DecidableEq α] [DecidableEq μ]
    (U : Finset α) (M : Finset μ) (H : μ → Finset α) (j extra : ℕ)
    (hHU : ∀ m ∈ M, H m ⊆ U)
    (hsize : ∀ m ∈ M, j + 2 ≤ (H m).card)
    (hpair : ∀ m ∈ M,
      ∑ m' ∈ M.erase m, ((nearCols U (j + 2) (H m) ∩ nearCols U (j + 2) (H m')).card : ℚ) ≤
        ((36 * Nat.choose (U.card - (H m).card) 2 * Nat.choose (H m).card j : ℕ) : ℚ) /
          ((Nat.choose (j + 2) 2 : ℕ) : ℚ))
    (hle : j + 2 + extra ≤ U.card) :
    ∑ m ∈ M, (if j + 2 + extra ≤ (H m).card then (((H m).card - (j + 2) - extra + 1 : ℕ) : ℚ)
              else 0) ≤
      fullExactQ j U.card extra := by
  set a := j + 2
  set N := U.card
  set cols := U.powersetCard (a - 1)
  set w := columns N a a
  set occ : Finset α → ℚ := fun C => ((M.filter fun m => C ∈ nearCols U a (H m)).card : ℚ)
  have hw_pos : 0 < w := by
    unfold w columns
    have := Nat.choose_pos (by omega : a - 1 ≤ a)
    omega
  have hca2_pos : 0 < Nat.choose a 2 := Nat.choose_pos (by omega : 2 ≤ a)
  have hsum_occ : ∑ C ∈ cols, occ C = ∑ m ∈ M, ((columns N a (H m).card : ℕ) : ℚ) := by
    have hsub : ∀ m ∈ M, nearCols U a (H m) ⊆ cols := fun _ _ => Finset.filter_subset _ _
    calc ∑ C ∈ cols, occ C
        = ∑ C ∈ cols, ∑ m ∈ M, if C ∈ nearCols U a (H m) then (1 : ℚ) else 0 := by
          refine Finset.sum_congr rfl fun C _ => by simp [occ]
      _ = ∑ m ∈ M, ∑ C ∈ cols, if C ∈ nearCols U a (H m) then (1 : ℚ) else 0 := Finset.sum_comm
      _ = ∑ m ∈ M, ((nearCols U a (H m)).card : ℚ) := by
          refine Finset.sum_congr rfl fun m hm => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (hsub m hm)]; simp
      _ = _ := Finset.sum_congr rfl fun m hm => by
          exact_mod_cast nearCols_card_eq_columns (by omega : 2 ≤ a) (hHU m hm)
  have hsum_sq : ∑ C ∈ cols, (occ C) ^ 2 ≤
      (1 + ((36 * Nat.choose (N - a) 2 : ℕ) : ℚ) / (w : ℚ)) * ∑ C ∈ cols, occ C := by
    have hexpand : ∑ C ∈ cols, (occ C) ^ 2 =
        (∑ m ∈ M, ((nearCols U a (H m)).card : ℚ)) +
        ∑ m ∈ M, ∑ m' ∈ M.erase m, ((nearCols U a (H m) ∩ nearCols U a (H m')).card : ℚ) := by
      have hsq_C : ∀ C ∈ cols, (occ C) ^ 2 =
          (∑ m ∈ M, if C ∈ nearCols U a (H m) then (1 : ℚ) else 0) +
          ∑ m ∈ M, ∑ m' ∈ M.erase m,
            if C ∈ nearCols U a (H m) ∩ nearCols U a (H m') then (1 : ℚ) else 0 := by
        intro C _
        set S := M.filter fun m => C ∈ nearCols U a (H m)
        have h1 : (occ C) ^ 2 = (S.card : ℚ) + ((S.card * (S.card - 1) : ℕ) : ℚ) := by
          change (S.card : ℚ) ^ 2 = _
          cases hsc : S.card with
          | zero => simp
          | succ k => push_cast; ring
        rw [h1]; congr 1
        · simp [S]
        · have hpairC : (∑ m ∈ M, ∑ m' ∈ M.erase m,
              if C ∈ nearCols U a (H m) ∩ nearCols U a (H m') then (1 : ℚ) else 0) =
              ∑ m ∈ S, ((S.erase m).card : ℚ) := by
            rw [show S = M.filter fun m => C ∈ nearCols U a (H m) from rfl, Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            by_cases hmC : C ∈ nearCols U a (H m)
            · simp only [hmC, ite_true, Finset.mem_inter, true_and]
              rw [← Finset.sum_filter]
              have hfeq : (M.erase m).filter (fun m' => C ∈ nearCols U a (H m')) = S.erase m := by
                ext m'; simp [S, Finset.mem_erase]; tauto
              rw [hfeq]; simp [S]
            · simp [hmC]
          rw [hpairC]
          calc ((S.card * (S.card - 1) : ℕ) : ℚ)
              = ∑ _m ∈ S, ((S.card - 1 : ℕ) : ℚ) := by simp
            _ = ∑ m ∈ S, ((S.erase m).card : ℚ) :=
                Finset.sum_congr rfl fun m hm => by rw [Finset.card_erase_of_mem hm]
      calc ∑ C ∈ cols, (occ C) ^ 2
          = (∑ C ∈ cols, ∑ m ∈ M, if C ∈ nearCols U a (H m) then (1 : ℚ) else 0) +
            ∑ C ∈ cols, ∑ m ∈ M, ∑ m' ∈ M.erase m,
              if C ∈ nearCols U a (H m) ∩ nearCols U a (H m') then (1 : ℚ) else 0 := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hsq_C
        _ = _ := by
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr
                    (show nearCols U a (H m) ⊆ cols from Finset.filter_subset _ _)]; simp
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m' _ => ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr
                  (Finset.inter_subset_left.trans
                    (show nearCols U a (H m) ⊆ cols from Finset.filter_subset _ _))]; simp
    rw [hexpand, hsum_occ]
    have hdiag : ∑ m ∈ M, ((nearCols U a (H m)).card : ℚ) =
        ∑ m ∈ M, ((columns N a (H m).card : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun m hm => by
        exact_mod_cast nearCols_card_eq_columns (by omega : 2 ≤ a) (hHU m hm)
    rw [hdiag, add_mul, one_mul]
    refine add_le_add le_rfl ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (hpair m hm).trans ?_
    have hcb := columns_pair_bound (n := N) (t := a) (x := (H m).card) (by omega)
      (hsize m hm) (Finset.card_le_card (hHU m hm))
    have hcb' : w * Nat.choose (H m).card j * Nat.choose (N - (H m).card) 2 ≤
        columns N a (H m).card * Nat.choose a 2 * Nat.choose (N - a) 2 := by
      simpa [w, a] using hcb
    rw [div_le_iff₀ (by exact_mod_cast hca2_pos : (0 : ℚ) < (Nat.choose a 2 : ℚ))]
    have hden_w : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw_pos
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hden_w]
    have hnat : 36 * Nat.choose (N - (H m).card) 2 * Nat.choose (H m).card j * w ≤
        36 * Nat.choose (N - a) 2 * columns N a (H m).card * Nat.choose a 2 := by
      calc _ = 36 * (w * Nat.choose (H m).card j * Nat.choose (N - (H m).card) 2) := by ring
        _ ≤ 36 * (columns N a (H m).card * Nat.choose a 2 * Nat.choose (N - a) 2) :=
            Nat.mul_le_mul_left 36 hcb'
        _ = _ := by ring
    exact_mod_cast hnat
  have hcs : (∑ C ∈ cols, occ C) ^ 2 ≤ (cols.card : ℚ) * ∑ C ∈ cols, (occ C) ^ 2 := by
    have hnn : 0 ≤ ∑ C ∈ cols, ∑ C' ∈ cols, (occ C - occ C') ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hid : ∑ C ∈ cols, ∑ C' ∈ cols, (occ C - occ C') ^ 2 =
        2 * ((cols.card : ℚ) * ∑ C ∈ cols, (occ C) ^ 2 - (∑ C ∈ cols, occ C) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hsum_le_cap : ∑ C ∈ cols, occ C ≤
      ((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) / (w : ℚ) := by
    have hcol_card : cols.card = Nat.choose N (a - 1) := Finset.card_powersetCard _ _
    rw [hcol_card] at hcs
    have hcomb : (∑ C ∈ cols, occ C) ^ 2 ≤
        (((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) / (w : ℚ)) *
          ∑ C ∈ cols, occ C := by
      have hfac : (Nat.choose N (a - 1) : ℚ) *
            (1 + ((36 * Nat.choose (N - a) 2 : ℕ) : ℚ) / (w : ℚ)) =
          ((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) / (w : ℚ) := by
        have hw0 : (w : ℚ) ≠ 0 := by exact_mod_cast hw_pos.ne'
        push_cast; field_simp [hw0]
      calc _ ≤ (Nat.choose N (a - 1) : ℚ) *
              ((1 + ((36 * Nat.choose (N - a) 2 : ℕ) : ℚ) / (w : ℚ)) * ∑ C ∈ cols, occ C) :=
            hcs.trans (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _))
        _ = _ := by rw [← mul_assoc, hfac]
    by_cases hz : ∑ C ∈ cols, occ C = 0
    · rw [hz]; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hpos : 0 < ∑ C ∈ cols, occ C :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Ne.symm hz)
      have : (∑ C ∈ cols, occ C) * (∑ C ∈ cols, occ C) ≤
          (((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) / (w : ℚ)) *
            ∑ C ∈ cols, occ C := by rwa [sq] at hcomb
      exact le_of_mul_le_mul_right this hpos
  unfold fullExactQ; rw [dite_eq_left hle]
  set R : ℚ := (Finset.Icc (a + extra) N).sup' (Finset.nonempty_Icc.mpr hle)
    (fun x => ((w * (x - a - extra + 1) : ℕ) : ℚ) / (columns N a x : ℚ))
  have hterm_le : ∀ m ∈ M,
      (if a + extra ≤ (H m).card then (((H m).card - a - extra + 1 : ℕ) : ℚ) else 0) ≤
        R / (w : ℚ) * ((columns N a (H m).card : ℕ) : ℚ) := by
    intro m hm
    by_cases hex : a + extra ≤ (H m).card
    · rw [ite_eq_left hex]
      have hmem : (H m).card ∈ Finset.Icc (a + extra) N :=
        Finset.mem_Icc.mpr ⟨hex, Finset.card_le_card (hHU m hm)⟩
      have hsup : ((w * ((H m).card - a - extra + 1) : ℕ) : ℚ) /
          (columns N a (H m).card : ℚ) ≤ R :=
        Finset.le_sup' (f := fun x => ((w * (x - a - extra + 1) : ℕ) : ℚ) / (columns N a x : ℚ))
          hmem
      have hcol_pos : (0 : ℚ) < (columns N a (H m).card : ℚ) := by
        unfold columns
        have := Nat.choose_pos (by omega : a - 1 ≤ (H m).card)
        exact_mod_cast (by omega : 0 < _)
      have hw0 : (0 : ℚ) < (w : ℚ) := by exact_mod_cast hw_pos
      have hm1 := (div_le_iff₀ hcol_pos).mp hsup
      rw [div_mul_eq_mul_div, le_div_iff₀ hw0]
      push_cast at hm1 ⊢; linarith
    · rw [ite_eq_right hex]
      have hR0 : 0 ≤ R := by
        have := Finset.le_sup' (f := fun x => ((w * (x - a - extra + 1) : ℕ) : ℚ) /
          (columns N a x : ℚ)) (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
        exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans this
      exact mul_nonneg (div_nonneg hR0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hR0 : 0 ≤ R := by
    have := Finset.le_sup' (f := fun x => ((w * (x - a - extra + 1) : ℕ) : ℚ) /
      (columns N a x : ℚ)) (Finset.mem_Icc.mpr ⟨le_rfl, hle⟩)
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans this
  calc ∑ m ∈ M, (if a + extra ≤ (H m).card then (((H m).card - a - extra + 1 : ℕ) : ℚ) else 0)
      ≤ ∑ m ∈ M, R / (w : ℚ) * ((columns N a (H m).card : ℕ) : ℚ) :=
        Finset.sum_le_sum hterm_le
    _ = R / (w : ℚ) * ∑ C ∈ cols, occ C := by rw [← Finset.mul_sum, hsum_occ]
    _ ≤ R / (w : ℚ) *
          (((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) / (w : ℚ)) :=
        mul_le_mul_of_nonneg_left hsum_le_cap (div_nonneg hR0 (Nat.cast_nonneg _))
    _ = ((Nat.choose N (a - 1) * (w + 36 * Nat.choose (N - a) 2) : ℕ) : ℚ) /
          ((w * w : ℕ) : ℚ) * R := by push_cast; ring

end ColumnsAndExchange

section SlackRecursion

/-- Active-hit averaging inequality for the `coupled(i, s, d)` recurrence:
if `i ≤ 125`, `S ≥ 127 + i + d`, `0 ≤ m_c ≤ 2 * d`, and `0 ≤ C₀`, then
`((S - m_c) * C₀ + m_c * C₁) / (S - (125 - i))` is at most
`((127 + i - d) * C₀ + 2 * d * max C₀ C₁) / (i + 2 + d)`. -/
theorem active_hit_step_bound {i d : ℕ} {S m_c C₀ C₁ : ℚ}
    (_hi : i ≤ 125) (hS : (127 + i + d : ℚ) ≤ S) (hm0 : 0 ≤ m_c) (hmc : m_c ≤ 2 * (d : ℚ))
    (hC0 : 0 ≤ C₀) :
    ((S - m_c) * C₀ + m_c * C₁) / (S - (125 - (i : ℚ))) ≤
      ((127 + (i : ℚ) - (d : ℚ)) * C₀ + 2 * (d : ℚ) * max C₀ C₁) /
        ((i : ℚ) + 2 + (d : ℚ)) := by
  set M := max C₀ C₁
  have hM0 : C₀ ≤ M := le_max_left _ _
  have hM1 : C₁ ≤ M := le_max_right _ _
  have hden1 : 0 < S - (125 - (i : ℚ)) := by linarith
  have hden2 : 0 < (i : ℚ) + 2 + (d : ℚ) := by positivity
  have h1 : ((S - m_c) * C₀ + m_c * C₁) / (S - (125 - (i : ℚ))) ≤
      ((S - m_c) * C₀ + m_c * M) / (S - (125 - (i : ℚ))) :=
    div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM1 hm0)) hden1.le
  have h2 : ((S - m_c) * C₀ + m_c * M) / (S - (125 - (i : ℚ))) ≤
      ((S - 2 * (d : ℚ)) * C₀ + 2 * (d : ℚ) * M) / (S - (125 - (i : ℚ))) := by
    refine div_le_div_of_nonneg_right ?_ hden1.le
    have : 0 ≤ (2 * (d : ℚ) - m_c) * (M - C₀) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h3 : ((S - 2 * (d : ℚ)) * C₀ + 2 * (d : ℚ) * M) / (S - (125 - (i : ℚ))) ≤
      ((127 + (i : ℚ) - (d : ℚ)) * C₀ + 2 * (d : ℚ) * M) / ((i : ℚ) + 2 + (d : ℚ)) := by
    rw [div_le_div_iff₀ hden1 hden2]
    have hnn1 : 0 ≤ (S - (127 + (i : ℚ) + (d : ℚ))) *
        (125 * C₀ + 2 * (d : ℚ) * (M - C₀)) :=
      mul_nonneg (by linarith)
        (add_nonneg (by linarith) (mul_nonneg (by positivity) (by linarith)))
    have hnn2 : 0 ≤ (i : ℚ) *
        ((127 + (i : ℚ) + (d : ℚ)) * C₀ + 2 * (d : ℚ) * (M - C₀)) :=
      mul_nonneg (by positivity)
        (add_nonneg (mul_nonneg (by positivity) hC0)
          (mul_nonneg (by positivity) (by linarith)))
    linarith
  exact h1.trans (h2.trans h3)

/-- Rank-loss slack accounting on an active cut of a rank-2 flat matching
`coupled-half-fibres.md`: with `s = 128 - i - q - z` and `s' = 128 - (i - 1) - q' - z'`,
if the selected fibre loses one rank (destroying coupling if `b = 1` and creating none),
and the remaining fibres gain `Δr = (q' + z') - (q + z) - 1 ≥ 0` rank-drop units (each
creating or destroying at most one coupled pair), then `s' ≤ s` and
`|d' - (d - b)| ≤ s - s'`. -/
theorem coupled_cut_slack_bounds {i q z s d q' z' d' b loss_d : ℕ}
    (hi : 1 ≤ i) (hsum : i + q + z ≤ 128) (hsum' : (i - 1) + q' + z' ≤ 128)
    (hs_eq : s = 128 - i - q - z)
    (hmono : q + z + 1 ≤ q' + z')
    (_hb : b ≤ 1) (hbd : b ≤ d)
    (hcut_gain : d' ≤ d - b + (q' + z' - (q + z) - 1))
    (hcut_loss : d - b ≤ d' + loss_d)
    (hloss_le : loss_d ≤ q' + z' - (q + z) - 1) :
    let s' := 128 - (i - 1) - q' - z'
    s' ≤ s ∧ d' ≤ d - b + (s - s') ∧ d - b ≤ d' + (s - s') := by
  omega

end SlackRecursion

end ProximityGap.CoupledSamplingAndColumns
