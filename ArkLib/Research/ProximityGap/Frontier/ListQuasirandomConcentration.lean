/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.CubicHahnJohnson

/-!
# Universal `r`-Subset Quasirandomness & Exact-Agreement Concentration for Beyond-Johnson Lists

This module proves second-moment concentration statements for abstract families of finite sets with
bounded pairwise intersections, and evaluates them at the parameters of a hypothetical over-budget
list just past the Johnson radius.

**Scope.** No declaration here mentions `ReedSolomon.code`, an agreement set, or interleaving. The
link to codes (agreement sets of distinct codewords of a code with distance at least `n - d` meet in
at most `d` sites) is not formalized in this file. The theorems describe what a family of `B + 1`
blocks would have to look like. They do not show that such a family cannot exist, so they do not
bound any list size and do not change any benchmark value.

The statements:

1. **Universal `r`-Subset Co-Occurrence Variance Bound (`r_subset_cooccurrence_variance_bound`)**:
   For ANY finite universe `I` (`|I| = n`), ANY `m` blocks `S : Fin m → Finset I` of size `t`
   with pairwise intersection `≤ d`, and ANY subset order `r : ℕ` (`r ≤ n`), the empirical
   `r`-subset co-occurrence counts `degR S r A = #{i : A ⊆ S i}` satisfy
   $$\sum_{A \in \binom{I}{r}} \left(\deg_r(A) - \frac{m \binom{t}{r}}{\binom{n}{r}}\right)^2
   \;\le\; m \left(\binom{t}{r} - \binom{d}{r}\right) +
     m^2 \left(\binom{d}{r} - \frac{\binom{t}{r}^2}{\binom{n}{r}}\right),$$
   yielding Chebyshev outlier-tuple caps (`outlier_r_subsets_card_le`) for every `r ≥ 1`.

2. **Exact-`t` Agreement Fraction Theorem (`exact_agreement_excess_bound`,
   `exact_agreement_fraction_bound`)**:
   For ANY untruncated family `S : Fin m → Finset I` with `|S i| ≥ t` and pairwise intersection
   `≤ d` (`n < 2 m t`), the total agreement excess `E = ∑_i (|S i| - t)` and the count of
   strictly-over-`t` blocks `N_{>t} = #{i : |S i| > t}` satisfy
   $$N_{>t} \cdot (2 m t - n) \;\le\; E \cdot (2 m t - n) \;\le\;
     m^2 (n d - t^2) + m n (t - d).$$

3. **Numerical instances at `n = 2³⁰`** (families of `m = B + 1` blocks with the agreement size
   `t` of the first error count past the finite Johnson radius and `d = k - 1`; these are
   statements about such a hypothetical family, which is not shown to exist or not to exist):
   - **Rate `1/8`, `B₁ = 2³⁰`** (`rate_eighth_B1_quasirandom_r1_r2_r3`,
     `rate_eighth_B1_exact_t_fraction`): `RMS(deg₁) ≤ 17,558`, `RMS(deg₂) ≤ 8,779`,
     `RMS(deg₃) ≤ 5,223` for blocks of size exactly `t = 379,625,061`, and for blocks of size at
     least `t`, at least `59.39%` of the blocks have size exactly `t`.
   - **Rate `1/2`, `B₂ = 2³¹`** (`rate_half_B2_quasirandom_r1_r2_r3`,
     `rate_half_B2_exact_t_fraction`): `RMS(deg₁) ≤ 46,770`, `RMS(deg₂) ≤ 45,775`,
     `RMS(deg₃) ≤ 39,007`, and for blocks of size at least `t`, at least `63.98%` have size
     exactly `t` (at least `56.66%` with `m = 2³⁰ + 1`, `rate_half_B1_exact_t_fraction`).
   - **Rates `1/4` and `1/16`, `B₂ = 2³¹`** (`rate_quarter_B2_quasirandom_r1_r2_r3`,
     `rate_sixteenth_B2_quasirandom_r1_r2_r3`): RMS caps for `r = 1, 2, 3`.
-/

set_option autoImplicit false

open Finset BigOperators

namespace ProximityGap.ListQuasirandomConcentration

/-! ### Part 1: Universal `r`-Subset Co-Occurrence Variance & Chebyshev Concentration -/

/-- Number of blocks `S i` containing the subset `A : Finset I`. -/
def degR {I : Type*} [DecidableEq I] {m : ℕ} (S : Fin m → Finset I) (A : Finset I) : ℕ :=
  (Finset.univ.filter fun i : Fin m => A ⊆ S i).card

lemma sum_degR {I : Type*} [Fintype I] [DecidableEq I] {m t : ℕ}
    (S : Fin m → Finset I) (ht : ∀ i, (S i).card = t) (r : ℕ) :
    ∑ A ∈ (Finset.univ : Finset I).powersetCard r, degR S A = m * t.choose r := by
  classical
  unfold degR
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      ∑ A ∈ (Finset.univ : Finset I).powersetCard r, (if A ⊆ S i then 1 else 0) = t.choose r := by
    intro i
    rw [← Finset.card_filter]
    have hset : ((Finset.univ : Finset I).powersetCard r).filter (fun A => A ⊆ S i) =
        (S i).powersetCard r := by
      ext A
      simp [Finset.mem_powersetCard, and_comm]
    rw [hset, Finset.card_powersetCard, ht i]
  simp [hinner]

lemma sum_degR_sq {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (S : Fin m → Finset I) (r : ℕ) :
    ∑ A ∈ (Finset.univ : Finset I).powersetCard r, (degR S A) ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m, (S i ∩ S j).card.choose r := by
  classical
  unfold degR
  have hsq : ∀ A : Finset I,
      ((Finset.univ.filter fun i : Fin m => A ⊆ S i).card) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, if A ⊆ S i ∩ S j then 1 else 0 := by
    intro A
    rw [sq, Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : A ⊆ S i <;> by_cases hj : A ⊆ S j <;>
      simp [Finset.subset_inter_iff, hi, hj]
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  have hset : ((Finset.univ : Finset I).powersetCard r).filter (fun A => A ⊆ S i ∩ S j) =
      (S i ∩ S j).powersetCard r := by
    ext A
    simp [Finset.mem_powersetCard, and_comm]
  rw [hset, Finset.card_powersetCard]

lemma sum_degR_sq_le {I : Type*} [Fintype I] [DecidableEq I] {m t d : ℕ}
    (S : Fin m → Finset I) (ht : ∀ i, (S i).card = t)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d) (r : ℕ) :
    ∑ A ∈ (Finset.univ : Finset I).powersetCard r, (degR S A) ^ 2 ≤
      m * t.choose r + m * (m - 1) * d.choose r := by
  classical
  rw [sum_degR_sq]
  have hrow : ∀ i : Fin m,
      ∑ j : Fin m, (S i ∩ S j).card.choose r ≤ t.choose r + (m - 1) * d.choose r := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine Nat.add_le_add (by rw [Finset.inter_self, ht i]) ?_
    calc
      ∑ j ∈ Finset.univ.erase i, (S i ∩ S j).card.choose r
          ≤ ∑ _j ∈ Finset.univ.erase i, d.choose r :=
            Finset.sum_le_sum fun j hj =>
              Nat.choose_le_choose r (hpair (Finset.ne_of_mem_erase hj).symm)
      _ = (Finset.univ.erase i).card * d.choose r := by simp
      _ = (m - 1) * d.choose r := by simp [Finset.card_erase_of_mem]
  calc
    ∑ i : Fin m, ∑ j : Fin m, (S i ∩ S j).card.choose r
        ≤ ∑ _i : Fin m, (t.choose r + (m - 1) * d.choose r) :=
          Finset.sum_le_sum fun i _ => hrow i
    _ = m * (t.choose r + (m - 1) * d.choose r) := by simp
    _ = m * t.choose r + m * (m - 1) * d.choose r := by ring

/-- Exact finite-set variance identity over `ℚ`:
`∑_{x ∈ s} (f x - (∑ f) / |s|)^2 = ∑_{x ∈ s} (f x)^2 - (∑ f)^2 / |s|`. -/
lemma finset_variance_eq {α : Type*} (s : Finset α) (f : α → ℚ) (hs : (s.card : ℚ) ≠ 0) :
    ∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℚ)) ^ 2 =
      (∑ x ∈ s, (f x) ^ 2) - (∑ y ∈ s, f y) ^ 2 / (s.card : ℚ) := by
  set S1 : ℚ := ∑ y ∈ s, f y
  set N : ℚ := (s.card : ℚ)
  set μ : ℚ := S1 / N
  have h1 : ∑ x ∈ s, (f x - μ) ^ 2 =
      (∑ x ∈ s, (f x) ^ 2) - 2 * μ * (∑ x ∈ s, f x) + N * μ ^ 2 := by
    have hexp : ∀ x ∈ s, (f x - μ) ^ 2 = (f x) ^ 2 - 2 * μ * f x + μ ^ 2 := fun x _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  have hμN : μ * N = S1 := div_mul_cancel₀ S1 hs
  have hNμ2 : N * μ ^ 2 = S1 ^ 2 / N := by
    dsimp [μ]; field_simp [hs]
  have h2μS1 : 2 * μ * S1 = 2 * (S1 ^ 2 / N) := by
    dsimp [μ]; field_simp [hs]
  change (∑ x ∈ s, (f x) ^ 2) - 2 * μ * S1 + N * μ ^ 2 =
    (∑ x ∈ s, (f x) ^ 2) - S1 ^ 2 / N
  rw [hNμ2, h2μS1]
  ring

/-- **Universal `r`-Subset Co-Occurrence Variance Bound.**
For ANY finite universe `I` (`r ≤ |I|`), ANY `m` blocks `S : Fin m → Finset I` of size `t` with
pairwise intersection `≤ d`, the sum of squared deviations of `degR S A` from the mean
`μ_r = m * C(t, r) / C(n, r)` is bounded above by:
`m * (C(t, r) - C(d, r)) + m^2 * (C(d, r) - C(t, r)^2 / C(n, r))`. -/
theorem r_subset_cooccurrence_variance_bound {I : Type*} [Fintype I] [DecidableEq I]
    {m t d r : ℕ} (hr : r ≤ Fintype.card I)
    (S : Fin m → Finset I) (ht : ∀ i, (S i).card = t)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d) :
    let N : ℚ := ((Fintype.card I).choose r : ℚ)
    let ct : ℚ := (t.choose r : ℚ)
    let cd : ℚ := (d.choose r : ℚ)
    ∑ A ∈ (Finset.univ : Finset I).powersetCard r,
        ((degR S A : ℚ) - (m : ℚ) * ct / N) ^ 2 ≤
      (m : ℚ) * (ct - cd) + (m : ℚ) ^ 2 * (cd - ct ^ 2 / N) := by
  set s := (Finset.univ : Finset I).powersetCard r
  have hscard : s.card = (Fintype.card I).choose r := by
    simp [s, Finset.card_powersetCard]
  have hNpos : (0 : ℚ) < ((Fintype.card I).choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos hr
  have hsne : (s.card : ℚ) ≠ 0 := by rw [hscard]; exact hNpos.ne'
  have hsum1 : ∑ A ∈ s, (degR S A : ℚ) = (m : ℚ) * (t.choose r : ℚ) := by
    exact_mod_cast sum_degR S ht r
  have hvar := finset_variance_eq s (fun A => (degR S A : ℚ)) hsne
  rw [hsum1, hscard] at hvar
  dsimp only
  rw [hvar]
  have hsum2_nat := sum_degR_sq_le S ht hpair r
  have hsum2 : ∑ A ∈ s, (degR S A : ℚ) ^ 2 ≤
      (m : ℚ) * (t.choose r : ℚ) + (m : ℚ) * ((m : ℚ) - 1) * (d.choose r : ℚ) := by
    rcases m with _ | m'
    · simp [degR]
    · have hcast : ((∑ A ∈ s, (degR S A) ^ 2 : ℕ) : ℚ) ≤
          (((m' + 1) * t.choose r + (m' + 1) * (m' + 1 - 1) * d.choose r : ℕ) : ℚ) := by
        exact_mod_cast hsum2_nat
      simp only [Nat.add_sub_cancel] at hcast
      push_cast at hcast ⊢
      linarith
  have hident :
      (m : ℚ) * (t.choose r : ℚ) + (m : ℚ) * ((m : ℚ) - 1) * (d.choose r : ℚ) -
          ((m : ℚ) * (t.choose r : ℚ)) ^ 2 / ((Fintype.card I).choose r : ℚ) =
      (m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) +
        (m : ℚ) ^ 2 * ((d.choose r : ℚ) - (t.choose r : ℚ) ^ 2 / ((Fintype.card I).choose r : ℚ)) := by
    ring
  linarith

/-- Mean-squared-deviation (`RMS²`) form of `r_subset_cooccurrence_variance_bound`. -/
theorem r_subset_mean_sq_dev_le {I : Type*} [Fintype I] [DecidableEq I]
    {m t d r : ℕ} (hr : r ≤ Fintype.card I)
    (S : Fin m → Finset I) (ht : ∀ i, (S i).card = t)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d)
    (B : ℚ)
    (hcert : (m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) * ((Fintype.card I).choose r : ℚ) +
        (m : ℚ) ^ 2 * ((d.choose r : ℚ) * ((Fintype.card I).choose r : ℚ) -
          (t.choose r : ℚ) ^ 2) ≤
      B ^ 2 * ((Fintype.card I).choose r : ℚ) ^ 2) :
    (∑ A ∈ (Finset.univ : Finset I).powersetCard r,
        ((degR S A : ℚ) - (m : ℚ) * (t.choose r : ℚ) / ((Fintype.card I).choose r : ℚ)) ^ 2) /
      ((Fintype.card I).choose r : ℚ) ≤ B ^ 2 := by
  have hNpos : (0 : ℚ) < ((Fintype.card I).choose r : ℚ) := by
    exact_mod_cast Nat.choose_pos hr
  have hvar := r_subset_cooccurrence_variance_bound hr S ht hpair
  dsimp only at hvar
  rw [div_le_iff₀ hNpos]
  have hrhs_le : (m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) +
      (m : ℚ) ^ 2 * ((d.choose r : ℚ) - (t.choose r : ℚ) ^ 2 / ((Fintype.card I).choose r : ℚ)) ≤
      B ^ 2 * ((Fintype.card I).choose r : ℚ) := by
    have hmul : ((m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) +
        (m : ℚ) ^ 2 * ((d.choose r : ℚ) - (t.choose r : ℚ) ^ 2 / ((Fintype.card I).choose r : ℚ))) *
        ((Fintype.card I).choose r : ℚ) ≤
        (B ^ 2 * ((Fintype.card I).choose r : ℚ)) * ((Fintype.card I).choose r : ℚ) := by
      have hne := hNpos.ne'
      have hrew : ((m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) +
          (m : ℚ) ^ 2 * ((d.choose r : ℚ) - (t.choose r : ℚ) ^ 2 / ((Fintype.card I).choose r : ℚ))) *
          ((Fintype.card I).choose r : ℚ) =
          (m : ℚ) * ((t.choose r : ℚ) - (d.choose r : ℚ)) * ((Fintype.card I).choose r : ℚ) +
          (m : ℚ) ^ 2 * ((d.choose r : ℚ) * ((Fintype.card I).choose r : ℚ) - (t.choose r : ℚ) ^ 2) := by
        field_simp [hne]
      rw [hrew]
      linarith
    exact le_of_mul_le_mul_right hmul hNpos
  exact hvar.trans hrhs_le

/-- Chebyshev outlier-tuple cardinality bound for `r`-subsets deviating from `μ_r` by at least `Δ`. -/
theorem outlier_r_subsets_card_le {I : Type*} [Fintype I] [DecidableEq I]
    {m t d r : ℕ} (hr : r ≤ Fintype.card I)
    (S : Fin m → Finset I) (ht : ∀ i, (S i).card = t)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d)
    (Δ : ℚ) (hΔ : 0 < Δ) :
    let N : ℚ := ((Fintype.card I).choose r : ℚ)
    let ct : ℚ := (t.choose r : ℚ)
    let cd : ℚ := (d.choose r : ℚ)
    let outliers := ((Finset.univ : Finset I).powersetCard r).filter fun A =>
      Δ ≤ |(degR S A : ℚ) - (m : ℚ) * ct / N|
    (outliers.card : ℚ) * Δ ^ 2 ≤
      (m : ℚ) * (ct - cd) + (m : ℚ) ^ 2 * (cd - ct ^ 2 / N) := by
  dsimp only
  set N : ℚ := ((Fintype.card I).choose r : ℚ)
  set ct : ℚ := (t.choose r : ℚ)
  set cd : ℚ := (d.choose r : ℚ)
  set s := (Finset.univ : Finset I).powersetCard r
  set outliers := s.filter fun A => Δ ≤ |(degR S A : ℚ) - (m : ℚ) * ct / N|
  have h1 : (outliers.card : ℚ) * Δ ^ 2 ≤
      ∑ A ∈ outliers, ((degR S A : ℚ) - (m : ℚ) * ct / N) ^ 2 := by
    calc
      (outliers.card : ℚ) * Δ ^ 2 = ∑ _A ∈ outliers, Δ ^ 2 := by simp
      _ ≤ ∑ A ∈ outliers, ((degR S A : ℚ) - (m : ℚ) * ct / N) ^ 2 := by
          refine Finset.sum_le_sum fun A hA => ?_
          have hge : Δ ≤ |(degR S A : ℚ) - (m : ℚ) * ct / N| := (Finset.mem_filter.mp hA).2
          have hsq : Δ ^ 2 ≤ |(degR S A : ℚ) - (m : ℚ) * ct / N| ^ 2 :=
            pow_le_pow_left₀ hΔ.le hge 2
          rwa [sq_abs] at hsq
  have h2 : ∑ A ∈ outliers, ((degR S A : ℚ) - (m : ℚ) * ct / N) ^ 2 ≤
      ∑ A ∈ s, ((degR S A : ℚ) - (m : ℚ) * ct / N) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact (h1.trans h2).trans (r_subset_cooccurrence_variance_bound hr S ht hpair)

/-! ### Part 2: Exact-`t` Agreement Fraction Theorem (Untruncated Families) -/

/-- **Total Excess Agreement Bound for Untruncated Families (`|S i| ≥ t`, pairwise `≤ d`).**
Every family of `m` blocks of size `≥ t` in a universe of size `n` with pairwise overlap `≤ d`
satisfies `E^2 + (2 m t - n) E ≤ m^2 (n d - t^2) + m n (t - d)` where `E = ∑_i (|S i| - t)`. -/
theorem exact_agreement_excess_bound {I : Type*} [Fintype I] [DecidableEq I]
    {m t d : ℕ} (S : Fin m → Finset I)
    (ht : ∀ i, t ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d) :
    let n : ℚ := (Fintype.card I : ℚ)
    let E : ℚ := ((∑ i : Fin m, ((S i).card - t) : ℕ) : ℚ)
    E ^ 2 + (2 * (m : ℚ) * (t : ℚ) - n) * E ≤
      (m : ℚ) ^ 2 * (n * (d : ℚ) - (t : ℚ) ^ 2) + (m : ℚ) * n * ((t : ℚ) - (d : ℚ)) := by
  classical
  set n : ℚ := (Fintype.card I : ℚ)
  set E : ℚ := ((∑ i : Fin m, ((S i).card - t) : ℕ) : ℚ)
  let deg1 : I → ℕ := fun x => (Finset.univ.filter fun i : Fin m => x ∈ S i).card
  have hT_nat : ∑ x : I, deg1 x = ∑ i : Fin m, (S i).card := by
    simp_rw [deg1, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    have : Finset.univ.filter (fun x : I => x ∈ S i) = S i := by ext x; simp
    rw [this]
  have hT_split : (∑ i : Fin m, ((S i).card : ℚ)) = (m : ℚ) * (t : ℚ) + E := by
    have hnat : ∑ i : Fin m, (S i).card = m * t + ∑ i : Fin m, ((S i).card - t) := by
      have : ∑ i : Fin m, (S i).card = ∑ i : Fin m, (t + ((S i).card - t)) :=
        Finset.sum_congr rfl fun i _ => (Nat.add_sub_of_le (ht i)).symm
      rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    dsimp [E]
    exact_mod_cast hnat
  have hsq_nat : ∑ x : I, (deg1 x) ^ 2 ≤ (∑ i : Fin m, (S i).card) + m * (m - 1) * d := by
    have hexp : ∑ x : I, (deg1 x) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (S i ∩ S j).card := by
      have hsq : ∀ x : I, (deg1 x) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, if x ∈ S i ∩ S j then 1 else 0 := by
        intro x
        dsimp [deg1]
        rw [sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hi : x ∈ S i <;> by_cases hj : x ∈ S j <;> simp [Finset.mem_inter, hi, hj]
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.card_filter]
      have : Finset.univ.filter (fun x : I => x ∈ S i ∩ S j) = S i ∩ S j := by ext x; simp
      rw [this]
    rw [hexp]
    have hrow : ∀ i : Fin m, ∑ j : Fin m, (S i ∩ S j).card ≤ (S i).card + (m - 1) * d := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      refine Nat.add_le_add (by rw [Finset.inter_self]) ?_
      calc
        ∑ j ∈ Finset.univ.erase i, (S i ∩ S j).card
            ≤ ∑ _j ∈ Finset.univ.erase i, d :=
              Finset.sum_le_sum fun j hj => hpair (Finset.ne_of_mem_erase hj).symm
        _ = (Finset.univ.erase i).card * d := by simp
        _ = (m - 1) * d := by simp [Finset.card_erase_of_mem]
    calc
      ∑ i : Fin m, ∑ j : Fin m, (S i ∩ S j).card
          ≤ ∑ i : Fin m, ((S i).card + (m - 1) * d) := Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin m, (S i).card) + m * (m - 1) * d := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_assoc]
  -- Cauchy–Schwarz: `(∑ deg1 x)^2 ≤ n * ∑ (deg1 x)^2`.
  have hcs : (∑ x : I, (deg1 x : ℚ)) ^ 2 ≤ n * (∑ x : I, (deg1 x : ℚ) ^ 2) := by
    have hnn : (0 : ℚ) ≤ ∑ x : I, ∑ y : I, ((deg1 x : ℚ) - (deg1 y : ℚ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x : I, ∑ y : I, ((deg1 x : ℚ) - (deg1 y : ℚ)) ^ 2 =
        2 * n * (∑ x : I, (deg1 x : ℚ) ^ 2) - 2 * (∑ x : I, (deg1 x : ℚ)) ^ 2 := by
      have hterm : ∀ x y : I, ((deg1 x : ℚ) - (deg1 y : ℚ)) ^ 2 =
          (deg1 x : ℚ) ^ 2 - 2 * (deg1 x : ℚ) * (deg1 y : ℚ) + (deg1 y : ℚ) ^ 2 := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hcross : ∑ x : I, ∑ y : I, 2 * (deg1 x : ℚ) * (deg1 y : ℚ) =
          2 * (∑ x : I, (deg1 x : ℚ)) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by ring
      rw [hcross, ← Finset.mul_sum]
      dsimp [n]; ring
    linarith
  have hT_eq : ∑ x : I, (deg1 x : ℚ) = (m : ℚ) * (t : ℚ) + E := by
    have hc : ∑ x : I, (deg1 x : ℚ) = ∑ i : Fin m, ((S i).card : ℚ) := by exact_mod_cast hT_nat
    exact hc.trans hT_split
  have hsq_Q : ∑ x : I, (deg1 x : ℚ) ^ 2 ≤
      ((m : ℚ) * (t : ℚ) + E) + (m : ℚ) * ((m : ℚ) - 1) * (d : ℚ) := by
    rcases m with _ | m'
    · simp [deg1, E]
    · have hcast : ((∑ x : I, (deg1 x) ^ 2 : ℕ) : ℚ) ≤
          (((∑ i : Fin (m' + 1), (S i).card) + (m' + 1) * (m' + 1 - 1) * d : ℕ) : ℚ) := by
        exact_mod_cast hsq_nat
      simp only [Nat.add_sub_cancel] at hcast
      push_cast at hcast hT_split ⊢
      linarith
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hcomb : ((m : ℚ) * (t : ℚ) + E) ^ 2 ≤
      n * (((m : ℚ) * (t : ℚ) + E) + (m : ℚ) * ((m : ℚ) - 1) * (d : ℚ)) := by
    rw [hT_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq_Q hn0)
  dsimp only
  nlinarith

/-- **Exact-`t` Agreement Fraction Theorem.**
Every untruncated family `S : Fin m → Finset I` with `|S i| ≥ t`, pairwise overlap `≤ d`, and
`n < 2 m t` has at least `exactCount = #{i : |S i| = t}` blocks with **exact** agreement `t`,
satisfying
`(m - exactCount) * (2 m t - n) ≤ m^2 (n d - t^2) + m n (t - d)`. -/
theorem exact_agreement_fraction_bound {I : Type*} [Fintype I] [DecidableEq I]
    {m t d : ℕ} (S : Fin m → Finset I)
    (ht : ∀ i, t ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d)
    (hmt : (Fintype.card I : ℚ) < 2 * (m : ℚ) * (t : ℚ)) :
    let n : ℚ := (Fintype.card I : ℚ)
    let exactCount : ℕ := (Finset.univ.filter fun i : Fin m => (S i).card = t).card
    ((m - exactCount : ℕ) : ℚ) * (2 * (m : ℚ) * (t : ℚ) - n) ≤
      (m : ℚ) ^ 2 * (n * (d : ℚ) - (t : ℚ) ^ 2) + (m : ℚ) * n * ((t : ℚ) - (d : ℚ)) := by
  classical
  set n : ℚ := (Fintype.card I : ℚ)
  set exactSet := Finset.univ.filter fun i : Fin m => (S i).card = t
  set strictSet := Finset.univ.filter fun i : Fin m => t < (S i).card
  have hpart : exactSet.card + strictSet.card = m := by
    have hunion : exactSet ∪ strictSet = Finset.univ := by
      ext i
      simp only [exactSet, strictSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      have := ht i; omega
    have hdisj : Disjoint exactSet strictSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hstrict_le_E : strictSet.card ≤ ∑ i : Fin m, ((S i).card - t) := by
    calc
      strictSet.card = ∑ _i ∈ strictSet, 1 := by simp
      _ ≤ ∑ i ∈ strictSet, ((S i).card - t) :=
          Finset.sum_le_sum fun i hi => by
            have := (Finset.mem_filter.mp hi).2; omega
      _ ≤ ∑ i : Fin m, ((S i).card - t) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ strictSet)
  have hsub_eq : m - exactSet.card = strictSet.card := by omega
  have hE := exact_agreement_excess_bound S ht hpair
  dsimp only at hE ⊢
  have hstrictQ : ((m - exactSet.card : ℕ) : ℚ) ≤ ((∑ i : Fin m, ((S i).card - t) : ℕ) : ℚ) := by
    rw [hsub_eq]; exact_mod_cast hstrict_le_E
  have hpos : 0 < 2 * (m : ℚ) * (t : ℚ) - n := sub_pos.mpr hmt
  have hmul : ((m - exactSet.card : ℕ) : ℚ) * (2 * (m : ℚ) * (t : ℚ) - n) ≤
      ((∑ i : Fin m, ((S i).card - t) : ℕ) : ℚ) * (2 * (m : ℚ) * (t : ℚ) - n) :=
    mul_le_mul_of_nonneg_right hstrictQ hpos.le
  nlinarith [sq_nonneg ((∑ i : Fin m, ((S i).card - t) : ℕ) : ℚ)]

/-! ### Part 3: Production `n = 2³⁰` Quasirandomness & Exact-`t` Certificates -/

/-- Exact `choose` formulas for `r = 1, 2, 3` avoiding kernel evaluation of `2³⁰.choose 3`. -/
private lemma choose_one_rat (k : ℕ) : (k.choose 1 : ℚ) = (k : ℚ) := by
  simp [Nat.choose_one_right]

private lemma choose_two_rat (k : ℕ) : (k.choose 2 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  rcases k with _ | k'
  · simp
  · have h := Nat.choose_two_right (k' + 1)
    have heven : 2 ∣ (k' + 1) * k' := by
      simpa [mul_comm] using Nat.even_mul_succ_self k' |>.two_dvd
    have hmul : 2 * ((k' + 1).choose 2) = (k' + 1) * k' := by
      rw [h, Nat.add_sub_cancel]; exact Nat.mul_div_cancel' heven
    have hQ : (2 : ℚ) * (((k' + 1).choose 2 : ℕ) : ℚ) = ((k' + 1 : ℕ) : ℚ) * (k' : ℚ) := by
      exact_mod_cast hmul
    push_cast at hQ ⊢
    linarith

private lemma choose_three_rat (k : ℕ) (hk : 2 ≤ k) :
    (k.choose 3 : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 := by
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 2 := ⟨k - 2, by omega⟩
  induction u with
  | zero => norm_num
  | succ u ih =>
      rw [show u + 1 + 2 = (u + 2) + 1 by omega, Nat.choose_succ_succ]
      push_cast
      rw [ih (by omega), choose_two_rat]
      push_cast
      ring

/-- **Rate `1/8`, `J + 1`, `B₁ = 2³⁰` second-moment bounds (`r = 1, 2, 3`).**
For every family of `m = 2³⁰ + 1` blocks of size `t = 379,625,061` in a universe of size `2³⁰`
with pairwise intersections at most `d = 134,217,727` (the parameters of a hypothetical
over-budget rate-`1/8` list at the first error count past Johnson), the root-mean-square
deviations of the `r`-subset degrees are at most `17,558`, `8,779` and `5,223`. -/
theorem rate_eighth_B1_quasirandom_r1_r2_r3 {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 1073741825 → Finset I)
    (ht : ∀ i, (S i).card = 379625061)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 134217727) :
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 1,
        ((degR S A : ℚ) - (1073741825 : ℚ) * (379625061 : ℕ).choose 1 /
          ((Fintype.card I).choose 1 : ℚ)) ^ 2) / ((Fintype.card I).choose 1 : ℚ) ≤ 17558 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 2,
        ((degR S A : ℚ) - (1073741825 : ℚ) * (379625061 : ℕ).choose 2 /
          ((Fintype.card I).choose 2 : ℚ)) ^ 2) / ((Fintype.card I).choose 2 : ℚ) ≤ 8779 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 3,
        ((degR S A : ℚ) - (1073741825 : ℚ) * (379625061 : ℕ).choose 3 /
          ((Fintype.card I).choose 3 : ℚ)) ^ 2) / ((Fintype.card I).choose 3 : ℚ) ≤ 5223 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 17558 ?_
    rw [hcard, choose_one_rat, choose_one_rat, choose_one_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 8779 ?_
    rw [hcard, choose_two_rat, choose_two_rat, choose_two_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 5223 ?_
    rw [hcard, choose_three_rat 1073741824 (by norm_num),
      choose_three_rat 379625061 (by norm_num),
      choose_three_rat 134217727 (by norm_num)]
    norm_num

/-- **Rate `1/2`, `J + 1`, `B₂ = 2³¹` second-moment bounds (`r = 1, 2, 3`).**
For families of `2³¹ + 1` blocks of size `759,250,124` with pairwise intersections at most
`536,870,911`: `RMS(deg₁) ≤ 46,770`, `RMS(deg₂) ≤ 45,775`, `RMS(deg₃) ≤ 39,007`. -/
theorem rate_half_B2_quasirandom_r1_r2_r3 {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 2147483649 → Finset I)
    (ht : ∀ i, (S i).card = 759250124)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 536870911) :
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 1,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (759250124 : ℕ).choose 1 /
          ((Fintype.card I).choose 1 : ℚ)) ^ 2) / ((Fintype.card I).choose 1 : ℚ) ≤ 46770 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 2,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (759250124 : ℕ).choose 2 /
          ((Fintype.card I).choose 2 : ℚ)) ^ 2) / ((Fintype.card I).choose 2 : ℚ) ≤ 45775 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 3,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (759250124 : ℕ).choose 3 /
          ((Fintype.card I).choose 3 : ℚ)) ^ 2) / ((Fintype.card I).choose 3 : ℚ) ≤ 39007 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 46770 ?_
    rw [hcard, choose_one_rat, choose_one_rat, choose_one_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 45775 ?_
    rw [hcard, choose_two_rat, choose_two_rat, choose_two_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 39007 ?_
    rw [hcard, choose_three_rat 1073741824 (by norm_num),
      choose_three_rat 759250124 (by norm_num),
      choose_three_rat 536870911 (by norm_num)]
    norm_num

/-- **Rate `1/4`, `J + 1`, `B₂ = 2³¹` Quasirandomness (`r = 1, 2, 3`).**
Proves `RMS(deg₁) ≤ 69,512`, `RMS(deg₂) ≤ 47,768`, and `RMS(deg₃) ≤ 28,964`. -/
theorem rate_quarter_B2_quasirandom_r1_r2_r3 {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 2147483649 → Finset I)
    (ht : ∀ i, (S i).card = 536870910)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 268435455) :
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 1,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (536870910 : ℕ).choose 1 /
          ((Fintype.card I).choose 1 : ℚ)) ^ 2) / ((Fintype.card I).choose 1 : ℚ) ≤ 69512 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 2,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (536870910 : ℕ).choose 2 /
          ((Fintype.card I).choose 2 : ℚ)) ^ 2) / ((Fintype.card I).choose 2 : ℚ) ≤ 47768 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 3,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (536870910 : ℕ).choose 3 /
          ((Fintype.card I).choose 3 : ℚ)) ^ 2) / ((Fintype.card I).choose 3 : ℚ) ≤ 28964 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 69512 ?_
    rw [hcard, choose_one_rat, choose_one_rat, choose_one_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 47768 ?_
    rw [hcard, choose_two_rat, choose_two_rat, choose_two_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 28964 ?_
    rw [hcard, choose_three_rat 1073741824 (by norm_num),
      choose_three_rat 536870910 (by norm_num),
      choose_three_rat 268435455 (by norm_num)]
    norm_num

/-- **Rate `1/16`, `J + 1`, `B₂ = 2³¹` Quasirandomness (`r = 1, 2, 3`).**
Proves `RMS(deg₁) ≤ 50,499`, `RMS(deg₂) ≤ 15,598`, and `RMS(deg₃) ≤ 5,467`. -/
theorem rate_sixteenth_B2_quasirandom_r1_r2_r3 {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 2147483649 → Finset I)
    (ht : ∀ i, (S i).card = 268435453)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 67108863) :
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 1,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (268435453 : ℕ).choose 1 /
          ((Fintype.card I).choose 1 : ℚ)) ^ 2) / ((Fintype.card I).choose 1 : ℚ) ≤ 50499 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 2,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (268435453 : ℕ).choose 2 /
          ((Fintype.card I).choose 2 : ℚ)) ^ 2) / ((Fintype.card I).choose 2 : ℚ) ≤ 15598 ^ 2 ∧
    (∑ A ∈ (Finset.univ : Finset I).powersetCard 3,
        ((degR S A : ℚ) - (2147483649 : ℚ) * (268435453 : ℕ).choose 3 /
          ((Fintype.card I).choose 3 : ℚ)) ^ 2) / ((Fintype.card I).choose 3 : ℚ) ≤ 5467 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 50499 ?_
    rw [hcard, choose_one_rat, choose_one_rat, choose_one_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 15598 ?_
    rw [hcard, choose_two_rat, choose_two_rat, choose_two_rat]; norm_num
  · refine r_subset_mean_sq_dev_le (by omega) S ht hpair 5467 ?_
    rw [hcard, choose_three_rat 1073741824 (by norm_num),
      choose_three_rat 268435453 (by norm_num),
      choose_three_rat 67108863 (by norm_num)]
    norm_num

/-- Certificate form of `exact_agreement_fraction_bound`: a rational inequality on the
parameters gives a lower bound `p * m` on the number of blocks of size exactly `t`. Used for the
instances `1/2, B₂: 63.98%`, `1/8, B₁: 59.39%`, `1/2, B₁: 56.66%` below. -/
private lemma exact_t_fraction_of_cert {I : Type*} [Fintype I] [DecidableEq I]
    {m t d : ℕ} (S : Fin m → Finset I)
    (ht : ∀ i, t ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ d)
    (p : ℚ) (hmt : (Fintype.card I : ℚ) < 2 * (m : ℚ) * (t : ℚ))
    (hcert : (m : ℚ) ^ 2 * ((Fintype.card I : ℚ) * (d : ℚ) - (t : ℚ) ^ 2) +
        (m : ℚ) * (Fintype.card I : ℚ) * ((t : ℚ) - (d : ℚ)) ≤
      (1 - p) * (m : ℚ) * (2 * (m : ℚ) * (t : ℚ) - (Fintype.card I : ℚ))) :
    p * (m : ℚ) ≤ ((Finset.univ.filter fun i : Fin m => (S i).card = t).card : ℚ) := by
  have h := exact_agreement_fraction_bound S ht hpair hmt
  dsimp only at h
  set c := (Finset.univ.filter fun i : Fin m => (S i).card = t).card
  have hc_le : c ≤ m := by
    calc
      c ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by rw [Finset.card_univ, Fintype.card_fin]
  have hsub : ((m - c : ℕ) : ℚ) = (m : ℚ) - (c : ℚ) := Nat.cast_sub hc_le
  rw [hsub] at h
  have hpos : 0 < 2 * (m : ℚ) * (t : ℚ) - (Fintype.card I : ℚ) := sub_pos.mpr hmt
  have hle : ((m : ℚ) - (c : ℚ)) * (2 * (m : ℚ) * (t : ℚ) - (Fintype.card I : ℚ)) ≤
      ((1 - p) * (m : ℚ)) * (2 * (m : ℚ) * (t : ℚ) - (Fintype.card I : ℚ)) := h.trans hcert
  have hcancel := le_of_mul_le_mul_right hle hpos
  linarith

theorem rate_half_B2_exact_t_fraction {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 2147483649 → Finset I)
    (ht : ∀ i, 759250124 ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 536870911) :
    (6398 : ℚ) / 10000 * 2147483649 ≤
      ((Finset.univ.filter fun i : Fin 2147483649 => (S i).card = 759250124).card : ℚ) := by
  refine exact_t_fraction_of_cert S ht hpair ((6398 : ℚ) / 10000) ?_ ?_
  · rw [hcard]; norm_num
  · rw [hcard]; norm_num

theorem rate_eighth_B1_exact_t_fraction {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 1073741825 → Finset I)
    (ht : ∀ i, 379625061 ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 134217727) :
    (5939 : ℚ) / 10000 * 1073741825 ≤
      ((Finset.univ.filter fun i : Fin 1073741825 => (S i).card = 379625061).card : ℚ) := by
  refine exact_t_fraction_of_cert S ht hpair ((5939 : ℚ) / 10000) ?_ ?_
  · rw [hcard]; norm_num
  · rw [hcard]; norm_num

theorem rate_half_B1_exact_t_fraction {I : Type*} [Fintype I] [DecidableEq I]
    (hcard : Fintype.card I = 1073741824)
    (S : Fin 1073741825 → Finset I)
    (ht : ∀ i, 759250124 ≤ (S i).card)
    (hpair : Pairwise fun i j => (S i ∩ S j).card ≤ 536870911) :
    (5666 : ℚ) / 10000 * 1073741825 ≤
      ((Finset.univ.filter fun i : Fin 1073741825 => (S i).card = 759250124).card : ℚ) := by
  refine exact_t_fraction_of_cert S ht hpair ((5666 : ℚ) / 10000) ?_ ?_
  · rw [hcard]; norm_num
  · rw [hcard]; norm_num

end ProximityGap.ListQuasirandomConcentration

#print axioms ProximityGap.ListQuasirandomConcentration.r_subset_cooccurrence_variance_bound
#print axioms ProximityGap.ListQuasirandomConcentration.r_subset_mean_sq_dev_le
#print axioms ProximityGap.ListQuasirandomConcentration.outlier_r_subsets_card_le
#print axioms ProximityGap.ListQuasirandomConcentration.exact_agreement_excess_bound
#print axioms ProximityGap.ListQuasirandomConcentration.exact_agreement_fraction_bound
#print axioms ProximityGap.ListQuasirandomConcentration.rate_eighth_B1_quasirandom_r1_r2_r3
#print axioms ProximityGap.ListQuasirandomConcentration.rate_half_B2_quasirandom_r1_r2_r3
#print axioms ProximityGap.ListQuasirandomConcentration.rate_quarter_B2_quasirandom_r1_r2_r3
#print axioms ProximityGap.ListQuasirandomConcentration.rate_sixteenth_B2_quasirandom_r1_r2_r3
#print axioms ProximityGap.ListQuasirandomConcentration.rate_half_B2_exact_t_fraction
#print axioms ProximityGap.ListQuasirandomConcentration.rate_eighth_B1_exact_t_fraction
#print axioms ProximityGap.ListQuasirandomConcentration.rate_half_B1_exact_t_fraction
