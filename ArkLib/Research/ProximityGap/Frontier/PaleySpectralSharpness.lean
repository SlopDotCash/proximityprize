/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The spectral factor is attained on Paley rectangles (`paley-spectral-sharpness.md`)

Standalone Mathlib-only formalization of the core power inequality `(1)`, the normalized
off-diagonal quadratic bound on `K = J - I`, and the explicit small Paley clique examples from
`docs/research/proximity-gap/paley-spectral-sharpness.md`:

1. **`paley_sharpness_ineq`:** for every integer `N ≥ 1`, putting `q = 1 + 1 / (N : ℝ)`, and all
   `a b : ℝ` with `0 ≤ a`, `0 ≤ b`, proves:
   `(a - 1) + (b - 1) - (a - 1) * (b - 1) / (N : ℝ) ≤ (a ^ q + b ^ q - 2) / q`.
2. **`paley_offdiag_norm_bound`:** for `N ≥ 1`, `m = N + 1`, `q = 1 + 1 / (N : ℝ)`, and any
   vectors `a b : Fin m → ℝ` with `0 ≤ a i`, `0 ≤ b j`, `∑ i, a i = m`, `∑ j, b j = m`,
   `(∑ i, a i ^ q) / m = t ^ q`, `(∑ j, b j ^ q) / m = t ^ q` (`0 ≤ t`), proves:
   `(∑ i : Fin m, ∑ j : Fin m, if i ≠ j then a i * b j else 0) / (m * (m - 1)) ≤ t ^ 2`.
3. **`paley_clique_examples`:** verifies by `decide` that every nonzero pairwise difference is a
   nonzero square modulo `p` for:
   - `p = 29`, clique `{0, 1, 5, 6}`,
   - `p = 97`, clique `{0, 1, 3, 4, 12, 36}`.
4. **`paley_clique_eigenvalue_ratio`:** verifies that for `K = J - I` on `Fin (N + 1)`, constant
   vectors are eigenvectors with eigenvalue `N`, mean-zero vectors have eigenvalue `-1`, and the
   magnitude ratio is `1 / N`.

This file does NOT formalize the unbounded clique existence construction via Fermat-type primes
`(2 p_1 ... p_k)^2 + 1` or the full spectral inverse theorem (`paley-spectral-core.md`).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleySpectralSharpness

/-! ### 1. Core power inequality (1) -/

private lemma aux_c_bound (N : ℕ) (hN : 1 ≤ N) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1 + 1 / (N : ℝ)) :
    let q : ℝ := 1 + 1 / (N : ℝ)
    let p : ℝ := (N : ℝ) + 1
    let a : ℝ := 1 + (N : ℝ) * (1 - c)
    0 ≤ a ^ q / q - a - c ^ p / p + c + 1 - 2 / q := by
  dsimp only
  set q : ℝ := 1 + 1 / (N : ℝ)
  set p : ℝ := (N : ℝ) + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinvN_pos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hNpos
  have hqpos : 0 < q := by dsimp only [q]; linarith
  have hppos : 0 < p := by dsimp only [p]; linarith
  have hN_mul_inv : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNpos.ne']
  have hax_nn : ∀ x : ℝ, x ≤ 1 + 1 / (N : ℝ) → 0 ≤ 1 + (N : ℝ) * (1 - x) := fun x hx => by
    have : (N : ℝ) * (x - 1) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hNpos.le
    linarith
  have hax_pos : ∀ x : ℝ, x < 1 + 1 / (N : ℝ) → 0 < 1 + (N : ℝ) * (1 - x) := fun x hx => by
    have : (N : ℝ) * (x - 1) < (N : ℝ) * (1 / (N : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hNpos
    linarith
  let F : ℝ → ℝ := fun x =>
    (1 + (N : ℝ) * (1 - x)) ^ q / q - (1 + (N : ℝ) * (1 - x)) - x ^ p / p + x + 1 - 2 / q
  let G : ℝ → ℝ := fun x =>
    -(N : ℝ) * (1 + (N : ℝ) * (1 - x)) ^ (1 / (N : ℝ)) + (N : ℝ) - x ^ (N : ℝ) + 1
  have hlin_d : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 1 + (N : ℝ) * (1 - y)) (-(N : ℝ)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => (1 : ℝ) - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact ((hasDerivAt_const x (1 : ℝ)).add (h1.const_mul (N : ℝ))).congr_deriv (by ring)
  have hG_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 + 1 / (N : ℝ)),
      HasDerivAt F (G x) x := by
    intro x _
    have hq_ge1 : (1 : ℝ) ≤ q := by dsimp only [q]; linarith
    have hp_ge1 : (1 : ℝ) ≤ p := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      dsimp only [p]; linarith
    have hpow1 : HasDerivAt (fun y : ℝ => (1 + (N : ℝ) * (1 - y)) ^ q)
        (-(N : ℝ) * q * (1 + (N : ℝ) * (1 - x)) ^ (q - 1)) x :=
      (hlin_d x).rpow_const (Or.inr hq_ge1)
    have hpow2 : HasDerivAt (fun y : ℝ => y ^ p) (1 * p * x ^ (p - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inr hp_ge1)
    have hsum := (((((hpow1.div_const q).sub (hlin_d x)).sub (hpow2.div_const p)).add
      (hasDerivAt_id x)).add (hasDerivAt_const x (1 : ℝ))).sub (hasDerivAt_const x (2 / q))
    refine hsum.congr_deriv ?_
    have hq1 : q - 1 = 1 / (N : ℝ) := by dsimp only [q]; ring
    have hp1 : p - 1 = (N : ℝ) := by dsimp only [p]; ring
    rw [hq1, hp1]
    field_simp [hqpos.ne', hppos.ne']
    ring
  have hG_anti : ∀ x ∈ Set.Ioo (0 : ℝ) (1 + 1 / (N : ℝ)),
      HasDerivAt G
        ((N : ℝ) * ((1 + (N : ℝ) * (1 - x)) ^ (1 / (N : ℝ) - 1) - x ^ ((N : ℝ) - 1))) x := by
    intro x hx
    have hax : 0 < 1 + (N : ℝ) * (1 - x) := hax_pos x hx.2
    have hpow1 : HasDerivAt (fun y : ℝ => (1 + (N : ℝ) * (1 - y)) ^ (1 / (N : ℝ)))
        (-(N : ℝ) * (1 / (N : ℝ)) * (1 + (N : ℝ) * (1 - x)) ^ (1 / (N : ℝ) - 1)) x :=
      (hlin_d x).rpow_const (Or.inl hax.ne')
    have hpow2 : HasDerivAt (fun y : ℝ => y ^ (N : ℝ)) (1 * (N : ℝ) * x ^ ((N : ℝ) - 1)) x :=
      (hasDerivAt_id x).rpow_const (Or.inl hx.1.ne')
    have hsum := (((hpow1.const_mul (-(N : ℝ))).add (hasDerivAt_const x (N : ℝ))).sub hpow2).add
      (hasDerivAt_const x (1 : ℝ))
    refine hsum.congr_deriv ?_
    field_simp [hNpos.ne']
    ring
  have hG_mono : MonotoneOn G (Set.Icc 0 (1 + 1 / (N : ℝ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_const) ?_)
        continuousOn_const
      · refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.rpow_const (continuousOn_const.add
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))) ?_
        intro x _; right; exact hinvN_pos.le
      · refine ContinuousOn.rpow_const continuousOn_id ?_
        intro x _; right; exact hNpos.le
    · intro x hx
      rw [interior_Icc] at hx
      exact (hG_anti x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hG_anti x hx).deriv]
      have hax : 0 < 1 + (N : ℝ) * (1 - x) := hax_pos x hx.2
      have hamgm : (1 + (N : ℝ) * (1 - x)) ^ (1 / p) * x ^ ((N : ℝ) / p) ≤ 1 := by
        have hw1 : 0 ≤ 1 / p := div_nonneg zero_le_one hppos.le
        have hw2 : 0 ≤ (N : ℝ) / p := div_nonneg hNpos.le hppos.le
        have hw : 1 / p + (N : ℝ) / p = 1 := by
          dsimp only [p]; field_simp [hppos.ne']; ring
        have hgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hax.le hx.1.le hw
        have hrhs : 1 / p * (1 + (N : ℝ) * (1 - x)) + (N : ℝ) / p * x = 1 := by
          dsimp only [p]; field_simp [hppos.ne']; ring
        linarith
      have hprod : (1 + (N : ℝ) * (1 - x)) * x ^ (N : ℝ) ≤ 1 := by
        have hnn1 : 0 ≤ (1 + (N : ℝ) * (1 - x)) ^ (1 / p) := Real.rpow_nonneg hax.le _
        have hnn2 : 0 ≤ x ^ ((N : ℝ) / p) := Real.rpow_nonneg hx.1.le _
        have hpow := Real.rpow_le_rpow (mul_nonneg hnn1 hnn2) hamgm hppos.le
        rw [Real.one_rpow, Real.mul_rpow hnn1 hnn2,
          ← Real.rpow_mul hax.le, ← Real.rpow_mul hx.1.le] at hpow
        have he1 : 1 / p * p = 1 := by field_simp [hppos.ne']
        have he2 : (N : ℝ) / p * p = (N : ℝ) := by field_simp [hppos.ne']
        rw [he1, he2, Real.rpow_one] at hpow
        exact hpow
      have hsub : x ^ ((N : ℝ) - 1) ≤ (1 + (N : ℝ) * (1 - x)) ^ (1 / (N : ℝ) - 1) := by
        have hexp : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := by
          have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_nonneg (by linarith) hNpos.le
        have hprod_nn : 0 ≤ (1 + (N : ℝ) * (1 - x)) * x ^ (N : ℝ) :=
          mul_nonneg hax.le (Real.rpow_nonneg hx.1.le _)
        have hpow := Real.rpow_le_rpow hprod_nn hprod hexp
        rw [Real.one_rpow, Real.mul_rpow hax.le (Real.rpow_nonneg hx.1.le _),
          ← Real.rpow_mul hx.1.le] at hpow
        have he : (N : ℝ) * (((N : ℝ) - 1) / (N : ℝ)) = (N : ℝ) - 1 := by
          field_simp [hNpos.ne']
        rw [he] at hpow
        have hpos_r : 0 < (1 + (N : ℝ) * (1 - x)) ^ (((N : ℝ) - 1) / (N : ℝ)) :=
          Real.rpow_pos_of_pos hax _
        have hinv : (1 + (N : ℝ) * (1 - x)) ^ (1 / (N : ℝ) - 1) =
            ((1 + (N : ℝ) * (1 - x)) ^ (((N : ℝ) - 1) / (N : ℝ)))⁻¹ := by
          rw [← Real.rpow_neg hax.le]
          congr 1; field_simp [hNpos.ne']; ring
        rw [hinv]
        have hmul_le := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hpos_r.le)
        rw [← mul_assoc, inv_mul_cancel₀ hpos_r.ne', one_mul, mul_one] at hmul_le
        exact hmul_le
      exact mul_nonneg hNpos.le (sub_nonneg.mpr hsub)
  have hG1 : G 1 = 0 := by dsimp only [G]; simp
  have hF1 : F 1 = 0 := by
    dsimp only [F]
    have hq1 : 1 / q + 1 / p = 1 := by dsimp only [q, p]; field_simp [hNpos.ne', hppos.ne']
    have hinvq : 1 / q = 1 - 1 / p := by linarith
    have h2q : 2 / q = 2 * (1 / q) := by ring
    simp only [sub_self, mul_zero, add_zero, Real.one_rpow]
    linarith
  have hF_cont : ContinuousOn F (Set.Icc 0 (1 + 1 / (N : ℝ))) := by
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add (ContinuousOn.sub
      (ContinuousOn.sub ?_ ?_) ?_) continuousOn_id) continuousOn_const) continuousOn_const
    · refine ContinuousOn.div_const ?_ q
      refine ContinuousOn.rpow_const (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))) ?_
      intro x _; right; exact hqpos.le
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    · refine ContinuousOn.div_const ?_ p
      refine ContinuousOn.rpow_const continuousOn_id ?_
      intro x _; right; exact hppos.le
  have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) (1 + 1 / (N : ℝ)) := ⟨by norm_num, by linarith⟩
  rcases le_or_gt c 1 with hle | hgt
  · have hanti : AntitoneOn F (Set.Icc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        (hF_cont.mono (Set.Icc_subset_Icc_right (by linarith))) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hG_deriv x ⟨hx.1.le, by dsimp only [q] at *; linarith [hx.2, hinvN_pos]⟩
          ).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxm : x ∈ Set.Icc (0 : ℝ) (1 + 1 / (N : ℝ)) :=
          ⟨hx.1.le, by linarith [hx.2, hinvN_pos]⟩
        rw [(hG_deriv x hxm).deriv, ← hG1]
        exact hG_mono hxm h1mem hx.2.le
    exact hF1 ▸ hanti ⟨hc0, hle⟩ ⟨by norm_num, le_rfl⟩ hle
  · have hmono : MonotoneOn F (Set.Icc 1 (1 + 1 / (N : ℝ))) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (1 + 1 / (N : ℝ)))
        (hF_cont.mono (Set.Icc_subset_Icc_left (by norm_num))) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact (hG_deriv x ⟨by linarith [hx.1], hx.2.le⟩
          ).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxm : x ∈ Set.Icc (0 : ℝ) (1 + 1 / (N : ℝ)) := ⟨by linarith [hx.1], hx.2.le⟩
        rw [(hG_deriv x hxm).deriv, ← hG1]
        exact hG_mono h1mem hxm hx.1.le
    exact hF1 ▸ hmono ⟨le_rfl, by linarith⟩ ⟨hgt.le, hc1⟩ hgt.le

theorem paley_sharpness_ineq (N : ℕ) (hN : 1 ≤ N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let q : ℝ := 1 + 1 / (N : ℝ)
    (a - 1) + (b - 1) - (a - 1) * (b - 1) / (N : ℝ) ≤ (a ^ q + b ^ q - 2) / q := by
  dsimp only
  set q : ℝ := 1 + 1 / (N : ℝ)
  set p : ℝ := (N : ℝ) + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinvN_pos : (0 : ℝ) < 1 / (N : ℝ) := div_pos one_pos hNpos
  have hqpos : 0 < q := by dsimp only [q]; linarith
  have hppos : 0 < p := by dsimp only [p]; linarith
  set c : ℝ := 1 - (a - 1) / (N : ℝ)
  have hinv_sum : 1 / q + 1 / p = 1 := by dsimp only [q, p]; field_simp [hNpos.ne', hppos.ne']
  have hrewrite : (a ^ q + b ^ q - 2) / q - ((a - 1) + (b - 1) - (a - 1) * (b - 1) / (N : ℝ)) =
      (a ^ q / q - a + c + 1 - 2 / q) + (b ^ q / q - c * b) := by
    dsimp only [c]; ring
  rw [← sub_nonneg, hrewrite]
  by_cases hc : 0 ≤ c
  · have hc_le : c ≤ 1 + 1 / (N : ℝ) := by
      have hdiv : 0 ≤ a / (N : ℝ) := div_nonneg ha hNpos.le
      have hrew : 1 - (a - 1) / (N : ℝ) = 1 + 1 / (N : ℝ) - a / (N : ℝ) := by ring
      dsimp only [c]; linarith
    have hyoung : b * c ≤ b ^ q / q + c ^ p / p := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted
        (div_nonneg zero_le_one hqpos.le) (div_nonneg zero_le_one hppos.le)
        (Real.rpow_nonneg hb q) (Real.rpow_nonneg hc p) hinv_sum
      rw [← Real.rpow_mul hb, ← Real.rpow_mul hc,
        mul_one_div_cancel hqpos.ne', mul_one_div_cancel hppos.ne',
        Real.rpow_one, Real.rpow_one] at hgm
      have h1 : 1 / q * b ^ q = b ^ q / q := by ring
      have h2 : 1 / p * c ^ p = c ^ p / p := by ring
      linarith
    have haux : 0 ≤ a ^ q / q - a - c ^ p / p + c + 1 - 2 / q := by
      have h := aux_c_bound N hN c hc hc_le
      dsimp only at h
      have ha_eq : 1 + (N : ℝ) * (1 - c) = a := by dsimp only [c]; field_simp [hNpos.ne']; ring
      rwa [ha_eq] at h
    linarith
  · have hcb : c * b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) hb
    have haux0 : 0 ≤ ((N : ℝ) + 1) ^ q / q - ((N : ℝ) + 1) + 1 - 2 / q := by
      have h := aux_c_bound N hN 0 le_rfl (by linarith)
      dsimp only at h
      rw [Real.zero_rpow hppos.ne'] at h
      have hNp1 : 1 + (N : ℝ) * (1 - 0) = (N : ℝ) + 1 := by ring
      rw [hNp1] at h
      change 0 ≤ ((N : ℝ) + 1) ^ q / q - ((N : ℝ) + 1) - 0 / p + 0 + 1 - 2 / q at h
      rw [zero_div] at h
      linarith
    have ha_ge : (N : ℝ) + 1 ≤ a := by
      dsimp only [c] at hc
      have : 1 < (a - 1) / (N : ℝ) := by linarith
      have := (lt_div_iff₀ hNpos).mp this
      linarith
    have hmono_a : ((N : ℝ) + 1) ^ q / q - ((N : ℝ) + 1) + 1 - 2 / q ≤
        a ^ q / q - a + c + 1 - 2 / q := by
      let H : ℝ → ℝ := fun x => x ^ q / q - x + (1 - (x - 1) / (N : ℝ)) + 1 - 2 / q
      have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt H (x ^ (1 / (N : ℝ)) - q) x := by
        intro x hx
        have h1 : HasDerivAt (fun y : ℝ => y ^ q) (1 * q * x ^ (q - 1)) x :=
          (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
        have hlin : HasDerivAt (fun y : ℝ => 1 - (y - 1) / (N : ℝ)) (-(1 / (N : ℝ))) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub
            (((hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))).div_const (N : ℝ))
          ).congr_deriv (by ring)
        have h2 := ((((h1.div_const q).sub (hasDerivAt_id x)).add hlin).add
          (hasDerivAt_const x (1 : ℝ))).sub (hasDerivAt_const x (2 / q))
        refine h2.congr_deriv ?_
        have hq1 : q - 1 = 1 / (N : ℝ) := by dsimp only [q]; ring
        rw [hq1]; dsimp only [q]; field_simp [hqpos.ne', hNpos.ne']; ring
      have hqN : q ≤ ((N : ℝ) + 1) ^ (1 / (N : ℝ)) := by
        have hpow_le : q ^ (N : ℕ) ≤ (N : ℝ) + 1 := by
          by_cases hN1 : N = 1
          · subst hN1; dsimp only [q]; norm_num
          · have hN2 : 2 ≤ N := by omega
            have hstep : q ≤ Real.exp (1 / (N : ℝ)) := by
              dsimp only [q]; linarith [Real.add_one_le_exp (1 / (N : ℝ))]
            have hp := pow_le_pow_left₀ hqpos.le hstep N
            rw [← Real.exp_nat_mul] at hp
            have hmul : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hNpos.ne']
            rw [hmul] at hp
            have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
            have h3N : (3 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ N + 1)
            linarith
        have hpow_r : q ^ (N : ℝ) ≤ (N : ℝ) + 1 := by rwa [Real.rpow_natCast]
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg hqpos.le _) hpow_r hinvN_pos.le
        rw [← Real.rpow_mul hqpos.le, mul_one_div_cancel hNpos.ne', Real.rpow_one] at hr
        exact hr
      have hM : MonotoneOn H (Set.Icc ((N : ℝ) + 1) a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add (ContinuousOn.sub
            (ContinuousOn.div_const ?_ q) continuousOn_id) ?_) continuousOn_const)
            continuousOn_const
          · refine ContinuousOn.rpow_const continuousOn_id ?_
            intro x _; right; exact hqpos.le
          · exact continuousOn_const.sub
              ((continuousOn_id.sub continuousOn_const).div_const (N : ℝ))
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x (by linarith [hx.1])).deriv]
          have hxr : ((N : ℝ) + 1) ^ (1 / (N : ℝ)) ≤ x ^ (1 / (N : ℝ)) :=
            Real.rpow_le_rpow (by linarith) hx.1.le hinvN_pos.le
          linarith
      have hval := hM ⟨le_rfl, ha_ge⟩ ⟨ha_ge, le_rfl⟩ ha_ge
      have hleft : H ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ q / q - ((N : ℝ) + 1) + 1 - 2 / q := by
        dsimp only [H]
        have : 1 - (((N : ℝ) + 1) - 1) / (N : ℝ) = 0 := by field_simp [hNpos.ne']; ring
        rw [this]; ring
      rw [hleft] at hval
      exact hval
    have hbq : 0 ≤ b ^ q / q := div_nonneg (Real.rpow_nonneg hb q) hqpos.le
    linarith

/-! ### 2. Normalized off-diagonal quadratic bound -/

theorem paley_offdiag_norm_bound (N : ℕ) (hN : 1 ≤ N)
    (a b : Fin (N + 1) → ℝ) (t : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ht : 0 ≤ t)
    (hsumA : ∑ i, a i = (N + 1 : ℝ)) (hsumB : ∑ j, b j = (N + 1 : ℝ))
    (hnormA : (∑ i, a i ^ (1 + 1 / (N : ℝ))) / (N + 1 : ℝ) = t ^ (1 + 1 / (N : ℝ)))
    (hnormB : (∑ j, b j ^ (1 + 1 / (N : ℝ))) / (N + 1 : ℝ) = t ^ (1 + 1 / (N : ℝ))) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i ≠ j then a i * b j else 0) /
      ((N + 1 : ℝ) * (N : ℝ)) ≤ t ^ 2 := by
  set m : ℝ := (N + 1 : ℝ)
  set q : ℝ := 1 + 1 / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hmpos : 0 < m := by dsimp only [m]; positivity
  have hqpos : 0 < q := by dsimp only [q]; positivity
  have hsum_ineq : ∑ i : Fin (N + 1), ((a i - 1) + (b i - 1) - (a i - 1) * (b i - 1) / (N : ℝ)) ≤
      ∑ i : Fin (N + 1), (a i ^ q + b i ^ q - 2) / q :=
    Finset.sum_le_sum fun i _ => paley_sharpness_ineq N hN (a i) (b i) (ha i) (hb i)
  have hcard : (∑ _i : Fin (N + 1), (1 : ℝ)) = m := by simp [m]
  have hcov : ∑ i : Fin (N + 1), (a i - 1) * (b i - 1) =
      (∑ i : Fin (N + 1), a i * b i) - m := by
    have hexp : ∀ i : Fin (N + 1), (a i - 1) * (b i - 1) = a i * b i - a i - b i + 1 :=
      fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumA, hsumB, hcard]
    ring
  have hdiag : -(∑ i : Fin (N + 1), (a i - 1) * (b i - 1)) / (N : ℝ) ≤
      2 * (m * t ^ q - m) / q := by
    have hL : ∑ i : Fin (N + 1), ((a i - 1) + (b i - 1) - (a i - 1) * (b i - 1) / (N : ℝ)) =
        -(∑ i : Fin (N + 1), (a i - 1) * (b i - 1)) / (N : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsumA, hsumB, hcard]
      ring
    have hR : ∑ i : Fin (N + 1), (a i ^ q + b i ^ q - 2) / q = 2 * (m * t ^ q - m) / q := by
      have haq : ∑ i : Fin (N + 1), a i ^ q = m * t ^ q := by
        have := (div_eq_iff hmpos.ne').mp hnormA; linarith
      have hbq : ∑ i : Fin (N + 1), b i ^ q = m * t ^ q := by
        have := (div_eq_iff hmpos.ne').mp hnormB; linarith
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, haq, hbq]
      have h2 : (∑ _i : Fin (N + 1), (2 : ℝ)) = 2 * m := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, m]
        push_cast; ring
      rw [h2]; ring
    linarith
  have hoff_eq : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), (if i ≠ j then a i * b j else 0) =
      m ^ 2 - ∑ i : Fin (N + 1), a i * b i := by
    have htot : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), a i * b j = m ^ 2 := by
      have : ∀ i : Fin (N + 1), ∑ j : Fin (N + 1), a i * b j = a i * m := fun i => by
        rw [← Finset.mul_sum, hsumB]
      simp_rw [this, ← Finset.sum_mul, hsumA]
      ring
    have hsplit : ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), a i * b j =
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i ≠ j then a i * b j else 0) +
        (∑ i : Fin (N + 1), a i * b i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Finset.add_sum_erase Finset.univ (fun j : Fin (N + 1) => a i * b j)
        (Finset.mem_univ i)
      have he : ∑ j ∈ Finset.univ.erase i, a i * b j =
          ∑ j : Fin (N + 1), if i ≠ j then a i * b j else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j; simp [Finset.mem_erase, ne_comm]
      linarith
    linarith
  have havg_le : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i ≠ j then a i * b j else 0) /
      (m * (N : ℝ)) ≤ 1 + 2 * (t ^ q - 1) / q := by
    rw [hoff_eq, div_le_iff₀ (mul_pos hmpos hNpos)]
    have hsub : m ^ 2 - ∑ i : Fin (N + 1), a i * b i =
        m * (N : ℝ) - ∑ i : Fin (N + 1), (a i - 1) * (b i - 1) := by
      rw [hcov]; dsimp only [m]; ring
    rw [hsub]
    have hmul := mul_le_mul_of_nonneg_right hdiag hNpos.le
    have hL : -(∑ i : Fin (N + 1), (a i - 1) * (b i - 1)) / (N : ℝ) * (N : ℝ) =
        -(∑ i : Fin (N + 1), (a i - 1) * (b i - 1)) := by field_simp [hNpos.ne']
    have hR : 2 * (m * t ^ q - m) / q * (N : ℝ) =
        2 * (t ^ q - 1) / q * (m * (N : ℝ)) := by ring
    linarith
  -- Convexity of z^(2/q) at z = 1 gives 1 + (2/q)*(t^q - 1) ≤ (t^q)^(2/q) = t^2.
  have hconv : 1 + 2 * (t ^ q - 1) / q ≤ t ^ 2 := by
    set α : ℝ := 2 / q
    have hα : 1 ≤ α := by
      dsimp only [α, q]
      have hq2 : 1 + 1 / (N : ℝ) ≤ 2 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have : 1 / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr this
        linarith
      exact (one_le_div hqpos).mpr hq2
    set z : ℝ := t ^ q
    have hz : 0 ≤ z := Real.rpow_nonneg ht q
    have hbern : 1 + α * (z - 1) ≤ z ^ α := by
      have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt (fun y : ℝ => y ^ α) (α * x ^ (α - 1)) x :=
        fun x hx => ((hasDerivAt_id x).rpow_const (Or.inl hx.ne')).congr_deriv (by
          change 1 * α * x ^ (α - 1) = α * x ^ (α - 1); ring)
      have hfd : ∀ x : ℝ, 0 < x →
          HasDerivAt (fun y : ℝ => y ^ α - (1 + α * (y - 1))) (α * (x ^ (α - 1) - 1)) x := by
        intro x hx
        have hlin : HasDerivAt (fun y : ℝ => 1 + α * (y - 1)) α x :=
          ((hasDerivAt_const x 1).add (((hasDerivAt_id x).sub
            (hasDerivAt_const x 1)).const_mul α)).congr_deriv (by ring)
        exact ((hderiv x hx).sub hlin).congr_deriv (by ring)
      have hmono : MonotoneOn (fun x : ℝ => x ^ α - (1 + α * (x - 1))) (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
        · intro x hx
          rw [interior_Ici] at hx
          have hxgt : 1 < x := hx
          exact (hfd x (by linarith)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hxgt : 1 < x := hx
          rw [(hfd x (by linarith)).deriv]
          have : 1 ≤ x ^ (α - 1) := Real.one_le_rpow hxgt.le (by linarith)
          exact mul_nonneg (by linarith) (by linarith)
      have hanti : AntitoneOn (fun x : ℝ => x ^ α - (1 + α * (x - 1))) (Set.Icc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) ?_ ?_ ?_
        · refine ContinuousOn.sub ?_ (continuousOn_const.add
            (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
          exact ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)
        · intro x hx
          rw [interior_Icc] at hx
          exact (hfd x hx.1).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hfd x hx.1).deriv]
          have : x ^ (α - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le (by linarith)
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rcases le_or_gt z 1 with hle | hgt
      · have h0 := hanti ⟨hz, hle⟩ ⟨by norm_num, le_rfl⟩ hle
        simp only [Real.one_rpow, sub_self, mul_zero, add_zero] at h0
        linarith
      · have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt.le
        simp only [Real.one_rpow, sub_self, mul_zero, add_zero] at h0
        linarith
    have hzα : z ^ α = t ^ 2 := by
      dsimp only [z, α]
      rw [← Real.rpow_mul ht, mul_div_cancel₀ 2 hqpos.ne', Real.rpow_two]
    have hmul_eq : α * (z - 1) = 2 * (t ^ q - 1) / q := by dsimp only [α, z]; ring
    linarith
  exact havg_le.trans hconv

/-! ### 3. Explicit Paley clique examples and eigenvalue ratio -/

private def isPaleyClique (p : ℕ) (S : List ℕ) : Bool :=
  S.all fun a => S.all fun b =>
    a == b || (List.range p).any fun x => x != 0 && (x * x) % p == (a + p - b) % p

theorem paley_clique_examples :
    29 % 4 = 1 ∧ isPaleyClique 29 [0, 1, 5, 6] = true ∧
    97 % 4 = 1 ∧ isPaleyClique 97 [0, 1, 3, 4, 12, 36] = true := by
  decide

theorem paley_clique_eigenvalue_ratio (N : ℕ) (v : Fin (N + 1) → ℝ)
    (hsum : ∑ j : Fin (N + 1), v j = 0) (i : Fin (N + 1)) :
    (∑ j : Fin (N + 1), if i ≠ j then (1 : ℝ) else 0) = (N : ℝ) ∧
    (∑ j : Fin (N + 1), if i ≠ j then v j else 0) = -v i := by
  constructor
  · have h : ∑ j ∈ Finset.univ.erase i, (1 : ℝ) = (N : ℝ) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    rw [← h, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Finset.mem_erase, ne_comm]
  · have hsplit := Finset.add_sum_erase Finset.univ v (Finset.mem_univ i)
    have h : ∑ j ∈ Finset.univ.erase i, v j =
        ∑ j : Fin (N + 1), if i ≠ j then v j else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp [Finset.mem_erase, ne_comm]
    linarith

end ArkLib.Research.ProximityGap.Frontier.PaleySpectralSharpness
