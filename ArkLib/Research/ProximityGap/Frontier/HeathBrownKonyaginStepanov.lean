/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Heath-Brown–Konyagin (2000) Stepanov method for multiplicative subgroups

Self-contained, axiom-clean formalization of the Heath-Brown–Konyagin (2000) Stepanov polynomial
method over prime fields `ZMod p`, proving from scratch (zero external analytic axioms):

1. **Sparse-polynomial root multiplicity bound (`rootMultiplicity_le_support_card_sub_one`)**:
   Any nonzero `f : (ZMod p)[X]` with `f.natDegree < p` vanishes at any nonzero `a ≠ 0` to order
   at most `f.support.card - 1`.
2. **Heath-Brown–Konyagin linear independence (`hbk_poly_linearIndependent`)**:
   The monomial family `{X^(a + b * t) * (X + 1)^(c * t) : a < A, b < B, c < C}` is linearly
   independent over `ZMod p` whenever `1 ≤ B`, `A * B ≤ t`, and `(A - 1) + (B - 1) * t < p`.
3. **General 4-parameter Stepanov–HBK incidence inequalities (`hbk_stepanov_incidence_master_pairs`,
   `hbk_stepanov_incidence_master`)**:
   For any `1 ≤ t`, `k` coset-pair targets `(γ i, δ i)`, and `A, B, C, D ≥ 1` with `A * B ≤ t`,
   `(A - 1) + (B - 1) * t < p`, `D ≤ p`, and `k * D * (2 * A + D - 1) < 2 * A * B * C`,
   `D * #{z ≠ 0 : z + 1 ≠ 0 ∧ ∃ i, z^t = γ i ∧ (z + 1)^t = δ i} ≤ (A - 1) + (B + C - 2) * t`.
4. **Universal `k^(2/3) t^(2/3)` coset-incidence bound (`hbk_coset_incidence_bound`)**:
   Whenever `1 ≤ t`, `t^3 ≤ p^2`, and `1 ≤ k`,
   `(#{z ≠ 0 : (z + 1)^t = 1 ∧ ∃ i, z^t = γ i})^3 ≤ 64 * k^2 * t^2`.
   Concrete Proximity-Prize specialization (`hbk_production_mu2_30_single_coset_le`): for every
   prime `p ≥ 2^45` (covering production primes `p₁, p₂`) and every `c : ZMod p`, at most
   `2,595,717` elements `z ≠ 0` of `μ_{2^30} - 1` satisfy `z^(2^30) = c`, i.e. lie in any single
   coset of `μ_{2^30}` (the trivial bound is `2^30`, about `413.7` times larger).
5. **Additive energy bound (`hbk_additive_energy_bound`)**:
   For every multiplicative subgroup `H ≤ (ZMod p)ˣ` with `|H|^3 ≤ p^2`,
   `E_+(H)^2 ≤ 2809 * |H|^5` (i.e. `E_+(H) ≤ 53 * |H|^(5/2)`).
6. **Heath-Brown–Konyagin exponential-sum bound, the `p^(1/4) |H|^(3/8)` bound of
   [HBK00, Theorem 1] (`hbk_additive_charSum_bound`)**:
   For every multiplicative subgroup `H ≤ (ZMod p)ˣ` with `|H|^3 ≤ p^2` and every `a ≠ 0`,
   `‖∑ h : H, expAdd p (a * h)‖^8 ≤ 2809 * p^2 * |H|^3`, i.e.
   `|S| ≤ 2809^(1/8) * p^(1/4) * |H|^(3/8)`. This is nontrivial (`< |H|`) exactly when
   `|H| > 2809^(1/5) * p^(2/5)`, so it gives cancellation on `p^(2/5) ≪ |H| < p^(1/2)`, where the
   classical `√p` bound is trivial, and it is smaller than `√p` whenever `2809 * |H|^3 < p^2`.

## Scope

* Only the `p^(1/4) |H|^(3/8)` bound of [HBK00, Theorem 1] is formalized. The other bound of that
  theorem, `|S| ≪ p^(1/8) |H|^(5/8)` (nontrivial down to `|H| ≫ p^(1/3)`), is NOT proved here.
* The coset-incidence bound is proved under the uniform hypothesis `t^3 ≤ p^2`; for `t ≤ 64 * k^2`
  it is just the trivial bound `N ≤ t`.
* Everything is a statement about multiplicative subgroups of `ZMod p`. This file contains no link
  to Reed–Solomon codes, `mcaError`, or list sizes.
-/

set_option autoImplicit false
set_option linter.style.longLine false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

namespace ProximityGap.HeathBrownKonyaginStepanov

open Finset Polynomial

/-! ## 1. Sparse-polynomial root multiplicity bound -/

section SparseRootMultiplicity

variable {p : ℕ} [Fact p.Prime]

private theorem rootMultiplicity_eq_zero_of_ne {f : (ZMod p)[X]} {a : ZMod p}
    (hev : f.eval a ≠ 0) : f.rootMultiplicity a = 0 := by
  by_contra hne
  have hdvd : (X - C a) ^ 1 ∣ f :=
    (pow_dvd_pow _ (Nat.pos_of_ne_zero hne)).trans (Polynomial.pow_rootMultiplicity_dvd f a)
  rw [pow_one, Polynomial.dvd_iff_isRoot] at hdvd
  exact hev hdvd

private theorem rootMultiplicity_le_derivative_add_one {f : (ZMod p)[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree < p) (a : ZMod p) :
    f.rootMultiplicity a ≤ f.derivative.rootMultiplicity a + 1 := by
  set r := f.rootMultiplicity a
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · omega
  · have hdvd : (X - C a) ^ r ∣ f := Polynomial.pow_rootMultiplicity_dvd f a
    have hr_le : r ≤ f.natDegree := by
      have := Polynomial.natDegree_le_of_dvd hdvd hf
      simpa [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] using this
    have hr_lt : r < p := hr_le.trans_lt hdeg
    obtain ⟨h, hh⟩ := hdvd
    have hha : h.eval a ≠ 0 := by
      intro h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hdvd_succ : (X - C a) ^ (r + 1) ∣ f := ⟨q, by rw [hh, hq, pow_succ]; ring⟩
      have hle := (Polynomial.le_rootMultiplicity_iff hf).mpr hdvd_succ
      omega
    have hderiv : f.derivative = (X - C a) ^ (r - 1) *
        (C (r : ZMod p) * h + (X - C a) * h.derivative) := by
      rw [hh, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hpow : (X - C a) ^ r = (X - C a) ^ (r - 1) * (X - C a) := by
        rw [← pow_succ, Nat.sub_add_cancel hr_pos]
      conv_lhs => rw [hpow]
      ring
    have hr_ne0 : (r : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd_p
      have := Nat.le_of_dvd hr_pos hdvd_p
      omega
    have hderiv_ne : f.derivative ≠ 0 := by
      intro h0
      rw [hderiv] at h0
      have hsec0 : C (r : ZMod p) * h + (X - C a) * h.derivative = 0 :=
        (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero a))
      have hev := congrArg (Polynomial.eval a) hsec0
      simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero,
        eval_zero] at hev
      exact mul_ne_zero hr_ne0 hha hev
    have hle := (Polynomial.le_rootMultiplicity_iff hderiv_ne).mpr ⟨_, hderiv⟩
    omega

/-- **Sparse-polynomial root multiplicity bound (Hajós / Stepanov)**:
For every prime `p`, every nonzero `f : (ZMod p)[X]` with `f.natDegree < p`, and every nonzero
`a : ZMod p` (`a ≠ 0`), `f.rootMultiplicity a ≤ f.support.card - 1`. -/
theorem rootMultiplicity_le_support_card_sub_one {f : (ZMod p)[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree < p) {a : ZMod p} (ha : a ≠ 0) :
    f.rootMultiplicity a ≤ f.support.card - 1 := by
  suffices hmain : ∀ M : ℕ, ∀ f : (ZMod p)[X], f ≠ 0 → f.support.card = M → f.natDegree < p →
      f.rootMultiplicity a ≤ M - 1 from hmain f.support.card f hf rfl hdeg
  intro M
  induction M with
  | zero =>
    intro f hf hcard _
    exact absurd (Finset.card_eq_zero.mp hcard) (Polynomial.support_nonempty.mpr hf).ne_empty
  | succ m ih =>
    intro f hf hcard hdeg
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
      have hf_eq : f = Polynomial.monomial e (f.coeff e) := by
        ext k
        rw [Polynomial.coeff_monomial_apply]
        by_cases hk : e = k
        · subst hk; simp
        · simp only [hk, ↓reduceIte]
          by_contra hnz
          have hmem : k ∈ f.support := Polynomial.mem_support_iff.mpr hnz
          rw [he, Finset.mem_singleton] at hmem
          exact hk hmem.symm
      have hce : f.coeff e ≠ 0 :=
        Polynomial.mem_support_iff.mp (by rw [he]; exact Finset.mem_singleton_self e)
      have hev : f.eval a ≠ 0 := by
        rw [hf_eq, Polynomial.eval_monomial]; exact mul_ne_zero hce (pow_ne_zero e ha)
      rw [rootMultiplicity_eq_zero_of_ne hev]
    · have hne : f.support.Nonempty := Polynomial.support_nonempty.mpr hf
      set e₀ := f.support.min' hne
      have he₀_le : ∀ e ∈ f.support, e₀ ≤ e := fun e he => Finset.min'_le _ e he
      let g : (ZMod p)[X] := ∑ e ∈ f.support, Polynomial.monomial (e - e₀) (f.coeff e)
      have hg_coeff : ∀ k : ℕ, g.coeff k = f.coeff (k + e₀) := fun k => by
        dsimp [g]
        rw [Polynomial.finsetSum_coeff]
        by_cases hk : k + e₀ ∈ f.support
        · rw [Finset.sum_eq_single (k + e₀)]
          · rw [Nat.add_sub_cancel, Polynomial.coeff_monomial_same]
          · intro e he hne_e
            rw [Polynomial.coeff_monomial_apply]
            have := he₀_le e he
            simp [show e - e₀ ≠ k by omega]
          · intro h; exact absurd hk h
        · rw [Polynomial.notMem_support_iff.mp hk]
          refine Finset.sum_eq_zero fun e he => ?_
          rw [Polynomial.coeff_monomial_apply]
          have := he₀_le e he
          have hneq : e - e₀ ≠ k := fun heq => hk (by rwa [show k + e₀ = e by omega])
          simp [hneq]
      have hf_eq : f = X ^ e₀ * g := by
        ext k
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · rw [hg_coeff, Nat.sub_add_cancel hle]
        · by_contra hnz
          have := he₀_le k (Polynomial.mem_support_iff.mpr hnz)
          omega
      have hg_ne : g ≠ 0 := fun hg0 => hf (by rw [hf_eq, hg0, mul_zero])
      have hg_deg : g.natDegree < p := by
        have h1 : g.natDegree ≤ f.natDegree := by
          rw [hf_eq, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hg_ne]; omega
        exact h1.trans_lt hdeg
      have hmult_eq : f.rootMultiplicity a = g.rootMultiplicity a := by
        rw [hf_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hg_ne)]
        have hX0 : (X ^ e₀ : (ZMod p)[X]).rootMultiplicity a = 0 :=
          rootMultiplicity_eq_zero_of_ne (by simp [pow_ne_zero e₀ ha])
        rw [hX0, zero_add]
      have hg_supp : g.support = f.support.image (· - e₀) := by
        ext k
        simp only [Polynomial.mem_support_iff, hg_coeff, Finset.mem_image]
        exact ⟨fun hnz => ⟨k + e₀, hnz, Nat.add_sub_cancel k e₀⟩,
          fun ⟨e, he, hke⟩ => by
            have := he₀_le e (Polynomial.mem_support_iff.mpr he)
            rw [← hke, Nat.sub_add_cancel this]; exact he⟩
      have hg_card : g.support.card = m + 1 := by
        rw [hg_supp, Finset.card_image_of_injOn, hcard]
        intro e₁ h₁ e₂ h₂ heq
        dsimp only at heq
        have := he₀_le e₁ h₁; have := he₀_le e₂ h₂; omega
      have h0_mem : 0 ∈ g.support := by
        rw [hg_supp, Finset.mem_image]
        exact ⟨e₀, Finset.min'_mem _ hne, Nat.sub_self e₀⟩
      have hderiv_supp : g.derivative.support = (g.support.erase 0).image (· - 1) := by
        ext k
        simp only [Polynomial.mem_support_iff, Polynomial.coeff_derivative, Finset.mem_image,
          Finset.mem_erase]
        constructor
        · intro hnz
          exact ⟨k + 1, ⟨by omega, fun h0 => hnz (by rw [h0, zero_mul])⟩, Nat.add_sub_cancel k 1⟩
        · rintro ⟨e, ⟨he0, he_mem⟩, rfl⟩
          have he_pos : 1 ≤ e := by omega
          have he_lt_p : e < p :=
            (Polynomial.le_natDegree_of_mem_supp e (Polynomial.mem_support_iff.mpr he_mem)).trans_lt hg_deg
          rw [Nat.sub_add_cancel he_pos]
          refine mul_ne_zero he_mem ?_
          have hcast : ((e - 1 : ℕ) : ZMod p) + 1 = (e : ZMod p) := by
            calc ((e - 1 : ℕ) : ZMod p) + 1 = (((e - 1) + 1 : ℕ) : ZMod p) := by push_cast; rfl
              _ = (e : ZMod p) := by rw [Nat.sub_add_cancel he_pos]
          rw [hcast, Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have := Nat.le_of_dvd (by omega) hdvd; omega
      have hderiv_card : g.derivative.support.card = m := by
        rw [hderiv_supp, Finset.card_image_of_injOn, Finset.card_erase_of_mem h0_mem, hg_card]
        · omega
        · intro e₁ h₁ e₂ h₂ heq
          dsimp only at heq
          have := (Finset.mem_erase.mp h₁).1; have := (Finset.mem_erase.mp h₂).1; omega
      have hderiv_ne : g.derivative ≠ 0 := fun h0 => by
        rw [h0, Polynomial.support_zero, Finset.card_empty] at hderiv_card; omega
      have hderiv_deg : g.derivative.natDegree < p := by
        have hdeg_ne : g.natDegree ≠ 0 := fun hf0 =>
          hderiv_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, Polynomial.derivative_C])
        exact (Polynomial.natDegree_derivative_lt hdeg_ne).trans hg_deg
      have hih := ih g.derivative hderiv_ne hderiv_card hderiv_deg
      have hstep := rootMultiplicity_le_derivative_add_one hg_ne hg_deg a
      omega

end SparseRootMultiplicity

/-! ## 2. Heath-Brown–Konyagin linear independence of `{X^(a + b t) (X + 1)^(c t)}` -/

section LinearIndependence

variable {p : ℕ} [Fact p.Prime]

/-- **Heath-Brown–Konyagin linear independence (HBK 2000, Lemma 3)**:
If `1 ≤ B`, `A * B ≤ t`, and `(A - 1) + (B - 1) * t < p`, then the `A * B * C` polynomials
`X^(a + b * t) * (X + 1)^(c * t)` (`a < A, b < B, c < C`) are linearly independent over `ZMod p`. -/
theorem hbk_poly_linearIndependent {t A B C : ℕ} (hB : 1 ≤ B) (hAB : A * B ≤ t)
    (hdeg_lt : (A - 1) + (B - 1) * t < p)
    (lam : Fin A × Fin B × Fin C → ZMod p)
    (hzero : ∑ abc : Fin A × Fin B × Fin C,
        Polynomial.C (lam abc) * X ^ (abc.1.val + abc.2.1.val * t) *
          (X + 1) ^ (abc.2.2.val * t) = 0) :
    lam = 0 := by
  classical
  let f : Fin C → (ZMod p)[X] := fun c =>
    ∑ ab : Fin A × Fin B, Polynomial.C (lam (ab.1, ab.2, c)) * X ^ (ab.1.val + ab.2.val * t)
  have hAt : A ≤ t := (Nat.le_mul_of_pos_right A hB).trans hAB
  have hf_coeff : ∀ (c : Fin C) (a : Fin A) (b : Fin B),
      (f c).coeff (a.val + b.val * t) = lam (a, b, c) := fun c a b => by
    dsimp [f]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (a, b)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one]
    · intro ab _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hneq : a.val + b.val * t ≠ ab.1.val + ab.2.val * t := by
        intro heq; apply hne
        have h1 : ab.1.val = a.val := by
          have hmod := congrArg (· % t) heq
          simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (ab.1.isLt.trans_le hAt),
            Nat.mod_eq_of_lt (a.isLt.trans_le hAt)] at hmod
          exact hmod.symm
        have ht_pos : 0 < t := lt_of_le_of_lt (Nat.zero_le a.val) (a.isLt.trans_le hAt)
        exact Prod.ext (Fin.ext h1) (Fin.ext (by nlinarith))
      simp [hneq]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_c : ∑ c : Fin C, f c * (X + 1) ^ (c.val * t) = 0 := by
    rw [← hzero]
    let e : (Fin A × Fin B × Fin C) ≃ (Fin C × (Fin A × Fin B)) :=
      { toFun := fun x => (x.2.2, (x.1, x.2.1)), invFun := fun y => (y.2.1, (y.2.2, y.1)),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have hsplit : ∑ abc : Fin A × Fin B × Fin C,
          Polynomial.C (lam abc) * X ^ (abc.1.val + abc.2.1.val * t) * (X + 1) ^ (abc.2.2.val * t) =
        ∑ c : Fin C, ∑ ab : Fin A × Fin B,
          Polynomial.C (lam (ab.1, ab.2, c)) * X ^ (ab.1.val + ab.2.val * t) * (X + 1) ^ (c.val * t) :=
      (Fintype.sum_equiv e _ (fun y => Polynomial.C (lam (y.2.1, y.2.2, y.1)) *
        X ^ (y.2.1.val + y.2.2.val * t) * (X + 1) ^ (y.1.val * t)) (fun _ => rfl)).trans
        (Fintype.sum_prod_type _)
    rw [hsplit]
    exact Finset.sum_congr rfl fun c _ => by dsimp [f]; rw [Finset.sum_mul]
  have hf_supp : ∀ c : Fin C, (f c).support.card ≤ A * B := fun c => by
    have hsub : (f c).support ⊆ Finset.univ.image (fun ab : Fin A × Fin B => ab.1.val + ab.2.val * t) := by
      intro k hk
      rw [Polynomial.mem_support_iff] at hk
      dsimp [f] at hk
      rw [Polynomial.finsetSum_coeff] at hk
      obtain ⟨ab, _, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hab
      by_cases h : k = ab.1.val + ab.2.val * t
      · exact Finset.mem_image.mpr ⟨ab, Finset.mem_univ _, h.symm⟩
      · simp [h] at hab
    calc (f c).support.card ≤ (Finset.univ.image (fun ab : Fin A × Fin B => ab.1.val + ab.2.val * t)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin A × Fin B)).card := Finset.card_image_le
      _ = A * B := by simp
  have hf_deg : ∀ c : Fin C, (f c).natDegree < p := fun c => by
    dsimp [f]
    refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := (A - 1) + (B - 1) * t)
      fun ab _ => ?_).trans_lt hdeg_lt
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_X_pow]
    exact add_le_add (by omega) (Nat.mul_le_mul_right t (by omega))
  by_contra hlam
  have hex : ∃ c : Fin C, f c ≠ 0 := by
    by_contra hall; push Not at hall; apply hlam; funext ⟨a, b, c⟩
    have := hf_coeff c a b; rw [hall c, Polynomial.coeff_zero] at this; exact this.symm
  have hexN : ∃ n : ℕ, ∃ h : n < C, f ⟨n, h⟩ ≠ 0 := by obtain ⟨c, hc⟩ := hex; exact ⟨c.val, c.isLt, hc⟩
  set c₀ : ℕ := Nat.find hexN
  obtain ⟨hc₀_lt, hf₀_ne⟩ := Nat.find_spec hexN
  have hmin : ∀ c : Fin C, c.val < c₀ → f c = 0 := fun c hc => by
    by_contra hne; exact Nat.find_min hexN hc ⟨c.isLt, hne⟩
  have hfac : (X + 1 : (ZMod p)[X]) ^ (c₀ * t) *
      (f ⟨c₀, hc₀_lt⟩ + (X + 1) ^ t *
        ∑ c ∈ Finset.univ.filter (fun c : Fin C => c₀ < c.val),
          f c * (X + 1) ^ ((c.val - c₀ - 1) * t)) = 0 := by
    rw [← hsum_c, mul_add, ← mul_assoc, ← pow_add]
    have hsplit : ∑ c : Fin C, f c * (X + 1) ^ (c.val * t) =
        f ⟨c₀, hc₀_lt⟩ * (X + 1) ^ (c₀ * t) +
        ∑ c ∈ Finset.univ.filter (fun c : Fin C => c₀ < c.val), f c * (X + 1) ^ (c.val * t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨c₀, hc₀_lt⟩ : Fin C))]
      congr 1
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun c : Fin C => c₀ < c.val)
        (s₂ := Finset.univ.erase ⟨c₀, hc₀_lt⟩)]
      · intro c hc; rw [Finset.mem_erase]
        exact ⟨fun h => by rw [h] at hc; simp at hc, Finset.mem_univ _⟩
      · intro c hc hnot
        have hne : c ≠ ⟨c₀, hc₀_lt⟩ := (Finset.mem_erase.mp hc).1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have : c.val ≠ c₀ := fun h => hne (Fin.ext h)
        rw [hmin c (by omega), zero_mul]
    rw [hsplit]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hgt : c₀ < c.val := (Finset.mem_filter.mp hc).2
      have hexp : c₀ * t + t + (c.val - c₀ - 1) * t = c.val * t := by
        have : c₀ + 1 + (c.val - c₀ - 1) = c.val := by omega
        calc c₀ * t + t + (c.val - c₀ - 1) * t = (c₀ + 1 + (c.val - c₀ - 1)) * t := by ring
          _ = c.val * t := by rw [this]
      calc (X + 1 : (ZMod p)[X]) ^ (c₀ * t + t) * (f c * (X + 1) ^ ((c.val - c₀ - 1) * t))
          = f c * ((X + 1) ^ (c₀ * t + t) * (X + 1) ^ ((c.val - c₀ - 1) * t)) := by ring
        _ = f c * (X + 1) ^ (c.val * t) := by rw [← pow_add, hexp]
  have hX1_ne : (X + 1 : (ZMod p)[X]) ^ (c₀ * t) ≠ 0 := by
    rw [show (X + 1 : (ZMod p)[X]) = X - Polynomial.C (-1) by simp]
    exact pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hinner0 := (mul_eq_zero.mp hfac).resolve_left hX1_ne
  have hdvd : (X - Polynomial.C (-1 : ZMod p)) ^ t ∣ f ⟨c₀, hc₀_lt⟩ := by
    refine ⟨-(∑ c ∈ Finset.univ.filter (fun c : Fin C => c₀ < c.val),
        f c * (X + 1) ^ ((c.val - c₀ - 1) * t)), ?_⟩
    rw [show (X - Polynomial.C (-1 : ZMod p)) = X + 1 by simp]
    linear_combination hinner0
  have hmult_ge := (Polynomial.le_rootMultiplicity_iff hf₀_ne).mpr hdvd
  have hmult_le := rootMultiplicity_le_support_card_sub_one hf₀_ne (hf_deg _) (neg_ne_zero.mpr one_ne_zero)
  have hsupp_le := hf_supp ⟨c₀, hc₀_lt⟩
  have hsupp_pos : 1 ≤ (f ⟨c₀, hc₀_lt⟩).support.card :=
    Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hf₀_ne)
  have hcomb : t ≤ A * B - 1 := hmult_ge.trans (hmult_le.trans (Nat.sub_le_sub_right hsupp_le 1))
  have hAB_pos : 1 ≤ A * B := hsupp_pos.trans hsupp_le
  omega

end LinearIndependence

/-! ## 3. Differential operator `L(f) = X(X + 1) f'` and Stepanov–HBK master bounds -/

section StepanovMaster

variable {p : ℕ} [Fact p.Prime]

private theorem exists_ne_zero_ker_of_card_lt {K : Type*} [Field K] {α β : Type*}
    [Fintype α] [Fintype β] (f : (α → K) →ₗ[K] (β → K))
    (hcard : Fintype.card β < Fintype.card α) :
    ∃ v : α → K, v ≠ 0 ∧ f v = 0 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 : Module.finrank K (LinearMap.range f) ≤ Module.finrank K (β → K) := Submodule.finrank_le _
  rw [Module.finrank_pi] at h1 h2
  have hker_pos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  have hne_bot : LinearMap.ker f ≠ ⊥ := fun h => by rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_mem⟩

/-- The HBK differential operator `L_op f = X * (X + 1) * f.derivative`. -/
private noncomputable def hbkL (f : (ZMod p)[X]) : (ZMod p)[X] :=
  X * (X + 1) * f.derivative

private theorem hbkL_add (f g : (ZMod p)[X]) : hbkL (f + g) = hbkL f + hbkL g := by
  unfold hbkL; rw [Polynomial.derivative_add, mul_add]

private theorem hbkL_C_mul (c : ZMod p) (f : (ZMod p)[X]) :
    hbkL (Polynomial.C c * f) = Polynomial.C c * hbkL f := by
  unfold hbkL; rw [Polynomial.derivative_C_mul]; ring

private theorem hbkL_iter_add (m : ℕ) (f g : (ZMod p)[X]) :
    hbkL^[m] (f + g) = hbkL^[m] f + hbkL^[m] g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply]; rw [hbkL_add, ih]

private theorem hbkL_iter_zero (m : ℕ) : hbkL^[m] (0 : (ZMod p)[X]) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, hbkL, Polynomial.derivative_zero, mul_zero]

private theorem hbkL_iter_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X]) (m : ℕ) :
    hbkL^[m] (∑ i ∈ s, f i) = ∑ i ∈ s, hbkL^[m] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hbkL_iter_zero]
  | insert i s his ih => rw [Finset.sum_insert his, hbkL_iter_add, ih, Finset.sum_insert his]

private theorem hbkL_iter_C_mul (m : ℕ) (c : ZMod p) (f : (ZMod p)[X]) :
    hbkL^[m] (Polynomial.C c * f) = Polynomial.C c * hbkL^[m] f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply]; rw [hbkL_C_mul, ih]

/-- Recursive polynomial factor `Q_m(X)` satisfying
`hbkL^[m] (X^(a + b * t) * (X + 1)^(c * t)) = Q_m(X) * (X^(b * t) * (X + 1)^(c * t))`. -/
private noncomputable def hbkQ (t a b c : ℕ) : ℕ → (ZMod p)[X]
  | 0 => X ^ a
  | m + 1 =>
    X * (X + 1) * (hbkQ t a b c m).derivative +
      (Polynomial.C ((b * t : ℕ) : ZMod p) * (X + 1) +
        Polynomial.C ((c * t : ℕ) : ZMod p) * X) * hbkQ t a b c m

private theorem hbkL_iter_basis (t a b c m : ℕ) :
    hbkL^[m] (X ^ (a + b * t) * (X + 1) ^ (c * t) : (ZMod p)[X]) =
      hbkQ (p := p) t a b c m * (X ^ (b * t) * (X + 1) ^ (c * t)) := by
  induction m with
  | zero => simp only [Function.iterate_zero, id_eq, hbkQ, pow_add]; ring
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    set Q := hbkQ (p := p) t a b c m
    have hQsucc : hbkQ (p := p) t a b c (m + 1) =
        X * (X + 1) * Q.derivative +
          (C ((b * t : ℕ) : ZMod p) * (X + 1) + C ((c * t : ℕ) : ZMod p) * X) * Q := rfl
    rw [hQsucc]
    unfold hbkL
    rw [Polynomial.derivative_mul, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_X, mul_one,
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, mul_one]
    have hX_pow : X * (C ((b * t : ℕ) : ZMod p) * X ^ (b * t - 1)) =
        C ((b * t : ℕ) : ZMod p) * X ^ (b * t) := by
      rcases Nat.eq_zero_or_pos (b * t) with h0 | hpos
      · simp [h0]
      · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
    have hX1_pow : (X + 1) * (C ((c * t : ℕ) : ZMod p) * (X + 1) ^ (c * t - 1)) =
        C ((c * t : ℕ) : ZMod p) * (X + 1) ^ (c * t) := by
      rcases Nat.eq_zero_or_pos (c * t) with h0 | hpos
      · simp [h0]
      · rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hpos]
    calc X * (X + 1) *
            (Q.derivative * (X ^ (b * t) * (X + 1) ^ (c * t)) +
              Q * (C ((b * t : ℕ) : ZMod p) * X ^ (b * t - 1) * (X + 1) ^ (c * t) +
                X ^ (b * t) * (C ((c * t : ℕ) : ZMod p) * (X + 1) ^ (c * t - 1))))
        = X * (X + 1) * Q.derivative * (X ^ (b * t) * (X + 1) ^ (c * t)) +
          Q * ((X + 1) * (X * (C ((b * t : ℕ) : ZMod p) * X ^ (b * t - 1))) * (X + 1) ^ (c * t) +
            X * X ^ (b * t) * ((X + 1) * (C ((c * t : ℕ) : ZMod p) * (X + 1) ^ (c * t - 1)))) := by
          ring
      _ = _ := by rw [hX_pow, hX1_pow]; ring

private theorem hbkQ_natDegree_le (t a b c m : ℕ) :
    (hbkQ (p := p) t a b c m).natDegree ≤ a + m := by
  induction m with
  | zero => simp only [hbkQ, add_zero, Polynomial.natDegree_X_pow, le_refl]
  | succ m ih =>
    set Q := hbkQ (p := p) t a b c m
    have hQsucc : hbkQ (p := p) t a b c (m + 1) =
        X * (X + 1) * Q.derivative +
          (C ((b * t : ℕ) : ZMod p) * (X + 1) + C ((c * t : ℕ) : ZMod p) * X) * Q := rfl
    rw [hQsucc]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · by_cases h0 : Q.derivative = 0
      · simp [h0]
      · have hdeg_ne : Q.natDegree ≠ 0 := fun hf0 =>
          h0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hf0, Polynomial.derivative_C])
        have hd1 : Q.derivative.natDegree + 1 ≤ a + m := by
          have := Polynomial.natDegree_derivative_lt hdeg_ne; omega
        have hX2 : (X * (X + 1) : (ZMod p)[X]).natDegree ≤ 2 := by
          refine Polynomial.natDegree_mul_le.trans ?_
          have h1 : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          simp only [Polynomial.natDegree_X]; omega
        have := Polynomial.natDegree_mul_le (p := X * (X + 1)) (q := Q.derivative)
        omega
    · have hlin : (C ((b * t : ℕ) : ZMod p) * (X + 1) + C ((c * t : ℕ) : ZMod p) * X :
          (ZMod p)[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_add_le _ _).trans (by simp)))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have := Polynomial.natDegree_mul_le
        (p := C ((b * t : ℕ) : ZMod p) * (X + 1) + C ((c * t : ℕ) : ZMod p) * X) (q := Q)
      omega

private theorem hbkL_iter_pow_mul (z : ZMod p) (D : ℕ) (h : (ZMod p)[X]) :
    ∀ k ≤ D, ∃ R : (ZMod p)[X],
      hbkL^[k] ((X - C z) ^ D * h) =
        (X - C z) ^ (D - k) * C (D.descFactorial k : ZMod p) * (X * (X + 1)) ^ k * h +
          (X - C z) ^ (D - k + 1) * R := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨R, hR⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', hR, hbkL_add]
    set g : (ZMod p)[X] := X * (X + 1)
    have hsub1 : D - k = (D - (k + 1)) + 1 := by omega
    have hL1 : hbkL ((X - C z) ^ (D - k) * C (D.descFactorial k : ZMod p) * g ^ k * h) =
        (X - C z) ^ (D - (k + 1)) * C (D.descFactorial (k + 1) : ZMod p) * g ^ (k + 1) * h +
        (X - C z) ^ (D - (k + 1) + 1) * (g * (C (D.descFactorial k : ZMod p) * g ^ k * h).derivative) := by
      unfold hbkL
      rw [mul_assoc ((X - C z) ^ (D - k)), mul_assoc ((X - C z) ^ (D - k)),
        Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
      have hdesc : (D.descFactorial (k + 1) : ZMod p) =
          ((D - k : ℕ) : ZMod p) * (D.descFactorial k : ZMod p) := by
        rw [Nat.descFactorial_succ]; push_cast; ring
      rw [hdesc, Polynomial.C_mul, pow_succ' g k, show D - k - 1 = D - (k + 1) by omega, ← hsub1]
      dsimp [g]; ring
    have hL2 : ∃ R₂ : (ZMod p)[X],
        hbkL ((X - C z) ^ (D - k + 1) * R) = (X - C z) ^ (D - (k + 1) + 1) * R₂ := by
      refine ⟨g * (C ((D - k + 1 : ℕ) : ZMod p) * R + (X - C z) * R.derivative), ?_⟩
      unfold hbkL
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one,
        show D - k + 1 - 1 = D - k by omega, pow_succ (X - C z) (D - k), ← hsub1]
      dsimp [g]; ring
    obtain ⟨R₂, hR₂⟩ := hL2
    refine ⟨g * (C (D.descFactorial k : ZMod p) * g ^ k * h).derivative + R₂, ?_⟩
    rw [hL1, hR₂]; ring

private theorem pow_dvd_of_hbkL_iter_eval_zero {z : ZMod p} (hz0 : z ≠ 0) (hz1 : z + 1 ≠ 0)
    {D : ℕ} (hDp : D ≤ p) {f : (ZMod p)[X]}
    (hvan : ∀ m < D, (hbkL^[m] f).eval z = 0) :
    (X - C z) ^ D ∣ f := by
  induction D with
  | zero => simp
  | succ D ih =>
    obtain ⟨h, hh⟩ := ih (by omega) (fun m hm => hvan m (by omega))
    obtain ⟨R, hR⟩ := hbkL_iter_pow_mul z D h D le_rfl
    have hev0 : (hbkL^[D] f).eval z = 0 := hvan D (Nat.lt_succ_self D)
    rw [hh, hR, Nat.sub_self, pow_zero, one_mul, zero_add, pow_one, Nat.descFactorial_self] at hev0
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_sub, sub_self,
      zero_mul, add_zero] at hev0
    have hfac_ne : (D.factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have hdvd_fact : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
        intro n
        induction n with
        | zero =>
          intro h
          rw [Nat.factorial_zero] at h
          have h1 := Nat.le_of_dvd Nat.one_pos h
          have h2 := (Fact.out : p.Prime).two_le
          omega
        | succ n ih =>
          intro h
          rw [Nat.factorial_succ] at h
          rcases (Fact.out : p.Prime).dvd_mul.mp h with h1 | h2
          · exact Nat.le_of_dvd (Nat.succ_pos n) h1
          · exact (ih h2).trans (Nat.le_succ n)
      have hle : p ≤ D := hdvd_fact D hdvd
      omega
    have hh_eval : h.eval z = 0 :=
      (mul_eq_zero.mp hev0).resolve_left (mul_ne_zero hfac_ne (pow_ne_zero D (mul_ne_zero hz0 hz1)))
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hh_eval
    exact ⟨q, by rw [hh, hq, pow_succ]; ring⟩

/-- **General 4-parameter Stepanov–HBK master incidence inequality for `k` arbitrary coset pairs**:
For every prime `p`, every `t ≥ 1`, every `k` pairs of `t`-th power targets `γ, δ : Fin k → ZMod p`,
and every `A, B, C, D ≥ 1` with `A * B ≤ t`, `(A - 1) + (B - 1) * t < p`, `D ≤ p`, and
`k * D * (2 * A + D - 1) < 2 * A * B * C`:
`D * #{z ≠ 0 : z + 1 ≠ 0 ∧ ∃ i, z^t = γ i ∧ (z + 1)^t = δ i} ≤ (A - 1) + (B + C - 2) * t`. -/
theorem hbk_stepanov_incidence_master_pairs {t k A B C D : ℕ}
    (_ht : 1 ≤ t) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAB : A * B ≤ t) (hdeg_lt : (A - 1) + (B - 1) * t < p) (hDp : D ≤ p)
    (hdim : k * D * (2 * A + D - 1) < 2 * A * B * C)
    (γ δ : Fin k → ZMod p) :
    D * (Finset.univ.filter fun z : ZMod p =>
          z ≠ 0 ∧ z + 1 ≠ 0 ∧ ∃ i, z ^ t = γ i ∧ (z + 1) ^ t = δ i).card ≤
      (A - 1) + (B + C - 2) * t := by
  classical
  let EqIdx := (i : Fin k) × (m : Fin D) × Fin (A + m.val)
  let evalMap : (Fin A × Fin B × Fin C → ZMod p) →ₗ[ZMod p] (EqIdx → ZMod p) :=
    { toFun := fun lam idx =>
        ∑ abc : Fin A × Fin B × Fin C,
          lam abc * (hbkQ (p := p) t abc.1.val abc.2.1.val abc.2.2.val idx.2.1.val).coeff idx.2.2.val *
            (γ idx.1) ^ abc.2.1.val * (δ idx.1) ^ abc.2.2.val
      map_add' := fun u v => by
        funext idx; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r u => by
        funext idx; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hcard_eq : 2 * Fintype.card EqIdx = k * D * (2 * A + D - 1) := by
    simp only [EqIdx, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
      mul_comm 2 k, mul_assoc, mul_assoc k D]
    congr 1
    have hsum_fin : ∀ n : ℕ, 1 ≤ n → 2 * ∑ m : Fin n, (A + m.val) = n * (2 * A + n - 1) := by
      intro n hn
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · simp
        · have h1 := ih hn_pos
          simp only [Fin.val_castSucc, Fin.val_last]
          zify [show 1 ≤ 2 * A + n by omega, show 1 ≤ 2 * A + (n + 1) by omega] at h1 ⊢
          linarith
    exact hsum_fin D hD
  have hcard_lt : Fintype.card EqIdx < Fintype.card (Fin A × Fin B × Fin C) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hmul : 2 * (A * (B * C)) = 2 * A * B * C := by ring
    omega
  obtain ⟨lam, hlam_ne, hlam_ker⟩ := exists_ne_zero_ker_of_card_lt evalMap hcard_lt
  let Φ : (ZMod p)[X] := ∑ abc : Fin A × Fin B × Fin C,
    Polynomial.C (lam abc) * X ^ (abc.1.val + abc.2.1.val * t) * (X + 1) ^ (abc.2.2.val * t)
  have hΦ_ne : Φ ≠ 0 := fun h0 => hlam_ne (hbk_poly_linearIndependent hB hAB hdeg_lt lam h0)
  have hΦ_deg : Φ.natDegree ≤ (A - 1) + (B + C - 2) * t := by
    refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := (A - 1) + (B + C - 2) * t)
      fun abc _ => ?_
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (Polynomial.C (lam abc) * X ^ (abc.1.val + abc.2.1.val * t)).natDegree ≤
        abc.1.val + abc.2.1.val * t :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow])
    have h2 : ((X + 1 : (ZMod p)[X]) ^ (abc.2.2.val * t)).natDegree ≤ abc.2.2.val * t := by
      have hx1 : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      have hmul := Nat.mul_le_mul_left (abc.2.2.val * t) hx1
      rw [mul_one] at hmul
      exact Polynomial.natDegree_pow_le.trans hmul
    have hbc : abc.2.1.val * t + abc.2.2.val * t ≤ (B + C - 2) * t := by
      rw [← add_mul]; exact Nat.mul_le_mul_right t (by omega)
    omega
  let S := Finset.univ.filter fun z : ZMod p =>
    z ≠ 0 ∧ z + 1 ≠ 0 ∧ ∃ i, z ^ t = γ i ∧ (z + 1) ^ t = δ i
  have hmult : ∀ z ∈ S, D ≤ Φ.rootMultiplicity z := fun z hz => by
    obtain ⟨hz0, hz1, i, hzt, hz1t⟩ := (Finset.mem_filter.mp hz).2
    refine (Polynomial.le_rootMultiplicity_iff hΦ_ne).mpr ?_
    refine pow_dvd_of_hbkL_iter_eval_zero hz0 hz1 hDp fun m hm => ?_
    have hL_eq : hbkL^[m] Φ = ∑ abc : Fin A × Fin B × Fin C,
        Polynomial.C (lam abc) *
          (hbkQ (p := p) t abc.1.val abc.2.1.val abc.2.2.val m *
            (X ^ (abc.2.1.val * t) * (X + 1) ^ (abc.2.2.val * t))) := by
      dsimp [Φ]; rw [hbkL_iter_sum]
      exact Finset.sum_congr rfl fun abc _ => by
        rw [mul_assoc (Polynomial.C (lam abc)), hbkL_iter_C_mul, hbkL_iter_basis]
    rw [hL_eq, Polynomial.eval_finsetSum]
    have hterm : ∀ abc : Fin A × Fin B × Fin C,
        (Polynomial.C (lam abc) *
          (hbkQ (p := p) t abc.1.val abc.2.1.val abc.2.2.val m *
            (X ^ (abc.2.1.val * t) * (X + 1) ^ (abc.2.2.val * t)))).eval z =
        (Polynomial.C (lam abc * (γ i) ^ abc.2.1.val * (δ i) ^ abc.2.2.val) *
          hbkQ (p := p) t abc.1.val abc.2.1.val abc.2.2.val m).eval z := fun abc => by
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
      rw [mul_comm abc.2.1.val t, pow_mul, hzt, mul_comm abc.2.2.val t, pow_mul, hz1t]; ring
    simp_rw [hterm, ← Polynomial.eval_finsetSum]
    set P : (ZMod p)[X] := ∑ abc : Fin A × Fin B × Fin C,
      Polynomial.C (lam abc * (γ i) ^ abc.2.1.val * (δ i) ^ abc.2.2.val) *
        hbkQ (p := p) t abc.1.val abc.2.1.val abc.2.2.val m
    have hP0 : P = 0 := by
      ext j
      rw [Polynomial.coeff_zero]; dsimp [P]; rw [Polynomial.finsetSum_coeff]
      by_cases hj : j < A + m
      · have hker := congrFun hlam_ker ⟨i, ⟨m, hm⟩, ⟨j, hj⟩⟩
        dsimp [evalMap] at hker
        rw [← hker]
        exact Finset.sum_congr rfl fun abc _ => by rw [Polynomial.coeff_C_mul]; ring
      · refine Finset.sum_eq_zero fun abc _ => ?_
        rw [Polynomial.coeff_C_mul]
        have := hbkQ_natDegree_le (p := p) t abc.1.val abc.2.1.val abc.2.2.val m
        have := abc.1.isLt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [hP0, Polynomial.eval_zero]
  have hsum_le : D * S.card ≤ ∑ z ∈ S, Φ.rootMultiplicity z := by
    calc D * S.card = ∑ _z ∈ S, D := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ z ∈ S, Φ.rootMultiplicity z := Finset.sum_le_sum hmult
  have htot_le : ∑ z ∈ S, Φ.rootMultiplicity z ≤ Φ.natDegree := by
    have hprod_dvd : (∏ z ∈ S, (X - Polynomial.C z) ^ Φ.rootMultiplicity z) ∣ Φ :=
      Finset.prod_dvd_of_coprime
        (fun z₁ _ z₂ _ hne => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))).pow)
        (fun z _ => Polynomial.pow_rootMultiplicity_dvd Φ z)
    have hdeg_prod : (∏ z ∈ S, (X - Polynomial.C z) ^ Φ.rootMultiplicity z).natDegree =
        ∑ z ∈ S, Φ.rootMultiplicity z := by
      rw [Polynomial.natDegree_prod _ _ fun z _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)]
      exact Finset.sum_congr rfl fun z _ => by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [← hdeg_prod]
    exact Polynomial.natDegree_le_of_dvd hprod_dvd hΦ_ne
  exact (hsum_le.trans htot_le).trans hΦ_deg

/-- **General 4-parameter Stepanov–Heath-Brown–Konyagin master incidence inequality**:
Specialization of `hbk_stepanov_incidence_master_pairs` to `δ ≡ 1` (`(z + 1)^t = 1`). -/
theorem hbk_stepanov_incidence_master {t k A B C D : ℕ}
    (ht : 1 ≤ t) (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hAB : A * B ≤ t) (hdeg_lt : (A - 1) + (B - 1) * t < p) (hDp : D ≤ p)
    (hdim : k * D * (2 * A + D - 1) < 2 * A * B * C)
    (γ : Fin k → ZMod p) :
    D * (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ ∃ i, z ^ t = γ i).card ≤
      (A - 1) + (B + C - 2) * t := by
  have h := hbk_stepanov_incidence_master_pairs ht hA hB hC hD hAB hdeg_lt hDp hdim γ (fun _ => 1)
  have heq : (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ ∃ i, z ^ t = γ i) =
      (Finset.univ.filter fun z : ZMod p =>
        z ≠ 0 ∧ z + 1 ≠ 0 ∧ ∃ i, z ^ t = γ i ∧ (z + 1) ^ t = (fun _ : Fin k => (1 : ZMod p)) i) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hz0, hz1t, i, hzt⟩
      have hz1 : z + 1 ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega : t ≠ 0)] at hz1t; exact zero_ne_one hz1t
      exact ⟨hz0, hz1, i, hzt, hz1t⟩
    · rintro ⟨hz0, _, i, hzt, hz1t⟩; exact ⟨hz0, hz1t, i, hzt⟩
  rwa [heq]

/-! ## 4. Universal `N^3 ≤ 64 * k^2 * t^2` coset-incidence bound & `μ_{2^30}` certificate -/

/-- **Universal Heath-Brown–Konyagin coset-incidence bound**:
For every prime `p`, every `1 ≤ t` with `t^3 ≤ p^2`, every `1 ≤ k`, and every `γ : Fin k → ZMod p`,
`(#{z ≠ 0 : (z + 1)^t = 1 ∧ ∃ i, z^t = γ i})^3 ≤ 64 * k^2 * t^2` (i.e. `N ≤ 4 * (k * t)^(2/3)`). -/
theorem hbk_coset_incidence_bound {t k : ℕ} (ht : 1 ≤ t) (htp : t ^ 3 ≤ p ^ 2) (hk : 1 ≤ k)
    (γ : Fin k → ZMod p) :
    (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ ∃ i, z ^ t = γ i).card ^ 3 ≤
      64 * k ^ 2 * t ^ 2 := by
  classical
  let S := Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ ∃ i, z ^ t = γ i
  have hS_le_t : S.card ≤ t := by
    have hpoly_ne : (X ^ t - 1 : (ZMod p)[X]) ≠ 0 := fun h0 => by
      have hdeg := congrArg Polynomial.natDegree h0
      rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    have hsub : S.image (· + 1) ⊆ (X ^ t - 1 : (ZMod p)[X]).roots.toFinset := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
      simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
      exact (Finset.mem_filter.mp hz).2.2.1
    calc S.card = (S.image (· + 1)).card := (Finset.card_image_of_injective S (add_left_injective 1)).symm
      _ ≤ (X ^ t - 1 : (ZMod p)[X]).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (X ^ t - 1 : (ZMod p)[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ t - 1 : (ZMod p)[X]).natDegree := Polynomial.card_roots' _
      _ = t := by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  by_cases htriv : t ≤ 64 * k ^ 2
  · calc S.card ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left hS_le_t 3
      _ = t * t ^ 2 := by ring
      _ ≤ (64 * k ^ 2) * t ^ 2 := Nat.mul_le_mul_right _ htriv
      _ = 64 * k ^ 2 * t ^ 2 := by ring
  · have hkt : 64 * k ^ 2 < t := not_le.mp htriv
    have ht65 : 65 ≤ t := by nlinarith
    have hexD : ∃ d : ℕ, t ^ 2 < k * d ^ 3 :=
      ⟨t + 1, lt_of_lt_of_le (by nlinarith : t ^ 2 < (t + 1) ^ 3) (Nat.le_mul_of_pos_left _ hk)⟩
    have hfind_pos : 0 < Nat.find hexD := by
      by_contra h0
      have hspec := Nat.find_spec hexD
      rw [show Nat.find hexD = 0 by omega] at hspec; simp at hspec
    let D : ℕ := Nat.find hexD - 1
    have hD_succ_gt : t ^ 2 < k * (D + 1) ^ 3 := by
      rw [show D + 1 = Nat.find hexD from Nat.sub_add_cancel hfind_pos]; exact Nat.find_spec hexD
    have hD_le : k * D ^ 3 ≤ t ^ 2 := not_lt.mp (Nat.find_min hexD (by dsimp [D]; omega))
    have hD16 : 16 ≤ D := by
      by_contra hlt
      have h1 : k * (D + 1) ^ 3 ≤ k * 16 ^ 3 := Nat.mul_le_mul_left k (Nat.pow_le_pow_left (by omega) 3)
      have h2 : k * 16 ^ 3 < t ^ 2 := by nlinarith
      omega
    have hD_le_t : D ≤ t := by
      by_contra hgt
      have h1 : (t + 1) ^ 3 ≤ k * D ^ 3 :=
        (Nat.pow_le_pow_left (by omega : t + 1 ≤ D) 3).trans (Nat.le_mul_of_pos_left _ hk)
      nlinarith
    let B : ℕ := t / D
    have hB4 : 4 ≤ B := by
      dsimp [B]; rw [Nat.le_div_iff_mul_le (by omega : 0 < D)]
      by_contra hgt
      have h1 : t ^ 3 < 64 * D ^ 3 := by
        calc t ^ 3 < (4 * D) ^ 3 := Nat.pow_lt_pow_left (not_le.mp hgt) (by decide)
          _ = 64 * D ^ 3 := by ring
      have h2 : 64 * D ^ 3 ≤ 64 * (k * D ^ 3) := Nat.mul_le_mul_left 64 (Nat.le_mul_of_pos_left _ hk)
      have h3 : 64 * (k * D ^ 3) ≤ 64 * t ^ 2 := Nat.mul_le_mul_left 64 hD_le
      nlinarith
    have hBD_le : B * D ≤ t := Nat.div_mul_le_self t D
    have ht_lt_B1D : t < (B + 1) * D := by
      have := Nat.lt_div_mul_add (a := t) (b := D) (by omega); dsimp [B]; linarith
    have ht_lt_D2 : t < D ^ 2 := by
      have hsq : t ^ 4 < k ^ 2 * (D + 1) ^ 6 := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ < (k * (D + 1) ^ 3) ^ 2 := Nat.pow_lt_pow_left hD_succ_gt (by decide)
          _ = k ^ 2 * (D + 1) ^ 6 := by ring
      have h64 : 64 * k ^ 2 * (D + 1) ^ 6 < t * (D + 1) ^ 6 :=
        Nat.mul_lt_mul_of_pos_right hkt (by positivity)
      have h1 : 64 * t ^ 3 < (D + 1) ^ 6 := by nlinarith
      have h2 : (D + 1) ^ 6 ≤ 64 * D ^ 6 := by
        calc (D + 1) ^ 6 ≤ (2 * D) ^ 6 := Nat.pow_le_pow_left (by omega) 6
          _ = 64 * D ^ 6 := by ring
      by_contra hge
      have : D ^ 6 ≤ t ^ 3 := by
        calc D ^ 6 = (D ^ 2) ^ 3 := by ring
          _ ≤ t ^ 3 := Nat.pow_le_pow_left (not_lt.mp hge) 3
      omega
    have hB_sq_lt_t : B ^ 2 < t := by
      have h1 : B ^ 2 * D ^ 2 ≤ t ^ 2 := by
        calc B ^ 2 * D ^ 2 = (B * D) ^ 2 := by ring
          _ ≤ t ^ 2 := Nat.pow_le_pow_left hBD_le 2
      have h2 : t ^ 2 < t * D ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left ht_lt_D2 (by omega)
      exact Nat.lt_of_mul_lt_mul_right (h1.trans_lt h2)
    have hBt_lt_p : B * t < p := by
      have hsq : (B * t) ^ 2 < p ^ 2 := by
        calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
          _ < t * t ^ 2 := Nat.mul_lt_mul_of_pos_right hB_sq_lt_t (by positivity)
          _ = t ^ 3 := by ring
          _ ≤ p ^ 2 := htp
      by_contra hge
      nlinarith [Nat.pow_le_pow_left (not_lt.mp hge) 2]
    have hdeg_lt : (D - 1) + (B - 1) * t < p := by
      have h1 : (B - 1) * t + t = B * t := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hDp : D ≤ p := by
      have : D ≤ B * t := by nlinarith
      omega
    let C : ℕ := (k * (3 * D - 1)) / (2 * B) + 1
    have hC_pos : 1 ≤ C := Nat.le_add_left 1 _
    have hdim : k * D * (2 * D + D - 1) < 2 * D * B * C := by
      have hmul : k * (3 * D - 1) < 2 * B * C := by
        dsimp [C]; have := Nat.lt_div_mul_add (a := k * (3 * D - 1)) (b := 2 * B) (by omega); linarith
      rw [show 2 * D + D - 1 = 3 * D - 1 by omega]; nlinarith
    have hmaster := hbk_stepanov_incidence_master (p := p) (t := t) (k := k)
      (A := D) (B := B) (C := C) (D := D) ht (by omega) (by omega) hC_pos (by omega)
      (by rwa [mul_comm]) hdeg_lt hDp hdim γ
    have h2BC : 2 * B * (C - 1) ≤ 3 * k * D := by
      have h1 : 2 * B * (C - 1) ≤ k * (3 * D - 1) := by dsimp [C]; exact Nat.mul_div_le _ _
      exact h1.trans (by calc k * (3 * D - 1) ≤ k * (3 * D) := Nat.mul_le_mul_left k (Nat.sub_le _ _)
        _ = 3 * k * D := by ring)
    have h8D : 8 * B * D ^ 2 * S.card ≤ 8 * B * D ^ 2 * (4 * k * D) := by
      have h1 : 2 * B * D * S.card ≤ 2 * B * D + 2 * B * (B - 1) * t + 3 * k * D * t := by
        have hsp : (B + C - 2) * t = (B - 1) * t + (C - 1) * t := by rw [← add_mul]; congr 1; omega
        rw [hsp] at hmaster
        have hm2 := Nat.mul_le_mul_left (2 * B) hmaster
        have hsub : 2 * B * (D - 1) ≤ 2 * B * D := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hc_t : 2 * B * ((C - 1) * t) ≤ 3 * k * D * t := by
          calc 2 * B * ((C - 1) * t) = (2 * B * (C - 1)) * t := by ring
            _ ≤ (3 * k * D) * t := Nat.mul_le_mul_right t h2BC
            _ = 3 * k * D * t := by ring
        nlinarith
      have h2 : 8 * B * D ^ 2 * S.card ≤
          8 * B * D ^ 2 + 8 * B * (B - 1) * D * t + 12 * k * D ^ 2 * t := by
        have := Nat.mul_le_mul_left (4 * D) h1; linarith
      have hterm1 : 8 * B * D ^ 2 ≤ B * k * D ^ 3 := by
        calc 8 * B * D ^ 2 = (B * D ^ 2) * 8 := by ring
          _ ≤ (B * D ^ 2) * (k * D) := Nat.mul_le_mul_left _ (by nlinarith)
          _ = B * k * D ^ 3 := by ring
      have hterm2 : 8 * B * (B - 1) * D * t ≤ 10 * B * k * D ^ 3 := by
        have ha : (B - 1) * D ≤ t := (Nat.mul_le_mul_right D (Nat.sub_le B 1)).trans hBD_le
        have hb : 8 * B * (B - 1) * D * t ≤ 8 * B * t ^ 2 := by
          calc 8 * B * (B - 1) * D * t = 8 * B * ((B - 1) * D) * t := by ring
            _ ≤ 8 * B * t * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (8 * B) ha)
            _ = 8 * B * t ^ 2 := by ring
        have hc : 8 * (D + 1) ^ 3 ≤ 10 * D ^ 3 := by nlinarith
        calc 8 * B * (B - 1) * D * t ≤ 8 * B * t ^ 2 := hb
          _ ≤ 8 * B * (k * (D + 1) ^ 3) := Nat.mul_le_mul_left (8 * B) hD_succ_gt.le
          _ = B * k * (8 * (D + 1) ^ 3) := by ring
          _ ≤ B * k * (10 * D ^ 3) := Nat.mul_le_mul_left (B * k) hc
          _ = 10 * B * k * D ^ 3 := by ring
      have hterm3 : 12 * k * D ^ 2 * t ≤ 15 * B * k * D ^ 3 := by
        calc 12 * k * D ^ 2 * t ≤ 12 * k * D ^ 2 * ((B + 1) * D) :=
              Nat.mul_le_mul_left _ ht_lt_B1D.le
          _ = (12 * (B + 1)) * (k * D ^ 3) := by ring
          _ ≤ (15 * B) * (k * D ^ 3) := Nat.mul_le_mul_right _ (by omega)
          _ = 15 * B * k * D ^ 3 := by ring
      calc 8 * B * D ^ 2 * S.card
          ≤ 8 * B * D ^ 2 + 8 * B * (B - 1) * D * t + 12 * k * D ^ 2 * t := h2
        _ ≤ B * k * D ^ 3 + 10 * B * k * D ^ 3 + 15 * B * k * D ^ 3 :=
            add_le_add (add_le_add hterm1 hterm2) hterm3
        _ = 26 * (B * k * D ^ 3) := by ring
        _ ≤ 32 * (B * k * D ^ 3) := Nat.mul_le_mul_right _ (by decide)
        _ = 8 * B * D ^ 2 * (4 * k * D) := by ring
    have hS_le : S.card ≤ 4 * k * D := Nat.le_of_mul_le_mul_left h8D (by positivity)
    calc S.card ^ 3 ≤ (4 * k * D) ^ 3 := Nat.pow_le_pow_left hS_le 3
      _ = 64 * k ^ 2 * (k * D ^ 3) := by ring
      _ ≤ 64 * k ^ 2 * t ^ 2 := Nat.mul_le_mul_left (64 * k ^ 2) hD_le

/-- **Concrete Proximity-Prize smooth-subgroup translation certificate (`t = 2^30`, `p ≥ 2^45`)**:
For EVERY prime `p ≥ 2^45` (covering both production primes `p₁, p₂`) and EVERY `c : ZMod p`,
at most `2,595,717` nonzero `z` satisfy `(z + 1)^(2^30) = 1` and `z^(2^30) = c`. When `2^30 ∣ p - 1`
and `c ≠ 0`, the set `{z | z^(2^30) = c}` is empty or a coset of `μ_{2^30}`, so this bounds the
number of elements of `μ_{2^30} - 1` in any single coset of `μ_{2^30}`
(the trivial bound is `2^30 = 1,073,741,824`, about `413.7` times larger). -/
theorem hbk_production_mu2_30_single_coset_le (hp : 2 ^ 45 ≤ p) (c : ZMod p) :
    (Finset.univ.filter fun z : ZMod p =>
        z ≠ 0 ∧ (z + 1) ^ (2 ^ 30) = 1 ∧ z ^ (2 ^ 30) = c).card ≤ 2595717 := by
  have h := hbk_stepanov_incidence_master (p := p) (t := 2 ^ 30) (k := 1)
    (A := 1154109) (B := 930) (C := 1862) (D := 1154109)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by decide) (fun _ => c)
  have hfilt : (Finset.univ.filter fun z : ZMod p =>
        z ≠ 0 ∧ (z + 1) ^ (2 ^ 30) = 1 ∧ ∃ _ : Fin 1, z ^ (2 ^ 30) = c) =
      (Finset.univ.filter fun z : ZMod p =>
        z ≠ 0 ∧ (z + 1) ^ (2 ^ 30) = 1 ∧ z ^ (2 ^ 30) = c) := by ext z; simp
  rw [hfilt] at h; omega

end StepanovMaster

/-! ## 5. Additive energy `E_+(H) ≤ 53 |H|^(5/2)` and HBK Theorem 1 exponential-sum bound -/

section EnergyAndCharSum

variable {p : ℕ} [Fact p.Prime]

/-- The additive energy `E_+(H) = #{(x, y, z, w) ∈ H^4 : x + y = z + w}` of a multiplicative
subgroup `H ≤ (ZMod p)ˣ`. -/
noncomputable def subgroupAdditiveEnergy (H : Subgroup (ZMod p)ˣ) [Fintype H] : ℕ := by
  let Hs : Finset (ZMod p) := Finset.univ.image fun h : H => ((h.1 : (ZMod p)ˣ) : ZMod p)
  exact (((Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card

/-- Standard additive character `e_p(x) = exp(2 π i x / p)` on `ZMod p`. -/
noncomputable def expAdd (p : ℕ) (x : ZMod p) : ℂ :=
  Complex.exp (2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ))

private theorem exists_antitone_equiv {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ) :
    ∃ e : Fin s.card ≃ s, ∀ i j : Fin s.card, i ≤ j → f (e j).1 ≤ f (e i).1 := by
  suffices h : ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∃ e : Fin n ≃ s, ∀ i j : Fin n, i ≤ j → f (e j).1 ≤ f (e i).1 from h s.card s rfl
  intro n
  induction n with
  | zero =>
    intro s hs
    have hempty : s = ∅ := Finset.card_eq_zero.mp hs
    have : IsEmpty s := ⟨fun ⟨a, ha⟩ => by rw [hempty] at ha; exact Finset.notMem_empty a ha⟩
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) s, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro s hs
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image s f (Finset.card_pos.mp (by omega))
    obtain ⟨e', he'⟩ := ih (s.erase m) (by rw [Finset.card_erase_of_mem hm_mem]; omega)
    let toF : Fin (n + 1) → s := fun i =>
      if h : i.val = 0 then ⟨m, hm_mem⟩
      else ⟨(e' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (e' ⟨i.val - 1, by omega⟩).2⟩
    have hinj : Function.Injective toF := by
      intro i j hij; dsimp [toF] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (hi.trans hj.symm)
      · exfalso
        have h1 : m = (e' ⟨j.val - 1, by omega⟩).1 := congrArg (Subtype.val : s → α) hij
        have h2 := (e' ⟨j.val - 1, by omega⟩).2
        rw [← h1] at h2; exact (Finset.mem_erase.mp h2).1 rfl
      · exfalso
        have h1 : (e' ⟨i.val - 1, by omega⟩).1 = m := congrArg (Subtype.val : s → α) hij
        have h2 := (e' ⟨i.val - 1, by omega⟩).2
        rw [h1] at h2; exact (Finset.mem_erase.mp h2).1 rfl
      · have h1 : e' ⟨i.val - 1, by omega⟩ = e' ⟨j.val - 1, by omega⟩ :=
          Subtype.ext (congrArg (Subtype.val : s → α) hij)
        have h2 := congrArg Fin.val (e'.injective h1)
        dsimp only at h2; exact Fin.ext (by omega)
    have hbij : Function.Bijective toF :=
      (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, by simp [hs]⟩
    refine ⟨Equiv.ofBijective toF hbij, fun i j hij => ?_⟩
    dsimp [Equiv.ofBijective, toF]
    split_ifs with hj hi hi
    · exact le_rfl
    · exfalso; have : i.val ≤ j.val := hij; omega
    · exact hm_max _ (Finset.mem_of_mem_erase (e' ⟨j.val - 1, by omega⟩).2)
    · exact he' ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ (by show i.val - 1 ≤ j.val - 1; omega)

private theorem rpow_neg_two_thirds_le_telescope (j : ℕ) :
    (((j + 1 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ ≤
      3 * ((j + 1 : ℝ) ^ ((1 : ℝ) / 3) - (j : ℝ) ^ ((1 : ℝ) / 3)) := by
  set u : ℝ := (j + 1 : ℝ) ^ ((1 : ℝ) / 3)
  set v : ℝ := (j : ℝ) ^ ((1 : ℝ) / 3)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hv_nn : 0 ≤ v := Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hv_le_u : v ≤ u := Real.rpow_le_rpow (Nat.cast_nonneg j) (by linarith) (by positivity)
  have hu3 : u ^ 3 = (j : ℝ) + 1 := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hv3 : v ^ 3 = (j : ℝ) := by
    dsimp [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]; norm_num
  have h1 : 1 ≤ (u - v) * (3 * u ^ 2) := by
    have hle : u ^ 2 + u * v + v ^ 2 ≤ 3 * u ^ 2 := by nlinarith
    have hfac : (u - v) * (u ^ 2 + u * v + v ^ 2) = 1 := by linear_combination hu3 - hv3
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hv_le_u)]
  rw [inv_eq_one_div, div_le_iff₀ (sq_pos_of_pos hu_pos)]; linarith

/-- **Heath-Brown–Konyagin additive energy bound**:
For every prime `p` and every multiplicative subgroup `H ≤ (ZMod p)ˣ` with `|H|^3 ≤ p^2`,
`E_+(H)^2 ≤ 2809 * |H|^5` (i.e. `E_+(H) ≤ 53 * |H|^(5/2)`). -/
theorem hbk_additive_energy_bound (H : Subgroup (ZMod p)ˣ) [Fintype H]
    (htp : (Fintype.card H) ^ 3 ≤ p ^ 2) :
    (subgroupAdditiveEnergy H) ^ 2 ≤ 2809 * (Fintype.card H) ^ 5 := by
  classical
  set t := Fintype.card H
  have ht_pos : 1 ≤ t := Fintype.card_pos
  have hmem_iff : ∀ u : (ZMod p)ˣ, u ∈ H ↔ ((u : (ZMod p)ˣ) : ZMod p) ^ t = 1 := by
    intro u
    constructor
    · intro hu
      exact congrArg (fun x : (ZMod p)ˣ => (x : ZMod p))
        (congrArg Subtype.val (pow_card_eq_one (x := (⟨u, hu⟩ : H))))
    · intro hpow
      have hpow_u : u ^ t = 1 := by ext; simpa using hpow
      let K : Subgroup (ZMod p)ˣ :=
        { carrier := {x : (ZMod p)ˣ | x ^ t = 1}
          mul_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, mul_pow] at hx hy ⊢; rw [hx, hy, one_mul]
          one_mem' := by simp
          inv_mem' := fun hx => by simp only [Set.mem_ofPred_eq, inv_pow] at hx ⊢; rw [hx, inv_one] }
      have hHK : H ≤ K := fun x hx => congrArg Subtype.val (pow_card_eq_one (x := (⟨x, hx⟩ : H)))
      have hpoly_ne : (X ^ t - 1 : (ZMod p)[X]) ≠ 0 := fun h0 => by
        have hdeg := congrArg Polynomial.natDegree h0
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg; omega
      have hK_card : Fintype.card K ≤ t := by
        have hsub : (Finset.univ.image fun x : K => ((x.1 : (ZMod p)ˣ) : ZMod p)) ⊆
            (X ^ t - 1 : (ZMod p)[X]).roots.toFinset := by
          intro y hy; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot]
          simp only [eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
          exact congrArg Units.val x.2
        calc Fintype.card K = (Finset.univ.image fun x : K => ((x.1 : (ZMod p)ˣ) : ZMod p)).card :=
              (Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Units.val_injective h))).symm
          _ ≤ (X ^ t - 1 : (ZMod p)[X]).roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ (X ^ t - 1 : (ZMod p)[X]).roots.card := Multiset.toFinset_card_le _
          _ ≤ (X ^ t - 1 : (ZMod p)[X]).natDegree := Polynomial.card_roots' _
          _ = t := by rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
      have hcard_eq : Fintype.card H = Fintype.card K :=
        le_antisymm (Fintype.card_le_of_injective (Set.inclusion hHK) (Set.inclusion_injective hHK)) hK_card
      have hHeqK : H = K := Subgroup.eq_of_le_of_card_ge hHK
        (by simpa [Nat.card_eq_fintype_card] using hcard_eq.ge)
      rw [hHeqK]; exact hpow_u
  let Hs : Finset (ZMod p) := Finset.univ.image fun h : H => ((h.1 : (ZMod p)ˣ) : ZMod p)
  have hHs_card : Hs.card = t := by
    dsimp [Hs]
    rw [Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (Units.val_injective h)),
      Finset.card_univ]
  have hHs_mem : ∀ x : ZMod p, x ∈ Hs ↔ x ^ t = 1 := fun x => by
    constructor
    · intro hx; obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hx; exact (hmem_iff h.1).mp h.2
    · intro hpow
      have hx0 : x ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega : t ≠ 0)] at hpow; exact zero_ne_one hpow
      exact Finset.mem_image.mpr ⟨⟨Units.mk0 x hx0, (hmem_iff _).mpr hpow⟩, Finset.mem_univ _, rfl⟩
  let r : ZMod p → ℕ := fun d => ((Hs ×ˢ Hs).filter fun xy => xy.1 - xy.2 = d).card
  have hE_eq : subgroupAdditiveEnergy H = ∑ d : ZMod p, r d ^ 2 := by
    unfold subgroupAdditiveEnergy
    dsimp only
    have hbij : (((Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs)).filter fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2).card =
        (((Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs)).filter fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2).card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.2.2, hq.1.1.2⟩⟩, by linear_combination hq.2⟩
      · intro q₁ _ q₂ _ h; simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2.2) (Prod.ext h.1.2 h.2.1)
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_product] at hq
        refine ⟨((q.1.1, q.2.2), (q.1.2, q.2.1)), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨⟨hq.1.1.1, hq.1.2.2⟩, ⟨hq.1.1.2, hq.1.2.1⟩⟩, by linear_combination hq.2⟩
    rw [hbij, Finset.card_eq_sum_card_fiberwise
      (s := ((Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs)).filter fun q => q.1.1 - q.1.2 = q.2.1 - q.2.2)
      (t := (Finset.univ : Finset (ZMod p))) (f := fun q => q.1.1 - q.1.2) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sq, ← Finset.card_product]; congr 1; ext q
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩, hd⟩; exact ⟨⟨⟨h1, h2⟩, hd⟩, ⟨⟨h3, h4⟩, heq.symm.trans hd⟩⟩
    · rintro ⟨⟨⟨h1, h2⟩, hd1⟩, ⟨⟨h3, h4⟩, hd2⟩⟩; exact ⟨⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hd1.trans hd2.symm⟩, hd1⟩
  have hr0 : r 0 = t := by
    dsimp [r]; rw [← hHs_card]
    refine Finset.card_bij (fun xy _ => xy.1)
      (fun _ hxy => (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1)
      (fun _ h₁ _ h₂ heq => Prod.ext heq ((sub_eq_zero.mp (Finset.mem_filter.mp h₁).2).symm.trans
        (heq.trans (sub_eq_zero.mp (Finset.mem_filter.mp h₂).2))))
      (fun x hx => ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hx⟩, sub_self x⟩, rfl⟩)
  let count : ZMod p → ℕ := fun γ =>
    (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ z ^ t = γ).card
  have hr_eq_count : ∀ d : ZMod p, d ≠ 0 → r d = count (d ^ t) := fun d hd => by
    dsimp [r, count]
    refine Finset.card_bij (fun xy _ => xy.2⁻¹ * d) ?_ ?_ ?_
    · intro xy hxy
      obtain ⟨hprod, hdiff⟩ := Finset.mem_filter.mp hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hprod
      have hxt := (hHs_mem xy.1).mp hx; have hyt := (hHs_mem xy.2).mp hy
      have hy0 : xy.2 ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by omega : t ≠ 0)] at hyt; exact zero_ne_one hyt
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero (inv_ne_zero hy0) hd, ?_, ?_⟩
      · have hsum : xy.2⁻¹ * d + 1 = xy.2⁻¹ * xy.1 := by rw [← hdiff]; field_simp [hy0]; ring
        rw [hsum, mul_pow, inv_pow, hyt, inv_one, one_mul, hxt]
      · rw [mul_pow, inv_pow, hyt, inv_one, one_mul]
    · intro xy₁ h₁ xy₂ h₂ heq
      have hy_eq : xy₁.2 = xy₂.2 := inv_injective (mul_right_cancel₀ hd heq)
      exact Prod.ext (by linear_combination (Finset.mem_filter.mp h₁).2 - (Finset.mem_filter.mp h₂).2 + hy_eq) hy_eq
    · intro z hz
      obtain ⟨hz0, hz1t, hzt⟩ := (Finset.mem_filter.mp hz).2
      let y := d * z⁻¹; let x := y * (z + 1)
      have hyt : y ^ t = 1 := by dsimp [y]; rw [mul_pow, inv_pow, hzt, mul_inv_cancel₀ (pow_ne_zero t hd)]
      have hxt : x ^ t = 1 := by dsimp [x]; rw [mul_pow, hyt, hz1t, one_mul]
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(hHs_mem x).mpr hxt, (hHs_mem y).mpr hyt⟩, by dsimp [x, y]; field_simp [hz0]; ring⟩,
        by dsimp [y]; field_simp [hd, hz0]⟩
  let Γ : Finset (ZMod p) := (Finset.univ.erase (0 : ZMod p)).image (· ^ t)
  have hfib_card : ∀ γ ∈ Γ, ((Finset.univ.erase (0 : ZMod p)).filter fun d => d ^ t = γ).card = t := by
    intro γ hγ
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hγ
    have hd₀0 : d₀ ≠ 0 := (Finset.mem_erase.mp hd₀).1
    conv_rhs => rw [← hHs_card]
    refine (Finset.card_bij (fun h _ => h * d₀) ?_ (fun _ _ _ _ heq => mul_right_cancel₀ hd₀0 heq) ?_).symm
    · intro h hh
      have hht := (hHs_mem h).mp hh
      have hh0 : h ≠ 0 := fun h0 => by rw [h0, zero_pow (by omega : t ≠ 0)] at hht; exact zero_ne_one hht
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨mul_ne_zero hh0 hd₀0, Finset.mem_univ _⟩,
        by rw [mul_pow, hht, one_mul]⟩
    · intro d hd
      obtain ⟨_, hdt⟩ := Finset.mem_filter.mp hd
      exact ⟨d * d₀⁻¹, (hHs_mem _).mpr (by rw [mul_pow, inv_pow, hdt, mul_inv_cancel₀ (pow_ne_zero t hd₀0)]),
        by field_simp [hd₀0]⟩
  have hE_cosets : subgroupAdditiveEnergy H = t ^ 2 + t * ∑ γ ∈ Γ, count γ ^ 2 := by
    rw [hE_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hr0]
    congr 1
    have hrew : ∑ d ∈ Finset.univ.erase (0 : ZMod p), r d ^ 2 =
        ∑ d ∈ Finset.univ.erase (0 : ZMod p), count (d ^ t) ^ 2 :=
      Finset.sum_congr rfl fun d hd => by rw [hr_eq_count d (Finset.mem_erase.mp hd).1]
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to (g := (· ^ t)) (t := Γ)
      (fun d hd => Finset.mem_image_of_mem _ hd), Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    have hcongr : ∑ d ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun d => d ^ t = γ), count (d ^ t) ^ 2 =
        ∑ _d ∈ (Finset.univ.erase (0 : ZMod p)).filter (fun d => d ^ t = γ), count γ ^ 2 :=
      Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.mp hd).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, hfib_card γ hγ]
  have hsum_count_le : ∑ γ ∈ Γ, count γ ≤ t := by
    have hdisj_sum : ∑ γ ∈ Γ, count γ =
        (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := (· ^ t)) (t := Γ) (fun z hz =>
        Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.1, Finset.mem_univ _⟩))]
      exact Finset.sum_congr rfl fun γ _ => by dsimp [count]; congr 1; ext z; simp only [Finset.mem_filter]; tauto
    rw [hdisj_sum]
    have hsub : (Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1).image (· + 1) ⊆ Hs := by
      intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact (hHs_mem _).mpr (Finset.mem_filter.mp hz).2.2
    calc _ = ((Finset.univ.filter fun z : ZMod p => z ≠ 0 ∧ (z + 1) ^ t = 1).image (· + 1)).card :=
          (Finset.card_image_of_injective _ (add_left_injective 1)).symm
      _ ≤ Hs.card := Finset.card_le_card hsub
      _ = t := hHs_card
  let M := Γ.card
  obtain ⟨e, he_anti⟩ := exists_antitone_equiv Γ count
  let c : Fin M → ℕ := fun i => count (e i).1
  have hc_anti : ∀ i j : Fin M, i ≤ j → c j ≤ c i := he_anti
  have hc_sum_sq : ∑ γ ∈ Γ, count γ ^ 2 = ∑ i : Fin M, c i ^ 2 := by
    rw [← Finset.sum_coe_sort Γ (fun γ => count γ ^ 2)]
    exact (Fintype.sum_equiv e (fun i => c i ^ 2) (fun x : Γ => count x.1 ^ 2) (fun _ => rfl)).symm
  have hc_sum_le : ∑ i : Fin M, c i ≤ t := by
    have heq : ∑ i : Fin M, c i = ∑ γ ∈ Γ, count γ := by
      rw [← Finset.sum_coe_sort Γ count]
      exact Fintype.sum_equiv e c (fun x : Γ => count x.1) (fun _ => rfl)
    omega
  have hc_pt : ∀ j : Fin M, (j.val + 1) * c j ^ 3 ≤ 64 * t ^ 2 := fun j => by
    let k := j.val + 1
    let γk : Fin k → ZMod p := fun i => (e ⟨i.val, by omega⟩).1
    have hγk_inj : Function.Injective γk := fun i₁ i₂ heq =>
      Fin.ext (congrArg (Fin.val : Fin M → ℕ) (e.injective (Subtype.ext heq)))
    have hpref_eq : (Finset.univ.filter fun z : ZMod p =>
          z ≠ 0 ∧ (z + 1) ^ t = 1 ∧ ∃ i : Fin k, z ^ t = γk i).card =
        ∑ i : Fin k, c ⟨i.val, by omega⟩ := by
      rw [Finset.card_eq_sum_card_fiberwise (f := (· ^ t)) (t := Finset.univ.image γk) (fun z hz => by
        obtain ⟨_, _, i, hi⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩),
        Finset.sum_image (fun _ _ _ _ h => hγk_inj h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [c, count, γk]; congr 1; ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1, ⟨i, h.2.2⟩⟩, h.2.2⟩⟩
    have hlb : k * c j ≤ ∑ i : Fin k, c ⟨i.val, by omega⟩ := by
      calc k * c j = ∑ _i : Fin k, c j := by simp [k]
        _ ≤ ∑ i : Fin k, c ⟨i.val, by omega⟩ :=
            Finset.sum_le_sum fun i _ => hc_anti ⟨i.val, by omega⟩ j (by show i.val ≤ j.val; omega)
    have hhb := hbk_coset_incidence_bound (p := p) ht_pos htp (show 1 ≤ k by omega) γk
    rw [hpref_eq] at hhb
    have hcancel : k ^ 2 * (k * c j ^ 3) ≤ k ^ 2 * (64 * t ^ 2) := by
      calc k ^ 2 * (k * c j ^ 3) = (k * c j) ^ 3 := by ring
        _ ≤ 64 * k ^ 2 * t ^ 2 := (Nat.pow_le_pow_left hlb 3).trans hhb
        _ = k ^ 2 * (64 * t ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hcancel (by positivity)
  have hsum_sq_R : (∑ i : Fin M, (c i : ℝ) ^ 2) ≤ 52 * (t : ℝ) ^ ((3 : ℝ) / 2) := by
    let K := Nat.sqrt t
    have hK_le : K ^ 2 ≤ t := by rw [sq]; exact Nat.sqrt_le t
    have ht_lt_K1 : t < (K + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt t
    have htR : (0 : ℝ) < t := by exact_mod_cast ht_pos
    have hc_real : ∀ j : Fin M,
        (c j : ℝ) ≤ 4 * (t : ℝ) ^ ((2 : ℝ) / 3) / ((j.val + 1 : ℝ) ^ ((1 : ℝ) / 3)) := fun j => by
      have hden_pos : 0 < ((j.val + 1 : ℝ) ^ ((1 : ℝ) / 3)) := Real.rpow_pos_of_pos (by positivity) _
      rw [le_div_iff₀ hden_pos]
      have hcube : ((c j : ℝ) * (j.val + 1 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤
          (4 * (t : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 := by
        rw [mul_pow, mul_pow,
          ← Real.rpow_natCast ((j.val + 1 : ℝ) ^ ((1 : ℝ) / 3)), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((t : ℝ) ^ ((2 : ℝ) / 3)), ← Real.rpow_mul htR.le]
        norm_num
        have hnat : ((j.val + 1 : ℝ) * (c j : ℝ) ^ 3) ≤ 64 * (t : ℝ) ^ 2 := by exact_mod_cast hc_pt j
        linarith
      by_contra hgt; push Not at hgt
      linarith [pow_lt_pow_left₀ hgt (by positivity) (by decide : 3 ≠ 0)]
    rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M => i.val < K) _).symm]
    have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < K), (c i : ℝ) ^ 2 ≤
        48 * (t : ℝ) ^ ((3 : ℝ) / 2) := by
      have hterm : ∀ i : Fin M, (c i : ℝ) ^ 2 ≤
          48 * (t : ℝ) ^ ((4 : ℝ) / 3) *
            ((i.val + 1 : ℝ) ^ ((1 : ℝ) / 3) - (i.val : ℝ) ^ ((1 : ℝ) / 3)) := fun i => by
        have hsq : (c i : ℝ) ^ 2 ≤
            16 * (t : ℝ) ^ ((4 : ℝ) / 3) * (((i.val + 1 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2)⁻¹ := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) (hc_real i) 2
          rw [div_pow, mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((2 : ℝ) / 3)),
            ← Real.rpow_mul htR.le, div_eq_mul_inv] at h1
          norm_num at h1 ⊢; linarith
        nlinarith [mul_le_mul_of_nonneg_left (rpow_neg_two_thirds_le_telescope i.val)
          (show 0 ≤ 16 * (t : ℝ) ^ ((4 : ℝ) / 3) by positivity)]
      have hsum_le : ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < K), (c i : ℝ) ^ 2 ≤
          48 * (t : ℝ) ^ ((4 : ℝ) / 3) *
            ∑ j ∈ Finset.range K, (((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) - (j : ℝ) ^ ((1 : ℝ) / 3)) := by
        calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < K),
                48 * (t : ℝ) ^ ((4 : ℝ) / 3) *
                  ((i.val + 1 : ℝ) ^ ((1 : ℝ) / 3) - (i.val : ℝ) ^ ((1 : ℝ) / 3)) :=
              Finset.sum_le_sum fun i _ => hterm i
          _ = 48 * (t : ℝ) ^ ((4 : ℝ) / 3) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < K),
                  (((i.val + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) - (i.val : ℝ) ^ ((1 : ℝ) / 3)) := by
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun i _ => by push_cast; rfl
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [← Finset.sum_image (f := fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) - (j : ℝ) ^ ((1 : ℝ) / 3)))
                (fun _ _ _ _ h => Fin.val_injective h)]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
                exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun j _ _ =>
                sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg j) (by push_cast; linarith) (by positivity)))
      rw [Finset.sum_range_sub (fun j : ℕ => (j : ℝ) ^ ((1 : ℝ) / 3)) K, Nat.cast_zero,
        Real.zero_rpow (by norm_num), sub_zero] at hsum_le
      have hK_rpow : (K : ℝ) ^ ((1 : ℝ) / 3) ≤ (t : ℝ) ^ ((1 : ℝ) / 6) := by
        calc (K : ℝ) ^ ((1 : ℝ) / 3) = ((K : ℝ) ^ 2) ^ ((1 : ℝ) / 6) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg K)]; norm_num
          _ ≤ (t : ℝ) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast hK_le) (by positivity)
      calc _ ≤ 48 * (t : ℝ) ^ ((4 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 6) :=
            hsum_le.trans (mul_le_mul_of_nonneg_left hK_rpow (by positivity))
        _ = 48 * (t : ℝ) ^ ((3 : ℝ) / 2) := by rw [mul_assoc, ← Real.rpow_add htR]; norm_num
    have htail : ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K), (c i : ℝ) ^ 2 ≤
        4 * (t : ℝ) ^ ((3 : ℝ) / 2) := by
      have htail_pt : ∀ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K),
          (c i : ℝ) ≤ 4 * (t : ℝ) ^ ((2 : ℝ) / 3) / ((K + 1 : ℝ) ^ ((1 : ℝ) / 3)) := fun i hi => by
        have hge : K ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
        have hden := Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (show K + 1 ≤ i.val + 1 by omega) : (K + 1 : ℝ) ≤ (i.val + 1 : ℝ))
          (by positivity : (0 : ℝ) ≤ 1 / 3)
        exact (hc_real i).trans (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) _) hden)
      have hsum_tail : ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K), (c i : ℝ) ≤ t := by
        exact_mod_cast (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hc_sum_le
      have hK1_rpow : (t : ℝ) ^ ((1 : ℝ) / 6) ≤ (K + 1 : ℝ) ^ ((1 : ℝ) / 3) := by
        calc (t : ℝ) ^ ((1 : ℝ) / 6) ≤ ((K + 1 : ℝ) ^ 2) ^ ((1 : ℝ) / 6) :=
              Real.rpow_le_rpow htR.le (by exact_mod_cast ht_lt_K1.le) (by positivity)
          _ = (K + 1 : ℝ) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K), (c i : ℝ) ^ 2
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K),
              (4 * (t : ℝ) ^ ((2 : ℝ) / 3) / ((K + 1 : ℝ) ^ ((1 : ℝ) / 3))) * (c i : ℝ) :=
            Finset.sum_le_sum fun i hi => by
              rw [sq]; exact mul_le_mul_of_nonneg_right (htail_pt i hi) (Nat.cast_nonneg _)
        _ = (4 * (t : ℝ) ^ ((2 : ℝ) / 3) / ((K + 1 : ℝ) ^ ((1 : ℝ) / 3))) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin M => ¬ i.val < K), (c i : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (4 * (t : ℝ) ^ ((2 : ℝ) / 3) / ((K + 1 : ℝ) ^ ((1 : ℝ) / 3))) * (t : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_tail (by positivity)
        _ ≤ (4 * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ ((1 : ℝ) / 6)) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos htR _) hK1_rpow) htR.le
        _ = 4 * (((t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ ((1 : ℝ) / 6)) * (t : ℝ)) := by ring
        _ = 4 * ((t : ℝ) ^ ((2 : ℝ) / 3 - (1 : ℝ) / 6) * (t : ℝ)) := by rw [← Real.rpow_sub htR]
        _ = 4 * (t : ℝ) ^ ((2 : ℝ) / 3 - (1 : ℝ) / 6 + 1) := by rw [← Real.rpow_add_one htR.ne']
        _ = 4 * (t : ℝ) ^ ((3 : ℝ) / 2) := by norm_num
    linarith
  have hER : (subgroupAdditiveEnergy H : ℝ) ≤ 53 * (t : ℝ) ^ ((5 : ℝ) / 2) := by
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
    have ht2_le : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_natCast (t : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le htR (by norm_num)
    have hE_cast : (subgroupAdditiveEnergy H : ℝ) = (t : ℝ) ^ 2 + (t : ℝ) * ∑ i : Fin M, (c i : ℝ) ^ 2 := by
      rw [hE_cosets, hc_sum_sq]; push_cast; rfl
    rw [hE_cast]
    have hmul : (t : ℝ) * ∑ i : Fin M, (c i : ℝ) ^ 2 ≤ 52 * (t : ℝ) ^ ((5 : ℝ) / 2) := by
      calc (t : ℝ) * ∑ i : Fin M, (c i : ℝ) ^ 2 ≤ (t : ℝ) * (52 * (t : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hsum_sq_R (by positivity)
        _ = 52 * ((t : ℝ) ^ ((3 : ℝ) / 2) * (t : ℝ)) := by ring
        _ = 52 * (t : ℝ) ^ ((5 : ℝ) / 2) := by
            rw [← Real.rpow_add_one (by positivity : (t : ℝ) ≠ 0)]; norm_num
    linarith
  have hsqR : ((subgroupAdditiveEnergy H : ℝ)) ^ 2 ≤ 2809 * (t : ℝ) ^ 5 := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hER 2
    rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ ((5 : ℝ) / 2)),
      ← Real.rpow_mul (Nat.cast_nonneg t)] at h1
    norm_num at h1; exact h1
  exact_mod_cast hsqR

private theorem expAdd_add (x y : ZMod p) :
    expAdd p (x + y) = expAdd p x * expAdd p y := by
  unfold expAdd; rw [← Complex.exp_add]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).pos.ne'
  have hval : ((x + y).val : ℕ) + p * ((x.val + y.val) / p) = x.val + y.val := by
    rw [ZMod.val_add]; exact Nat.mod_add_div _ _
  have hvalC : (((x + y).val : ℂ) + (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ)) =
      (x.val : ℂ) + (y.val : ℂ) := by exact_mod_cast hval
  have hdiff : (2 * ↑Real.pi * Complex.I * ((x + y).val : ℂ) / (p : ℂ)) =
      (2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ) +
        2 * ↑Real.pi * Complex.I * (y.val : ℂ) / (p : ℂ)) -
      (((x.val + y.val) / p : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    rw [show ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) -
        (p : ℂ) * (((x.val + y.val) / p : ℕ) : ℂ) by linear_combination hvalC]
    field_simp [hp0]
  rw [hdiff, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_nat_mul,
    Complex.exp_two_pi_mul_I, one_pow, inv_one, mul_one]

private theorem expAdd_neg (x : ZMod p) :
    starRingEnd ℂ (expAdd p x) = expAdd p (-x) := by
  have hprod : expAdd p x * expAdd p (-x) = 1 := by
    rw [← expAdd_add, add_neg_cancel]; simp [expAdd]
  have hconj : starRingEnd ℂ (expAdd p x) = (expAdd p x)⁻¹ := by
    unfold expAdd; rw [← Complex.exp_conj]
    have harg : (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) =
        -(2 * ↑Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) := by
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg, Complex.exp_neg]
  rw [hconj]; exact inv_eq_of_mul_eq_one_right hprod

private theorem sum_expAdd_eq (d : ZMod p) :
    ∑ x : ZMod p, expAdd p (x * d) = if d = 0 then (p : ℂ) else 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases hd : d = 0
  · subst hd; simp [expAdd]
  · simp only [hd, ↓reduceIte]
    rw [Fintype.sum_bijective (fun x : ZMod p => x * d) (mulRight_bijective₀ d hd) _ _ (fun _ => rfl)]
    set ζ : ℂ := expAdd p 1
    have hshift : ζ * ∑ x : ZMod p, expAdd p x = ∑ x : ZMod p, expAdd p x := by
      rw [Finset.mul_sum]
      simp_rw [show ∀ x : ZMod p, ζ * expAdd p x = expAdd p (1 + x) from fun x => (expAdd_add 1 x).symm]
      exact Fintype.sum_bijective (fun x : ZMod p => 1 + x) (Equiv.addLeft 1).bijective _ _ (fun _ => rfl)
    have hζ_ne1 : ζ ≠ 1 := by
      dsimp [ζ, expAdd]; rw [ZMod.val_one p, Nat.cast_one, mul_one]
      intro heq
      rw [show 2 * ↑Real.pi * Complex.I / (p : ℂ) = (((2 * Real.pi / (p : ℝ) : ℝ) : ℂ)) * Complex.I
        by push_cast; ring] at heq
      have hcos : Real.cos (2 * Real.pi / (p : ℝ)) = 1 := by
        have hre := congrArg Complex.re heq
        rwa [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have hpos : (0 : ℝ) < 2 * Real.pi / (p : ℝ) := by positivity
      have hle_pi : 2 * Real.pi / (p : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hpR]
        nlinarith [Real.pi_pos]
      have hlt : Real.cos (2 * Real.pi / (p : ℝ)) < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle_pi⟩ hpos
      rw [Real.cos_zero] at hlt
      linarith
    exact (mul_eq_zero.mp (by linear_combination hshift : (ζ - 1) * ∑ x : ZMod p, expAdd p x = 0)).resolve_left
      (sub_ne_zero.mpr hζ_ne1)

/-- **Heath-Brown–Konyagin (2000), Theorem 1, the `|S| ≪ p^(1/4) |H|^(3/8)` bound (exponential sum
over a multiplicative subgroup)**:
For every prime `p`, every subgroup `H ≤ (ZMod p)ˣ` with `|H|^3 ≤ p^2`, and every nonzero `a : ZMod p`,
`‖∑ h : H, expAdd p (a * h)‖^8 ≤ 2809 * p^2 * |H|^3`.
In particular, this gives nontrivial cancellation `‖S‖ < |H|` unconditionally whenever
`|H| > 2809^(1/5) * p^(2/5)` (below the `√p` barrier at exponent `2/5 = 0.40`).
The other bound of that theorem, `|S| ≪ p^(1/8) |H|^(5/8)` (nontrivial down to `|H| ≫ p^(1/3)`),
is not proved in this file. -/
theorem hbk_additive_charSum_bound (H : Subgroup (ZMod p)ˣ) [Fintype H]
    (htp : (Fintype.card H) ^ 3 ≤ p ^ 2) {a : ZMod p} (ha : a ≠ 0) :
    ‖∑ h : H, expAdd p (a * ((h.1 : (ZMod p)ˣ) : ZMod p))‖ ^ 8 ≤
      2809 * (p : ℝ) ^ 2 * (Fintype.card H : ℝ) ^ 3 := by
  classical
  let Hs : Finset (ZMod p) := Finset.univ.image fun h : H => ((h.1 : (ZMod p)ˣ) : ZMod p)
  let S : ZMod p → ℂ := fun x => ∑ h ∈ Hs, expAdd p (x * h)
  have hSa_eq : ∑ h : H, expAdd p (a * ((h.1 : (ZMod p)ˣ) : ZMod p)) = S a := by
    dsimp [S, Hs]; rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Units.val_injective h))]
  have hS_inv : ∀ u : H, S (a * ((u.1 : (ZMod p)ˣ) : ZMod p)) = S a := fun u => by
    dsimp [S, Hs]
    rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Units.val_injective h)),
      Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Units.val_injective h))]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun h => by congr 1; simp [mul_assoc]
  have hparseval : ∑ x : ZMod p, ‖S x‖ ^ 4 = (p : ℝ) * (subgroupAdditiveEnergy H : ℝ) := by
    have hC : ((∑ x : ZMod p, ‖S x‖ ^ 4 : ℝ) : ℂ) =
        ((p : ℝ) * (subgroupAdditiveEnergy H : ℝ) : ℂ) := by
      push_cast
      have hterm : ∀ x : ZMod p, (‖S x‖ : ℂ) ^ 4 =
          ∑ q ∈ (Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs), expAdd p (x * (q.1.1 + q.1.2 - q.2.1 - q.2.2)) := fun x => by
        have hsq : (‖S x‖ : ℂ) ^ 2 = S x * starRingEnd ℂ (S x) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
        have h4 : (‖S x‖ : ℂ) ^ 4 = (S x * S x) * (starRingEnd ℂ (S x) * starRingEnd ℂ (S x)) := by
          calc (‖S x‖ : ℂ) ^ 4 = ((‖S x‖ : ℂ) ^ 2) ^ 2 := by ring
            _ = (S x * starRingEnd ℂ (S x)) ^ 2 := by rw [hsq]
            _ = (S x * S x) * (starRingEnd ℂ (S x) * starRingEnd ℂ (S x)) := by ring
        have hconj : starRingEnd ℂ (S x) = ∑ h ∈ Hs, expAdd p (-(x * h)) := by
          dsimp [S]; rw [map_sum]; exact Finset.sum_congr rfl fun h _ => expAdd_neg (x * h)
        have hpos : S x * S x = ∑ ab ∈ Hs ×ˢ Hs, expAdd p (x * (ab.1 + ab.2)) := by
          dsimp [S]; rw [Finset.sum_mul_sum, Finset.sum_product]
          exact Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => by
            rw [← expAdd_add]; congr 1; ring
        have hneg : starRingEnd ℂ (S x) * starRingEnd ℂ (S x) =
            ∑ cd ∈ Hs ×ˢ Hs, expAdd p (-(x * (cd.1 + cd.2))) := by
          rw [hconj, Finset.sum_mul_sum, Finset.sum_product]
          exact Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => by
            rw [← expAdd_add]; congr 1; ring
        rw [h4, hpos, hneg, Finset.sum_mul_sum, ← Finset.sum_product']
        exact Finset.sum_congr rfl fun q _ => by rw [← expAdd_add]; congr 1; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hinner : ∀ q ∈ (Hs ×ˢ Hs) ×ˢ (Hs ×ˢ Hs),
          ∑ x : ZMod p, expAdd p (x * (q.1.1 + q.1.2 - q.2.1 - q.2.2)) =
            if q.1.1 + q.1.2 = q.2.1 + q.2.2 then (p : ℂ) else 0 := fun q _ => by
        rw [sum_expAdd_eq]
        have hiff : q.1.1 + q.1.2 - q.2.1 - q.2.2 = 0 ↔ q.1.1 + q.1.2 = q.2.1 + q.2.2 :=
          ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        simp only [hiff]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    exact_mod_cast hC
  have hcoset_le : (Fintype.card H : ℝ) * ‖S a‖ ^ 4 ≤ ∑ x : ZMod p, ‖S x‖ ^ 4 := by
    let aH : Finset (ZMod p) := Finset.univ.image fun u : H => a * ((u.1 : (ZMod p)ˣ) : ZMod p)
    have haH_sum : ∑ x ∈ aH, ‖S x‖ ^ 4 = (Fintype.card H : ℝ) * ‖S a‖ ^ 4 := by
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Units.val_injective (mul_left_cancel₀ ha h)))]
      simp_rw [hS_inv]; simp [nsmul_eq_mul]
    rw [← haH_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ aH) fun _ _ _ => by positivity
  rw [hparseval] at hcoset_le
  have hsq := pow_le_pow_left₀ (by positivity) hcoset_le 2
  have hE_sq : (subgroupAdditiveEnergy H : ℝ) ^ 2 ≤ 2809 * (Fintype.card H : ℝ) ^ 5 := by
    exact_mod_cast hbk_additive_energy_bound H htp
  have hcomb : (Fintype.card H : ℝ) ^ 2 * ‖S a‖ ^ 8 ≤
      (Fintype.card H : ℝ) ^ 2 * (2809 * (p : ℝ) ^ 2 * (Fintype.card H : ℝ) ^ 3) := by
    calc (Fintype.card H : ℝ) ^ 2 * ‖S a‖ ^ 8 = ((Fintype.card H : ℝ) * ‖S a‖ ^ 4) ^ 2 := by ring
      _ ≤ ((p : ℝ) * (subgroupAdditiveEnergy H : ℝ)) ^ 2 := hsq
      _ = (p : ℝ) ^ 2 * (subgroupAdditiveEnergy H : ℝ) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * (2809 * (Fintype.card H : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hE_sq (sq_nonneg _)
      _ = (Fintype.card H : ℝ) ^ 2 * (2809 * (p : ℝ) ^ 2 * (Fintype.card H : ℝ) ^ 3) := by ring
  rw [hSa_eq]
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) ^ 2 := by
    have : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
    positivity
  exact le_of_mul_le_mul_left hcomb hH_pos

end EnergyAndCharSum

end ProximityGap.HeathBrownKonyaginStepanov

#print axioms ProximityGap.HeathBrownKonyaginStepanov.rootMultiplicity_le_support_card_sub_one
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_poly_linearIndependent
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_stepanov_incidence_master_pairs
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_stepanov_incidence_master
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_coset_incidence_bound
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_production_mu2_30_single_coset_le
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_additive_energy_bound
#print axioms ProximityGap.HeathBrownKonyaginStepanov.hbk_additive_charSum_bound
