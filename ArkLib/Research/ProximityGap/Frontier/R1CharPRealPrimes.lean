/-
Copyright (c) 2026 Jarett Dunn (@staccoverflow). All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
Authors: Jarett Dunn (@staccoverflow)
-/
import ArkLib.Research.ProximityGap.Frontier._S16L29R1InTreeBridgeGen
import ArkLib.Research.ProximityGap.Frontier.MobiusSubgroupBound
import ArkLib.Data.CodingTheory.ProximityGap.StepanovGeneratorIndep
import ArkLib.Data.CodingTheory.ProximityGap.StepanovVanisherExistence
import ArkLib.Data.CodingTheory.ProximityGap.HasseMultiplicityBridge
import ArkLib.Data.CodingTheory.ProximityGap.StepanovCountingLemma

/-!
# Theorem R1 over polynomial-size primes (`p > 2 * n^(4/3)`), all dyadic rates

Authors: Jarett Dunn (@staccoverflow)

Discharges the conditional Stepanov/Corvaja-Zannier finite-field transfer noted in
`docs/research/proximity-gap/surveys/2026-11-29-list-inverse-theorem.md` Section 3.6
(bullet 3): replaces the exponential prime requirement `p > 12^(n/2)` of the
characteristic-0 lift by the polynomial bound **`8 * n^4 < p^3`** (`p > 2 * n^(4/3)`).

1. **Field-general additive collision bound (`card_collision_le_field`):**
   Lifts the two-relation Stepanov auxiliary (`_G103FSubgroupCollisionBound`) from
   `ZMod p` to every field `F` of prime characteristic `p` using the generic in-tree
   helpers (`StepanovGeneratorIndep`, `StepanovVanisherExistence`,
   `HasseMultiplicityBridge`, `StepanovCountingLemma`).
2. **Non-dihedral involution bound in char `p` (`ilBound_charP_poly`):**
   Covers 100% of `IsOther Φ Z` (`B ≠ 0`, `(A, C) ≠ (0, 0)`, `B^2 ≠ A * C`):
   * `A ≠ 0, C ≠ 0`: `MobiusSubgroupBound.cubic_scale`.
   * `A = 0, C ≠ 0`: `card_collision_le_field` on `x ↦ -x`, `c = -C / B`.
   * `C = 0, A ≠ 0`: `card_collision_le_field` on `x ↦ x⁻¹`, `c = -A / B`.
   With explicit power-of-2 parameters `u, B` (zero `Nat.find`, zero `rpow`), this yields
   `ILBound (muSet ζ (2^ν)) Φ (2 * 2^((2*ν + 2)/3))` for every `ν ≥ 18` and every
   prime `p` with `8 * (2^ν)^4 < p^3`.
3. **Theorem R1 at all dyadic rates over polynomial-size primes (`r1_dyadic_charP_poly`,
   `closeCodewords_dyadic_charP_poly`):**
   For every `r ≥ 1`, every `ν ≥ 9 * r + 9` (`n = 2^ν`, `k = 2^(ν - r)`, `ρ = 1/2^r`,
   `e = n - k - 1`, `P = C(n, e) / n`), and every field `F` of prime characteristic `p`
   with `8 * n^4 < p^3` containing a primitive `n`-th root of unity:
   * Every list of `RS[F, μ_n, k]` at agreement `k + 1` has size `≤ P`.
   * `P` is attained (by the product class).
   * Every non-rational centre has strictly fewer than `P` codewords (`< P`).
   * Every maximiser has a rational (product-class) centre.
4. **Concrete production-length corollaries:**
   * `r1_rate_half_n2_30_real_primes`: `n = 2^30`, rate `1/2`, all primes `p > 2^41`
     (including `P1`, `P2`, Goldilocks `2^64 - 2^32 + 1`, BN254, BLS12-381).
   * `r1_rate_quarter_n2_30_real_primes`: `n = 2^30`, rate `1/4`, all primes `p > 2^41`.
   * `r1_rate_half_n2_18_koalabear_range`: `n = 2^18`, rate `1/2`, all primes `p > 2^25`
     (including KoalaBear `2^31 - 2^24 + 1`).

Zero `sorry`, zero `native_decide`, zero `maxHeartbeats`, standard axioms only.
-/

set_option autoImplicit false

namespace ArkLib.ProximityGap.Frontier.R1CharPRealPrimes

open Polynomial Finset
open ArkLib.ProximityGap.Frontier.S16L29DP
open ArkLib.ProximityGap.Frontier.S16L29R1
open ArkLib.ProximityGap.Wronskian
open ArkLib.CodingTheory.StepanovVanisher
open ArkLib.CodingTheory.HasseMultiplicityBridge
open ArkLib.ProximityGap.Stepanov

/-! ## 1. Field-general two-relation Stepanov collision bound -/

section CollisionField

variable {F : Type*} [Field F]

private theorem hasseDeriv_X_sub_C_pow_f (c : F) (v : ℕ) :
    ∀ k : ℕ, hasseDeriv k ((X - C c) ^ v : F[X])
      = C (v.choose k : F) * (X - C c) ^ (v - k) := by
  induction v with
  | zero =>
      intro k
      cases k with
      | zero => simp
      | succ k =>
          rw [pow_zero, ← C_1, hasseDeriv_C _ _ (Nat.succ_pos k),
            Nat.choose_eq_zero_of_lt (Nat.succ_pos k), Nat.cast_zero, C_0, zero_mul]
  | succ v ih =>
      intro k
      have hD1 : hasseDeriv 1 (X - C c : F[X]) = 1 := by
        rw [map_sub, hasseDeriv_one, derivative_X, derivative_C, sub_zero]
      have hDge2 : ∀ j : ℕ, 2 ≤ j → hasseDeriv j (X - C c : F[X]) = 0 := by
        intro j hj
        rw [map_sub, hasseDeriv_C _ _ (by omega), sub_zero,
          ← monomial_one_one_eq_X, hasseDeriv_monomial,
          Nat.choose_eq_zero_of_lt (by omega : 1 < j)]
        simp
      rw [pow_succ, hasseDeriv_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => hasseDeriv i ((X - C c) ^ v : F[X]) * hasseDeriv j (X - C c))]
      cases k with
      | zero => simp [pow_succ]
      | succ k =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hzero : (∑ j ∈ Finset.range k,
              hasseDeriv j ((X - C c) ^ v : F[X]) * hasseDeriv (k + 1 - j) (X - C c)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [hDge2 (k + 1 - j) (by omega), mul_zero]
          rw [hzero, zero_add, show k + 1 - k = 1 by omega, hD1, mul_one,
            Nat.sub_self, hasseDeriv_zero', ih k, ih (k + 1)]
          rcases Nat.lt_or_ge v (k + 1) with hkv | hkv
          · rw [Nat.choose_eq_zero_of_lt hkv, Nat.cast_zero, C_0, zero_mul, zero_mul, add_zero]
            rcases Nat.lt_or_ge v k with hvk | hvk
            · rw [Nat.choose_eq_zero_of_lt hvk,
                Nat.choose_eq_zero_of_lt (by omega : v + 1 < k + 1)]; simp
            · have hveq : v = k := by omega
              subst hveq
              rw [Nat.choose_self, Nat.choose_self, Nat.sub_self,
                show v + 1 - (v + 1) = 0 by omega]
          · have hexp : v - (k + 1) + 1 = v - k := by omega
            rw [show v + 1 - (k + 1) = v - k by omega, Nat.choose_succ_succ' v k,
              Nat.cast_add, C_add, add_mul, mul_assoc, ← pow_succ, hexp]

private noncomputable def cgen {D B : ℕ} (t : ℕ) (c : F) (i : Fin D × Fin B × Fin B) : F[X] :=
  X ^ ((i.1 : ℕ) + t * (i.2.1 : ℕ)) * (X - C c) ^ (t * (i.2.2 : ℕ))

private noncomputable def ccond {D B : ℕ} (t : ℕ) (c : F) (n : ℕ)
    (i : Fin D × Fin B × Fin B) : F[X] :=
  ∑ kl ∈ Finset.antidiagonal n,
    C ((((i.1 : ℕ) + t * (i.2.1 : ℕ)).choose kl.1 : F)
        * ((t * (i.2.2 : ℕ)).choose kl.2 : F))
      * (X ^ ((i.1 : ℕ) + kl.2) * (X - C c) ^ kl.1)

private theorem ckey_identity {D B : ℕ} (t : ℕ) (c : F) (i : Fin D × Fin B × Fin B) (n : ℕ) :
    X ^ n * (X - C c) ^ n * hasseDeriv n (cgen t c i)
      = X ^ (t * (i.2.1 : ℕ)) * (X - C c) ^ (t * (i.2.2 : ℕ)) * ccond t c n i := by
  obtain ⟨a, b, b'⟩ := i
  simp only [cgen, ccond]
  rw [hasseDeriv_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  obtain ⟨k, l⟩ := kl
  rw [Finset.mem_antidiagonal] at hkl
  simp only
  have hXpow : ∀ u k : ℕ, hasseDeriv k (X ^ u : F[X]) = C (u.choose k : F) * X ^ (u - k) := by
    intro u k; simpa only [map_zero, sub_zero] using hasseDeriv_X_sub_C_pow_f (0 : F) u k
  rw [hXpow, hasseDeriv_X_sub_C_pow_f]
  set u := (a : ℕ) + t * (b : ℕ)
  set v := t * (b' : ℕ)
  rcases Nat.lt_or_ge u k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rcases Nat.lt_or_ge v l with hl | hl
    · rw [Nat.choose_eq_zero_of_lt hl]; simp
    · have h1 : n + (u - k) = t * (b : ℕ) + ((a : ℕ) + l) := by omega
      have h2 : n + (v - l) = v + k := by omega
      have hL : X ^ n * (X - C c) ^ n
            * (C (u.choose k : F) * X ^ (u - k) * (C (v.choose l : F) * (X - C c) ^ (v - l)))
          = C (u.choose k : F) * C (v.choose l : F)
            * (X ^ (n + (u - k)) * (X - C c) ^ (n + (v - l))) := by
        rw [pow_add, pow_add]; ring
      have hR : X ^ (t * (b : ℕ)) * (X - C c) ^ v
            * (C ((u.choose k : F) * (v.choose l : F))
              * (X ^ ((a : ℕ) + l) * (X - C c) ^ k))
          = C (u.choose k : F) * C (v.choose l : F)
            * (X ^ (t * (b : ℕ) + ((a : ℕ) + l)) * (X - C c) ^ (v + k)) := by
        rw [C_mul, pow_add, pow_add]; ring
      rw [hL, hR, h1, h2]

private theorem ccond_natDegree_le {D B : ℕ} (t : ℕ) (c : F) (n : ℕ)
    (i : Fin D × Fin B × Fin B) : (ccond t c n i).natDegree ≤ (i.1 : ℕ) + n := by
  refine natDegree_sum_le_of_forall_le _ _ fun kl hkl => ?_
  rw [Finset.mem_antidiagonal] at hkl
  calc (C ((((i.1 : ℕ) + t * (i.2.1 : ℕ)).choose kl.1 : F)
          * ((t * (i.2.2 : ℕ)).choose kl.2 : F))
        * (X ^ ((i.1 : ℕ) + kl.2) * (X - C c) ^ kl.1)).natDegree
      ≤ (C _ : F[X]).natDegree
        + (X ^ ((i.1 : ℕ) + kl.2) * (X - C c) ^ kl.1 : F[X]).natDegree := natDegree_mul_le
    _ ≤ 0 + ((X ^ ((i.1 : ℕ) + kl.2) : F[X]).natDegree
        + ((X - C c) ^ kl.1 : F[X]).natDegree) :=
        Nat.add_le_add (Nat.le_of_eq (natDegree_C _)) natDegree_mul_le
    _ ≤ (i.1 : ℕ) + n := by
        rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one]; omega

private theorem cgen_natDegree_le {D B : ℕ} (t : ℕ) (c : F) (i : Fin D × Fin B × Fin B) :
    (cgen t c i).natDegree ≤ D - 1 + t * (B - 1) + t * (B - 1) := by
  have h1 : (i.1 : ℕ) ≤ D - 1 := by have := i.1.isLt; omega
  have h2 : t * (i.2.1 : ℕ) ≤ t * (B - 1) := Nat.mul_le_mul_left t (by have := i.2.1.isLt; omega)
  have h3 : t * (i.2.2 : ℕ) ≤ t * (B - 1) := Nat.mul_le_mul_left t (by have := i.2.2.isLt; omega)
  calc (cgen t c i).natDegree
      ≤ (X ^ ((i.1 : ℕ) + t * (i.2.1 : ℕ)) : F[X]).natDegree
        + ((X - C c) ^ (t * (i.2.2 : ℕ)) : F[X]).natDegree := natDegree_mul_le
    _ = (i.1 : ℕ) + t * (i.2.1 : ℕ) + t * (i.2.2 : ℕ) := by
        rw [natDegree_X_pow, natDegree_pow, natDegree_X_sub_C, mul_one]
    _ ≤ D - 1 + t * (B - 1) + t * (B - 1) := by omega

/-- **Field-general Stepanov master collision bound.** Valid over every field `F` of prime
characteristic `p` (not restricted to `ZMod p`). -/
theorem stepanov_collision_bound_field {p : ℕ} [CharP F p] [DecidableEq F] (H : Finset F) {t B D : ℕ}
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hDB : D * B ≤ t) (hcond : 2 * D ≤ B ^ 2)
    (hp : t * B ≤ p) (hpow : ∀ x ∈ H, x ^ t = 1) {c : F} (hc : c ≠ 0) :
    D * (H.filter (fun x => x - c ∈ H)).card ≤ D - 1 + t * (B - 1) + t * (B - 1) := by
  classical
  have hDt : D ≤ t := (Nat.le_mul_of_pos_right D (by omega)).trans hDB
  let efun : Fin (D * B) → ℕ := fun j => (j : ℕ) % D + t * ((j : ℕ) / D)
  have he_lt : ∀ j : Fin (D * B), efun j < t * B := by
    intro j
    have hj_lt : (j : ℕ) < B * D := by simpa [mul_comm] using j.isLt
    have hq : (j : ℕ) / D < B := (Nat.div_lt_iff_lt_mul (by omega : 0 < D)).mpr hj_lt
    have hr : (j : ℕ) % D < D := Nat.mod_lt _ (by omega)
    dsimp only [efun]; nlinarith
  have he_inj : Function.Injective efun := by
    intro j1 j2 heq
    dsimp only [efun] at heq
    have hm1 : (j1 : ℕ) % D < t := (Nat.mod_lt _ (by omega)).trans_le hDt
    have hm2 : (j2 : ℕ) % D < t := (Nat.mod_lt _ (by omega)).trans_le hDt
    have hmod := congrArg (· % t) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hmod
    have hdiv : (j1 : ℕ) / D = (j2 : ℕ) / D := by
      have : t * ((j1 : ℕ) / D) = t * ((j2 : ℕ) / D) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t) this
    exact Fin.ext (by
      have h1 := Nat.div_add_mod (j1 : ℕ) D
      have h2 := Nat.div_add_mod (j2 : ℕ) D
      rw [hdiv, hmod] at h1; linarith)
  have hvand : (Matrix.vandermonde (fun j => (efun j : F))).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro j1 j2 heq
    exact he_inj (CharP.natCast_injOn_Iio F p
      (lt_of_lt_of_le (he_lt j1) hp) (lt_of_lt_of_le (he_lt j2) hp) heq)
  have hli0 : LinearIndependent F (fun q : Fin B × Fin (D * B) =>
      (X - C c) ^ (t * (q.1 : ℕ)) * X ^ efun q.2) :=
    stepanov_generators_linearIndependent efun c t B hc hvand hDB
  let ε : (Fin D × Fin B × Fin B) → (Fin B × Fin (D * B)) := fun i =>
    (i.2.2, ⟨(i.1 : ℕ) + D * (i.2.1 : ℕ), by
      have h1 := i.1.isLt; have h2 := i.2.1.isLt; nlinarith⟩)
  have hεinj : Function.Injective ε := by
    intro i1 i2 heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => (x.2 : ℕ)) heq
    dsimp only [ε] at h1 h2
    have hr1 : (i1.1 : ℕ) < D := i1.1.isLt
    have hr2 : (i2.1 : ℕ) < D := i2.1.isLt
    have ha : (i1.1 : ℕ) = (i2.1 : ℕ) := by
      have := congrArg (· % D) h2
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] using this
    have hb : (i1.2.1 : ℕ) = (i2.2.1 : ℕ) := by
      have : D * (i1.2.1 : ℕ) = D * (i2.2.1 : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) this
    exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) h1)
  have hgen_eq : (cgen t c : (Fin D × Fin B × Fin B) → F[X])
      = (fun q : Fin B × Fin (D * B) => (X - C c) ^ (t * (q.1 : ℕ)) * X ^ efun q.2) ∘ ε := by
    funext ⟨a, b, b'⟩
    simp only [cgen, Function.comp_apply, ε, efun]
    have hq : ((a : ℕ) + D * (b : ℕ)) / D = (b : ℕ) := by
      rw [Nat.add_mul_div_left _ _ (by omega : 0 < D), Nat.div_eq_of_lt a.isLt, zero_add]
    have hr : ((a : ℕ) + D * (b : ℕ)) % D = (a : ℕ) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.isLt]
    rw [hq, hr]; ring
  have hli : LinearIndependent F (cgen (D := D) (B := B) t c) := hgen_eq ▸ hli0.comp ε hεinj
  let Φ : ((Fin D × Fin B × Fin B) → F) →ₗ[F] ((Fin D × Fin (2 * D - 1)) → F) :=
    LinearMap.pi fun nm =>
      (lcoeff F (nm.2 : ℕ)).comp
        (Fintype.linearCombination F (fun i => ccond (D := D) (B := B) t c (nm.1 : ℕ) i))
  have hcard : Fintype.card (Fin D × Fin (2 * D - 1)) < Fintype.card (Fin D × Fin B × Fin B) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 2 * D - 1 < B ^ 2 := by omega
    calc D * (2 * D - 1) < D * B ^ 2 := mul_lt_mul_of_pos_left h1 (by omega)
      _ = D * (B * B) := by ring
  obtain ⟨lam, hne, hΦc⟩ := exists_nonzero_vanishing_combination (cgen t c) hli Φ hcard
  set Ψ : F[X] := ∑ i, lam i • cgen t c i
  have hQzero : ∀ n : ℕ, n < D → (∑ i, lam i • ccond (D := D) (B := B) t c n i) = 0 := by
    intro n hn
    set Q : F[X] := ∑ i, lam i • ccond (D := D) (B := B) t c n i
    have hQdeg : Q.natDegree ≤ D - 1 + (D - 1) := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine le_trans (natDegree_smul_le _ _) ?_
      have := i.1.isLt
      exact (ccond_natDegree_le t c n i).trans (by omega)
    ext m
    rw [coeff_zero]
    rcases Nat.lt_or_ge m (2 * D - 1) with hm | hm
    · have hcomp := congrFun hΦc (⟨n, hn⟩, ⟨m, hm⟩)
      simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply,
        Fintype.linearCombination_apply, lcoeff_apply, Pi.zero_apply] at hcomp
      simpa only [Q] using hcomp
    · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQdeg (by omega))
  have hdegΨ : Ψ.natDegree ≤ D - 1 + t * (B - 1) + t * (B - 1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    exact (natDegree_smul_le _ _).trans (cgen_natDegree_le t c i)
  refine (card_le_natDegree_of_vanishing hne fun x hx => ?_).trans hdegΨ
  rw [Finset.mem_filter] at hx
  have hx1 : x ^ t = 1 := hpow x hx.1
  have hx2 : (x - c) ^ t = 1 := hpow (x - c) hx.2
  have ht1 : 1 ≤ t := (Nat.mul_le_mul hD hB).trans hDB
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hx1; exact zero_ne_one hx1
  have hxc0 : x - c ≠ 0 := fun h => by rw [h, zero_pow (by omega)] at hx2; exact zero_ne_one hx2
  refine (Polynomial.le_rootMultiplicity_iff hne).mp
    (rootMultiplicity_ge_of_hasseDeriv_vanish hne x D fun n hn => ?_)
  have hpoly : X ^ n * (X - C c) ^ n * hasseDeriv n Ψ
      = ∑ i, C (lam i) * (X ^ (t * (i.2.1 : ℕ)) * (X - C c) ^ (t * (i.2.2 : ℕ))
          * ccond t c n i) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_C_mul]
    calc X ^ n * (X - C c) ^ n * (C (lam i) * hasseDeriv n (cgen t c i))
        = C (lam i) * (X ^ n * (X - C c) ^ n * hasseDeriv n (cgen t c i)) := by ring
      _ = C (lam i) * (X ^ (t * (i.2.1 : ℕ)) * (X - C c) ^ (t * (i.2.2 : ℕ))
            * ccond t c n i) := by rw [ckey_identity]
  have hev := congrArg (Polynomial.eval x) hpoly
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_finsetSum] at hev
  have hRHS : ∀ i : Fin D × Fin B × Fin B,
      lam i * (x ^ (t * (i.2.1 : ℕ)) * (x - c) ^ (t * (i.2.2 : ℕ)) * (ccond t c n i).eval x)
        = lam i * (ccond t c n i).eval x := fun i => by
    rw [pow_mul, pow_mul, hx1, hx2, one_pow, one_pow, one_mul, one_mul]
  rw [Finset.sum_congr rfl fun i _ => hRHS i] at hev
  have hsum : (∑ i, lam i * (ccond t c n i).eval x) = 0 := by
    calc ∑ i, lam i * (ccond t c n i).eval x
        = (∑ i, lam i • ccond (D := D) (B := B) t c n i).eval x := by
            rw [eval_finsetSum]
            exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_C_mul, eval_mul, eval_C]
      _ = (0 : F[X]).eval x := by rw [hQzero n hn]
      _ = 0 := eval_zero
  rw [hsum] at hev
  rcases mul_eq_zero.mp hev with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (pow_ne_zero n hx0)
    · exact absurd h' (pow_ne_zero n hxc0)
  · exact h

private theorem card_pairs_sum_eq_le {p : ℕ} [CharP F p] [DecidableEq F]
    {N B D : ℕ} (hN_even : Even N) (hD : 1 ≤ D) (hB : 1 ≤ B) (hDB : D * B ≤ N)
    (hcond : 2 * D ≤ B ^ 2) (hp : N * B ≤ p)
    {G : Finset F} (hpow : ∀ x ∈ G, x ^ N = 1) {c : F} (hc : c ≠ 0)
    (S : Finset (Finset F))
    (hS : ∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ∈ G ∧ y ∈ G ∧ x + y = c) :
    D * (2 * S.card) ≤ D - 1 + N * (B - 1) + N * (B - 1) := by
  classical
  set H : Finset F := G ∪ G.image (fun x => -x)
  have hHpow : ∀ z ∈ H, z ^ N = 1 := by
    intro z hz
    rcases mem_union.mp hz with hzG | hzI
    · exact hpow z hzG
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hzI
      rw [hN_even.neg_pow, hpow x hx]
  set T : Finset F := H.filter (fun z => z - c ∈ H)
  have hsub : S.biUnion id ⊆ G.filter (fun x => c - x ∈ G) := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
    obtain ⟨a, b, _, rfl, ha, hb, hab⟩ := hS s hs
    simp only [id_eq, mem_insert, mem_singleton] at hxs
    rw [mem_filter]
    rcases hxs with rfl | rfl
    · exact ⟨ha, by convert hb using 1; linear_combination -hab⟩
    · exact ⟨hb, by convert ha using 1; linear_combination -hab⟩
  have hcard_union : 2 * S.card ≤ (G.filter (fun x => c - x ∈ G)).card := by
    -- Wait: distinct 2-cycles of an involution `x ↦ c - x` are pairwise disjoint!
    have hdisj : (S : Set (Finset F)).PairwiseDisjoint id := by
      intro s1 hs1 s2 hs2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨a1, b1, hab1, rfl, _, _, hsum1⟩ := hS s1 hs1
      obtain ⟨a2, b2, hab2, rfl, _, _, hsum2⟩ := hS s2 hs2
      simp only [id_eq, mem_insert, mem_singleton] at hz1 hz2
      apply hne
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
      · congr 1; exact Finset.ext fun w => by
          have : b1 = b2 := by linear_combination hsum1 - hsum2
          simp [this]
      · have : b1 = a2 := by linear_combination hsum1 - hsum2
        rw [this, pair_comm]
      · have : a1 = b2 := by linear_combination hsum1 - hsum2
        rw [this, pair_comm]
      · have : a1 = a2 := by linear_combination hsum1 - hsum2
        rw [this]
    have h2 : ∀ s ∈ S, (id s).card = 2 := by
      intro s hs
      obtain ⟨a, b, hab, rfl, _, _, _⟩ := hS s hs
      exact card_pair hab
    calc 2 * S.card = ∑ s ∈ S, (id s).card := by
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      _ = (S.biUnion id).card := (card_biUnion hdisj).symm
      _ ≤ (G.filter (fun x => c - x ∈ G)).card := card_le_card hsub
  have hbij : (G.filter (fun x => c - x ∈ G)).card ≤ T.card := by
    refine card_le_card fun x hx => ?_
    rw [mem_filter] at hx ⊢
    refine ⟨mem_union_left _ hx.1, mem_union_right _ ?_⟩
    exact mem_image.mpr ⟨c - x, hx.2, by ring⟩
  have hbound := stepanov_collision_bound_field (p := p) H hD hB hDB hcond hp hHpow hc
  exact (Nat.mul_le_mul_left D (hcard_union.trans hbij)).trans hbound

private theorem card_pairs_general_le {p : ℕ} [CharP F p] [DecidableEq F]
    {N u : ℕ} (hp : p.Prime) (hu : 0 < u) (hnu : 2 * u ^ 3 ≤ N)
    (hchar : 2 * u ^ 2 - 1 + N * (u - 1) < p)
    {G : Finset F} (hpow : ∀ x ∈ G, x ^ N = 1)
    {A B C : F} (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hdet : B ^ 2 ≠ A * C)
    (S : Finset (Finset F))
    (hS : ∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ∈ G ∧ y ∈ G ∧
      A * (x * y) - B * (x + y) + C = 0) :
    u ^ 2 * (2 * S.card) ≤ 2 * u ^ 2 - 1 + N * (u - 1) + N * (2 * u - 1) := by
  classical
  set a : F := C / B
  set b : F := B / A
  have ha : a ≠ 0 := div_ne_zero hC hB
  have hab : a ≠ b := by
    intro h
    have := (div_eq_div_iff hB hA).mp h
    exact hdet (by linear_combination -this)
  set T : Finset F := G.filter (fun x => x ≠ 0 ∧ x ≠ a ∧ x ≠ b ∧
    (x - a) ^ N = (A / B) ^ N * (x - b) ^ N)
  have hreg : ∀ x ∈ T, x ≠ 0 ∧ x ≠ a ∧ x ≠ b := fun x hx =>
    let h := (mem_filter.mp hx).2; ⟨h.1, h.2.1, h.2.2.1⟩
  have hTpow : ∀ x ∈ T, x ^ N = 1 := fun x hx => hpow x (mem_filter.mp hx).1
  have hTrat : ∀ x ∈ T, (x - a) ^ N = (A / B) ^ N * (x - b) ^ N := fun x hx =>
    (mem_filter.mp hx).2.2.2.2
  have hmemT : ∀ x y, x ∈ G → y ∈ G → A * (x * y) - B * (x + y) + C = 0 → x ∈ T := by
    intro x y hx hy heq
    have hNpos : N ≠ 0 := by
      have : 0 < 2 * u ^ 3 := by positivity
      omega
    have hx0 : x ≠ 0 := fun h => by
      have h00 := hpow 0 (h ▸ hx); rw [zero_pow hNpos] at h00; exact zero_ne_one h00
    have hy0 : y ≠ 0 := fun h => by
      have h00 := hpow 0 (h ▸ hy); rw [zero_pow hNpos] at h00; exact zero_ne_one h00
    have hlin : B * (x - a) = A * y * (x - b) := by
      dsimp only [a, b]; field_simp [hA, hB]; linear_combination -heq
    have hxb : x ≠ b := by
      intro h
      rw [h, sub_self, mul_zero] at hlin
      have hba : b = a := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left hB)
      exact hab hba.symm
    have hxa : x ≠ a := by
      intro h
      rw [h, sub_self, mul_zero] at hlin
      rcases mul_eq_zero.mp hlin.symm with h1 | h2
      · rcases mul_eq_zero.mp h1 with hA0 | hy0'
        · exact hA hA0
        · exact hy0 hy0'
      · exact hab (sub_eq_zero.mp h2)
    have hrel : x - a = (A / B) * y * (x - b) := by
      have := congrArg (fun z => z / B) hlin
      field_simp [hB] at this ⊢; linear_combination this
    have hpow_rel : (x - a) ^ N = (A / B) ^ N * (x - b) ^ N := by
      rw [hrel, mul_pow, mul_pow, hpow y hy, mul_one]
    exact mem_filter.mpr ⟨hx, hx0, hxa, hxb, hpow_rel⟩
  have hdisj : (S : Set (Finset F)).PairwiseDisjoint id := by
    intro s1 hs1 s2 hs2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨a1, b1, _, rfl, _, _, heq1⟩ := hS s1 hs1
    obtain ⟨a2, b2, _, rfl, _, _, heq2⟩ := hS s2 hs2
    have huniq : ∀ x y1 y2, A * (x * y1) - B * (x + y1) + C = 0 →
        A * (x * y2) - B * (x + y2) + C = 0 → y1 = y2 := by
      intro x y1 y2 e1 e2
      have hsub : (A * x - B) * (y1 - y2) = 0 := by linear_combination e1 - e2
      rcases mul_eq_zero.mp hsub with hAx | hy
      · exfalso
        have : B ^ 2 - A * C = 0 := by linear_combination -(B - A * y1) * hAx - A * e1
        exact hdet (sub_eq_zero.mp this)
      · exact sub_eq_zero.mp hy
    simp only [id_eq, mem_insert, mem_singleton] at hz1 hz2
    apply hne
    rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl
    · rw [huniq z b1 b2 heq1 heq2]
    · rw [huniq z b1 a2 heq1 (by linear_combination heq2), pair_comm]
    · rw [huniq z a1 b2 (by linear_combination heq1) heq2, pair_comm]
    · rw [huniq z a1 a2 (by linear_combination heq1) (by linear_combination heq2)]
  have hsub : S.biUnion id ⊆ T := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_biUnion.mp hz
    obtain ⟨x, y, _, rfl, hx, hy, heq⟩ := hS s hs
    simp only [id_eq, mem_insert, mem_singleton] at hzs
    rcases hzs with rfl | rfl
    · exact hmemT z y hx hy heq
    · exact hmemT z x hy hx (by linear_combination heq)
  have hcard : 2 * S.card ≤ T.card := by
    have h2 : ∀ s ∈ S, (id s).card = 2 := by
      intro s hs
      obtain ⟨x, y, hxy, rfl, _, _, _⟩ := hS s hs
      exact card_pair hxy
    calc 2 * S.card = ∑ s ∈ S, (id s).card := by
          rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      _ = (S.biUnion id).card := (card_biUnion hdisj).symm
      _ ≤ T.card := card_le_card hsub
  exact (Nat.mul_le_mul_left (u ^ 2) hcard).trans
    (ProximityGap.MobiusSubgroupBound.cubic_scale hp hu hnu hchar ha hab T hreg hTpow hTrat)

/-- Explicit power-of-2 parameters `(u, B)` satisfying `2*u^3 ≤ 2^ν`, `2*2^ν ≤ B^3`,
and giving `ILBound ≤ 2 * 2^((2*ν + 2)/3)` for every `ν ≥ 18` and `8 * (2^ν)^4 < p^3`. -/
theorem ilBound_charP_poly {p : ℕ} [CharP F p] [DecidableEq F]
    (hp : p.Prime) {ν : ℕ} (hν : 18 ≤ ν) (hnp : 8 * (2 ^ ν) ^ 4 < p ^ 3)
    {G : Finset F} (hpow : ∀ x ∈ G, x ^ (2 ^ ν) = 1) (Φ : F[X] →ₗ[F] F) :
    ILBound G Φ (2 * 2 ^ ((2 * ν + 2) / 3)) := by
  classical
  set N := 2 ^ ν with hNdef
  set c := 2 * 2 ^ ((2 * ν + 2) / 3) with hcdef
  set m := ν / 3 with hmdef
  have hm6 : 6 ≤ m := by omega
  have hN_even : Even N := Nat.even_pow.mpr ⟨even_two, by omega⟩
  -- Explicit Case 1 parameter `u` and Case 2/3 parameter `B`
  let u : ℕ := if ν % 3 = 0 then 25 * 2 ^ (m - 5)
    else if ν % 3 = 1 then 2 ^ m
    else 5 * 2 ^ (m - 2)
  let B : ℕ := if ν % 3 = 0 then 21 * 2 ^ (m - 4)
    else if ν % 3 = 1 then 13 * 2 ^ (m - 3)
    else 2 ^ (m + 1)
  have hu_pos : 0 < u := by dsimp only [u]; split_ifs <;> positivity
  have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> positivity
  have hB_le : B ≤ 2 * 2 ^ m := by
    dsimp only [B]
    split_ifs
    · calc 21 * 2 ^ (m - 4) ≤ 32 * 2 ^ (m - 4) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ 5 * 2 ^ (m - 4) := by norm_num
        _ = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
        _ = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    · calc 13 * 2 ^ (m - 3) ≤ 16 * 2 ^ (m - 3) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ 4 * 2 ^ (m - 3) := by norm_num
        _ = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
        _ = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
    · rw [pow_succ, mul_comm]
  have hu_cube : 2 * u ^ 3 ≤ N := by
    dsimp only [u]; rw [hNdef]
    by_cases h0 : ν % 3 = 0
    · rw [ite_eq_left h0]
      have hνeq : ν = 3 * m := by omega
      calc 2 * (25 * 2 ^ (m - 5)) ^ 3 = 31250 * 2 ^ (3 * (m - 5)) := by
            rw [mul_pow, ← pow_mul, mul_comm (m - 5) 3]; ring
        _ ≤ 2 ^ 15 * 2 ^ (3 * (m - 5)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (15 + 3 * (m - 5)) := (pow_add 2 _ _).symm
        _ = 2 ^ ν := by congr 1; omega
    · by_cases h1 : ν % 3 = 1
      · rw [ite_eq_right h0, ite_eq_left h1]
        have hνeq : ν = 3 * m + 1 := by omega
        calc 2 * (2 ^ m) ^ 3 = 2 ^ 1 * 2 ^ (3 * m) := by
              rw [← pow_mul, mul_comm m 3, pow_one]
          _ = 2 ^ (1 + 3 * m) := (pow_add 2 1 (3 * m)).symm
          _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [ite_eq_right h0, ite_eq_right h1]
        have hνeq : ν = 3 * m + 2 := by omega
        calc 2 * (5 * 2 ^ (m - 2)) ^ 3 = 250 * 2 ^ (3 * (m - 2)) := by
              rw [mul_pow, ← pow_mul, mul_comm (m - 2) 3]; ring
          _ ≤ 2 ^ 8 * 2 ^ (3 * (m - 2)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = 2 ^ (8 + 3 * (m - 2)) := (pow_add 2 _ _).symm
          _ = 2 ^ ν := by congr 1; omega
  have hB_cube : 2 * N ≤ B ^ 3 := by
    dsimp only [B]; rw [hNdef]
    by_cases h0 : ν % 3 = 0
    · rw [ite_eq_left h0]
      have hνeq : ν = 3 * m := by omega
      calc 2 * 2 ^ ν = 2 ^ 13 * 2 ^ (3 * (m - 4)) := by
            rw [← pow_add, show 13 + 3 * (m - 4) = 1 + ν by omega, pow_add, pow_one]
        _ ≤ 21 ^ 3 * 2 ^ (3 * (m - 4)) := Nat.mul_le_mul_right _ (by norm_num)
        _ = (21 * 2 ^ (m - 4)) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm 3 (m - 4)]
    · by_cases h1 : ν % 3 = 1
      · rw [ite_eq_right h0, ite_eq_left h1]
        have hνeq : ν = 3 * m + 1 := by omega
        calc 2 * 2 ^ ν = 2 ^ 11 * 2 ^ (3 * (m - 3)) := by
              rw [← pow_add, show 11 + 3 * (m - 3) = 1 + ν by omega, pow_add, pow_one]
          _ ≤ 13 ^ 3 * 2 ^ (3 * (m - 3)) := Nat.mul_le_mul_right _ (by norm_num)
          _ = (13 * 2 ^ (m - 3)) ^ 3 := by rw [mul_pow, ← pow_mul, mul_comm 3 (m - 3)]
      · rw [ite_eq_right h0, ite_eq_right h1]
        have hνeq : ν = 3 * m + 2 := by omega
        exact le_of_eq (by rw [← pow_mul, show (m + 1) * 3 = ν + 1 by omega, pow_succ, mul_comm])
  have hNB_lt_p : N * B < p := by
    have hcube : (N * B) ^ 3 ≤ 8 * N ^ 4 := by
      have hB3 : B ^ 3 ≤ 8 * N := by
        calc B ^ 3 ≤ (2 * 2 ^ m) ^ 3 := Nat.pow_le_pow_left hB_le 3
          _ = 8 * 2 ^ (3 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 3]; norm_num
          _ ≤ 8 * 2 ^ ν := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (N * B) ^ 3 = N ^ 3 * B ^ 3 := by ring
        _ ≤ N ^ 3 * (8 * N) := Nat.mul_le_mul_left _ hB3
        _ = 8 * N ^ 4 := by ring
    by_contra hge
    have hp3 : p ^ 3 ≤ (N * B) ^ 3 := Nat.pow_le_pow_left (not_lt.mp hge) 3
    exact not_lt_of_ge (hp3.trans hcube) hnp
  have hu_le_B : u ≤ B := by
    have h3 : u ^ 3 ≤ B ^ 3 := by omega
    by_contra hgt
    have : B ^ 3 < u ^ 3 := Nat.pow_lt_pow_left (not_le.mp hgt) (by norm_num)
    omega
  have hchar_u : 2 * u ^ 2 - 1 + N * (u - 1) < p := by
    have h2u : 2 * u ^ 2 ≤ N := by
      have : 2 * u ^ 2 * 1 ≤ 2 * u ^ 2 * u := Nat.mul_le_mul_left _ hu_pos
      calc 2 * u ^ 2 = 2 * u ^ 2 * 1 := by ring
        _ ≤ 2 * u ^ 2 * u := this
        _ = 2 * u ^ 3 := by ring
        _ ≤ N := hu_cube
    calc 2 * u ^ 2 - 1 + N * (u - 1) < N + N * (u - 1) := by
          have hpos2u : 0 < 2 * u ^ 2 := by positivity
          exact Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.sub_lt hpos2u Nat.one_pos) h2u) _
      _ = N * u := by
          have : N + N * (u - 1) = N * (1 + (u - 1)) := by ring
          rw [this, show 1 + (u - 1) = u by omega]
      _ ≤ N * B := Nat.mul_le_mul_left N hu_le_B
      _ < p := hNB_lt_p
  -- Verify `T1 ≤ 2 * c` via `u`
  have hT1_le : 2 * u ^ 2 - 1 + N * (u - 1) + N * (2 * u - 1) ≤ u ^ 2 * (2 * c) := by
    have hcore : 3 * N ≤ u * (2 * c - 2) := by
      dsimp only [u]; rw [hNdef, hcdef]
      by_cases h0 : ν % 3 = 0
      · rw [ite_eq_left h0]
        have he1 : (2 * ν + 2) / 3 = 2 * m := by omega
        have hνeq : ν = 3 * m := by omega
        rw [he1]
        have h2m : 64 ≤ 2 ^ (2 * m) := by
          calc 64 = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h3N : 3 * 2 ^ ν = 96 * 2 ^ (m - 5) * 2 ^ (2 * m) := by
          calc 3 * 2 ^ ν = 3 * (2 ^ 5 * 2 ^ (m - 5) * 2 ^ (2 * m)) := by
                rw [← pow_add, ← pow_add]; congr 2; omega
            _ = 96 * 2 ^ (m - 5) * 2 ^ (2 * m) := by ring
        rw [h3N]
        have hmul : 96 * 2 ^ (2 * m) ≤ 25 * (4 * 2 ^ (2 * m) - 2) := by omega
        calc 96 * 2 ^ (m - 5) * 2 ^ (2 * m) = 2 ^ (m - 5) * (96 * 2 ^ (2 * m)) := by ring
          _ ≤ 2 ^ (m - 5) * (25 * (4 * 2 ^ (2 * m) - 2)) := Nat.mul_le_mul_left _ hmul
          _ = 25 * 2 ^ (m - 5) * (2 * (2 * 2 ^ (2 * m)) - 2) := by ring
      · by_cases h1 : ν % 3 = 1
        · rw [ite_eq_right h0, ite_eq_left h1]
          have he1 : (2 * ν + 2) / 3 = 2 * m + 1 := by omega
          have hνeq : ν = 3 * m + 1 := by omega
          rw [he1]
          have h2m : 64 ≤ 2 ^ (2 * m + 1) := by
            calc 64 = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3N : 3 * 2 ^ ν = 2 ^ m * (3 * 2 ^ (2 * m + 1)) := by
            rw [mul_left_comm, ← pow_add]; congr 2; omega
          rw [h3N]
          exact Nat.mul_le_mul_left _ (by omega)
        · rw [ite_eq_right h0, ite_eq_right h1]
          have he1 : (2 * ν + 2) / 3 = 2 * m + 2 := by omega
          have hνeq : ν = 3 * m + 2 := by omega
          rw [he1]
          have h2m : 64 ≤ 2 ^ (2 * m + 2) := by
            calc 64 = 2 ^ 6 := by norm_num
              _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h3N : 3 * 2 ^ ν = 12 * 2 ^ (m - 2) * 2 ^ (2 * m + 2) := by
            calc 3 * 2 ^ ν = 3 * (2 ^ 2 * 2 ^ (m - 2) * 2 ^ (2 * m + 2)) := by
                  rw [← pow_add, ← pow_add]; congr 2; omega
              _ = 12 * 2 ^ (m - 2) * 2 ^ (2 * m + 2) := by ring
          rw [h3N]
          have hmul : 12 * 2 ^ (2 * m + 2) ≤ 5 * (4 * 2 ^ (2 * m + 2) - 2) := by omega
          calc 12 * 2 ^ (m - 2) * 2 ^ (2 * m + 2) = 2 ^ (m - 2) * (12 * 2 ^ (2 * m + 2)) := by ring
            _ ≤ 2 ^ (m - 2) * (5 * (4 * 2 ^ (2 * m + 2) - 2)) := Nat.mul_le_mul_left _ hmul
            _ = 5 * 2 ^ (m - 2) * (2 * (2 * 2 ^ (2 * m + 2)) - 2) := by ring
    have hc2 : 2 ≤ 2 * c := by
      have : 1 ≤ 2 ^ ((2 * ν + 2) / 3) := Nat.one_le_pow _ _ (by norm_num)
      rw [hcdef]; omega
    calc 2 * u ^ 2 - 1 + N * (u - 1) + N * (2 * u - 1)
        ≤ 2 * u ^ 2 + 3 * N * u := by
            have h1 : N * (u - 1) ≤ N * u := Nat.mul_le_mul_left N (Nat.sub_le u 1)
            have h2 : N * (2 * u - 1) ≤ 2 * N * u := by
              have := Nat.mul_le_mul_left N (Nat.sub_le (2 * u) 1); linarith
            calc 2 * u ^ 2 - 1 + N * (u - 1) + N * (2 * u - 1)
                ≤ 2 * u ^ 2 + N * u + 2 * N * u := by omega
              _ = 2 * u ^ 2 + 3 * N * u := by ring
      _ = 2 * u ^ 2 + u * (3 * N) := by ring
      _ ≤ 2 * u ^ 2 + u * (u * (2 * c - 2)) := Nat.add_le_add_left (Nat.mul_le_mul_left u hcore) _
      _ = u ^ 2 * (2 + (2 * c - 2)) := by ring
      _ = u ^ 2 * (2 * c) := by rw [show 2 + (2 * c - 2) = 2 * c by omega]
  -- Verify `T2 ≤ 2 * c` via `B` and `D = N / B`
  set D := N / B with hDdef
  have hB2_le : 2 * B ^ 2 + 19 ≤ 2 * c := by
    dsimp only [B]; rw [hcdef]
    by_cases h0 : ν % 3 = 0
    · rw [ite_eq_left h0]
      have he1 : (2 * ν + 2) / 3 = 2 * m := by omega
      rw [he1]
      have h2m : 4096 ≤ 2 ^ (2 * m) := by
        calc 4096 = 2 ^ 12 := by norm_num
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hcalc : (21 * 2 ^ (m - 4)) ^ 2 * 256 = 441 * 2 ^ (2 * m) := by
        calc (21 * 2 ^ (m - 4)) ^ 2 * 256 = 441 * (2 ^ (2 * (m - 4)) * 2 ^ 8) := by
              rw [mul_pow, ← pow_mul, mul_comm (m - 4) 2]; ring
          _ = 441 * 2 ^ (2 * (m - 4) + 8) := by rw [← pow_add]
          _ = 441 * 2 ^ (2 * m) := by congr 2; omega
      have : (2 * (21 * 2 ^ (m - 4)) ^ 2 + 19) * 256 ≤ (4 * 2 ^ (2 * m)) * 256 := by
        nlinarith [hcalc, h2m]
      have hfin := Nat.le_of_mul_le_mul_right this (by norm_num : 0 < 256)
      linarith
    · by_cases h1 : ν % 3 = 1
      · rw [ite_eq_right h0, ite_eq_left h1]
        have he1 : (2 * ν + 2) / 3 = 2 * m + 1 := by omega
        rw [he1]
        have h2m : 8192 ≤ 2 ^ (2 * m + 1) := by
          calc 8192 = 2 ^ 13 := by norm_num
            _ ≤ 2 ^ (2 * m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcalc : (13 * 2 ^ (m - 3)) ^ 2 * 128 = 169 * 2 ^ (2 * m + 1) := by
          calc (13 * 2 ^ (m - 3)) ^ 2 * 128 = 169 * (2 ^ (2 * (m - 3)) * 2 ^ 7) := by
                rw [mul_pow, ← pow_mul, mul_comm (m - 3) 2]; ring
            _ = 169 * 2 ^ (2 * (m - 3) + 7) := by rw [← pow_add]
            _ = 169 * 2 ^ (2 * m + 1) := by congr 2; omega
        have : (2 * (13 * 2 ^ (m - 3)) ^ 2 + 19) * 128 ≤ (4 * 2 ^ (2 * m + 1)) * 128 := by
          nlinarith [hcalc, h2m]
        have hfin := Nat.le_of_mul_le_mul_right this (by norm_num : 0 < 128)
        linarith
      · rw [ite_eq_right h0, ite_eq_right h1]
        have he1 : (2 * ν + 2) / 3 = 2 * m + 2 := by omega
        rw [he1]
        have h2m : 16384 ≤ 2 ^ (2 * m + 2) := by
          calc 16384 = 2 ^ 14 := by norm_num
            _ ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hcalc : (2 ^ (m + 1)) ^ 2 = 2 ^ (2 * m + 2) := by
          rw [← pow_mul]; congr 1; omega
        rw [hcalc]; omega
  have hB2_N : 2 * B ≤ N := by
    have h1 : 4 * 2 ^ m ≤ 2 ^ ν := by
      have h4 : 2 ^ 2 * 2 ^ m ≤ 2 ^ ν := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h4; exact h4
    omega
  have hD_pos : 1 ≤ D := (Nat.le_div_iff_mul_le hB_pos).mpr (by omega)
  have hDB : D * B ≤ N := Nat.div_mul_le_self N B
  have hcond_D : 2 * D ≤ B ^ 2 := by
    have : 2 * D * B ≤ B ^ 2 * B := by
      calc 2 * D * B = 2 * (D * B) := by ring
        _ ≤ 2 * N := Nat.mul_le_mul_left 2 hDB
        _ ≤ B ^ 3 := hB_cube
        _ = B ^ 2 * B := by ring
    exact Nat.le_of_mul_le_mul_right this hB_pos
  have hT2_le : D - 1 + N * (B - 1) + N * (B - 1) ≤ D * (2 * c) := by
    have hBD : B * D + N % B = N := Nat.div_add_mod N B
    have hmod : N % B < B := Nat.mod_lt N hB_pos
    have hN_le : N ≤ B * (D + 1) := by nlinarith
    have hD_ge8 : 8 ≤ D := by
      rw [hDdef, Nat.le_div_iff_mul_le hB_pos]
      have h16 : 16 * 2 ^ m ≤ N := by
        have h4 : 2 ^ 4 * 2 ^ m ≤ 2 ^ ν := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hNdef]; norm_num at h4; exact h4
      linarith [hB_le]
    have hB3_le : B ^ 3 ≤ 8 * N := by
      calc B ^ 3 ≤ (2 * 2 ^ m) ^ 3 := Nat.pow_le_pow_left hB_le 3
        _ = 8 * 2 ^ (3 * m) := by rw [mul_pow, ← pow_mul, mul_comm m 3]; norm_num
        _ ≤ 8 * 2 ^ ν := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hB2_le_9D : B ^ 2 ≤ 9 * D := by
      have : B ^ 2 * B ≤ 9 * D * B := by
        calc B ^ 2 * B = B ^ 3 := by ring
          _ ≤ 8 * N := hB3_le
          _ ≤ 8 * (B * (D + 1)) := Nat.mul_le_mul_left 8 hN_le
          _ = (8 * D + 8) * B := by ring
          _ ≤ 9 * D * B := Nat.mul_le_mul_right B (by omega)
      exact Nat.le_of_mul_le_mul_right this hB_pos
    have hNB : N * (B - 1) ≤ B ^ 2 * D + B ^ 2 := by
      calc N * (B - 1) ≤ (B * (D + 1)) * B := Nat.mul_le_mul hN_le (Nat.sub_le B 1)
        _ = B ^ 2 * D + B ^ 2 := by ring
    calc D - 1 + N * (B - 1) + N * (B - 1)
        ≤ D + (B ^ 2 * D + B ^ 2) + (B ^ 2 * D + B ^ 2) := by omega
      _ = (2 * B ^ 2 + 1) * D + 2 * B ^ 2 := by ring
      _ ≤ (2 * B ^ 2 + 1) * D + 18 * D := by linarith [hB2_le_9D]
      _ = D * (2 * B ^ 2 + 19) := by ring
      _ ≤ D * (2 * c) := Nat.mul_le_mul_left D hB2_le
  -- Dispatch all three subcases of `IsOther Φ Z`
  intro Z hoth S hS
  set A : F := Φ Z
  set Bf : F := Φ (X * Z)
  set Cf : F := Φ (X ^ 2 * Z)
  have hBne : Bf ≠ 0 := hoth.1
  have hAC : ¬ (A = 0 ∧ Cf = 0) := hoth.2.1
  have hdet : Bf ^ 2 ≠ A * Cf := hoth.2.2
  have heq_of : ∀ x y, Φ (Z * ((X - C x) * (X - C y))) = 0 →
      A * (x * y) - Bf * (x + y) + Cf = 0 := by
    intro x y h0
    have hexp : Z * ((X - C x) * (X - C y)) = (C (x * y)) * Z - C (x + y) * (X * Z) + X ^ 2 * Z := by
      simp only [map_add, map_mul]; ring
    rw [hexp, map_add, map_sub, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul] at h0
    linear_combination h0
  by_cases hA0 : A = 0
  · have hC0 : Cf ≠ 0 := fun hc => hAC ⟨hA0, hc⟩
    have hS' : ∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ∈ G ∧ y ∈ G ∧ x + y = Cf / Bf := by
      intro s hs
      obtain ⟨x, y, hxy, rfl, hx, hy, h0⟩ := hS s hs
      have h := heq_of x y h0
      rw [hA0, zero_mul, zero_sub] at h
      refine ⟨x, y, hxy, rfl, hx, hy, ?_⟩
      field_simp [hBne]; linear_combination -h
    have hbd := card_pairs_sum_eq_le (p := p) hN_even hD_pos hB_pos hDB hcond_D hNB_lt_p.le
      hpow (div_ne_zero hC0 hBne) S hS'
    have hfin := Nat.le_of_mul_le_mul_left (hbd.trans hT2_le) (by omega : 0 < D)
    omega
  · by_cases hC0 : Cf = 0
    · set Ginv : Finset F := G.image (fun x => x⁻¹)
      set Sinv : Finset (Finset F) := S.image (fun s => s.image (fun x => x⁻¹))
      have hGinv_pow : ∀ z ∈ Ginv, z ^ N = 1 := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        rw [inv_pow, hpow x hx, inv_one]
      have hSinv_card : Sinv.card = S.card :=
        card_image_of_injOn fun s1 _ s2 _ h => by
          ext z; have := Finset.ext_iff.mp h z⁻¹
          simp only [mem_image] at this
          constructor
          · intro hz
            obtain ⟨w, hw, hwz⟩ := this.mp ⟨z, hz, rfl⟩
            exact (inv_injective hwz) ▸ hw
          · intro hz
            obtain ⟨w, hw, hwz⟩ := this.mpr ⟨z, hz, rfl⟩
            exact (inv_injective hwz) ▸ hw
      have hSinv : ∀ t ∈ Sinv, ∃ x y, x ≠ y ∧ t = {x, y} ∧ x ∈ Ginv ∧ y ∈ Ginv ∧
          x + y = A / Bf := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
        obtain ⟨x, y, hxy, rfl, hx, hy, h0⟩ := hS s hs
        have h := heq_of x y h0
        rw [hC0, add_zero] at h
        have hx0 : x ≠ 0 := fun h' => by
          have h00 := hpow 0 (h' ▸ hx); rw [zero_pow (by positivity)] at h00; exact zero_ne_one h00
        have hy0 : y ≠ 0 := fun h' => by
          have h00 := hpow 0 (h' ▸ hy); rw [zero_pow (by positivity)] at h00; exact zero_ne_one h00
        refine ⟨x⁻¹, y⁻¹, fun he => hxy (inv_injective he), by simp [image_insert],
          mem_image.mpr ⟨x, hx, rfl⟩, mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
        field_simp [hBne, hx0, hy0]; linear_combination -h
      have hbd := card_pairs_sum_eq_le (p := p) hN_even hD_pos hB_pos hDB hcond_D hNB_lt_p.le
        hGinv_pow (div_ne_zero hA0 hBne) Sinv hSinv
      rw [hSinv_card] at hbd
      have hfin := Nat.le_of_mul_le_mul_left (hbd.trans hT2_le) (by omega : 0 < D)
      omega
    · have hS' : ∀ s ∈ S, ∃ x y, x ≠ y ∧ s = {x, y} ∧ x ∈ G ∧ y ∈ G ∧
          A * (x * y) - Bf * (x + y) + Cf = 0 := by
        intro s hs
        obtain ⟨x, y, hxy, rfl, hx, hy, h0⟩ := hS s hs
        exact ⟨x, y, hxy, rfl, hx, hy, heq_of x y h0⟩
      have hbd := card_pairs_general_le hp hu_pos hu_cube hchar_u hpow hA0 hBne hC0 hdet S hS'
      have hfin := Nat.le_of_mul_le_mul_left (hbd.trans hT1_le) (by positivity : 0 < u ^ 2)
      omega

end CollisionField

/-! ## 2. Sharp anchored-class bound & char-`p` universal dyadic numeric step -/

section NumericCharP

private theorem choose_mul_choose_le_cp (a b i j : ℕ) :
    a.choose i * b.choose j ≤ (a + b).choose (i + j) := by
  rw [Nat.add_choose_eq]
  have hmem : (i, j) ∈ antidiagonal (i + j) := mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) hmem

private theorem choose_pow_le_choose_mul_cp (d N q : ℕ) :
    N.choose q ^ d ≤ (d * N).choose (d * q) := by
  induction d with
  | zero => simp
  | succ d ih =>
      rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
      exact (Nat.mul_le_mul_right _ ih).trans (choose_mul_choose_le_cp (d * N) N (d * q) q)

private theorem choose_le_choose_of_two_mul_le_cp {n a b : ℕ} (hab : a ≤ b) (hb : 2 * b ≤ n) :
    n.choose a ≤ n.choose b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
      refine (ih (by omega)).trans ?_
      have h := Nat.choose_succ_right_eq n k
      have hle : (k + 1) * n.choose k ≤ (n - k) * n.choose k := Nat.mul_le_mul_right _ (by omega)
      rw [mul_comm (n - k) (n.choose k), ← h] at hle
      exact Nat.le_of_mul_le_mul_right (by linarith) (by omega : 0 < k + 1)

private theorem two_pow_le_choose_cp {n m : ℕ} (hm : 3 ≤ m) (h2m : 2 * m ≤ n) :
    2 ^ m ≤ n.choose m := by
  have hlin : ∀ t : ℕ, 3 ≤ t → 2 * t + 1 ≤ 2 ^ t := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 : 2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
  have h3 : (2 * m + 1) * 2 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
    calc (2 * m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (hlin m hm)
      _ = 4 ^ m := h2
      _ ≤ (2 * m + 1) * (2 * m).choose m := h1
  exact (Nat.le_of_mul_le_mul_left h3 (by omega)).trans (Nat.choose_le_choose m h2m)

private theorem alt_sum_choose_cp (N s : ℕ) (hN : 1 ≤ N) (hs : s < N) :
    ∑ u ∈ range (s + 1), (-1 : ℤ) ^ u * (N.choose u : ℤ) = (-1 : ℤ) ^ s * ((N - 1).choose s : ℤ) := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have hpas : N.choose (s + 1) = (N - 1).choose s + (N - 1).choose (s + 1) := by
        have := Nat.choose_succ_succ (N - 1) s
        rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, show N - 1 + 1 = N by omega] at this
      rw [hpas]; push_cast; rw [pow_succ (-1 : ℤ) s]; ring

private theorem coeff_div_X_add_one_cp (Q R : ℂ[X]) (hQR : (X + C 1) * Q = R) (l : ℕ) :
    Q.coeff l = (-1 : ℂ) ^ l * ∑ t ∈ range (l + 1), (-1 : ℂ) ^ t * R.coeff t := by
  have h0 : Q.coeff 0 = R.coeff 0 := by
    rw [← hQR, add_mul, coeff_add, coeff_X_mul_zero, coeff_C_mul, one_mul, zero_add]
  have hs : ∀ i, Q.coeff (i + 1) = R.coeff (i + 1) - Q.coeff i := by
    intro i; rw [← hQR, add_mul, coeff_add, coeff_X_mul, coeff_C_mul, one_mul]; ring
  induction l with
  | zero => simp [h0]
  | succ l ih =>
      rw [hs, ih, Finset.sum_range_succ, pow_succ (-1 : ℂ) l]
      have hsq2 : (-1 : ℂ) ^ (l * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
      rw [show l + 1 + 1 = (l + 1) + 1 by rfl, Finset.sum_range_succ (n := l + 1),
        Finset.sum_range_succ (n := l), pow_succ (-1 : ℂ) l]
      ring_nf; rw [hsq2]; ring

private theorem norm_coeff_div_X_add_one_even_pow_cp (d N l : ℕ) (hd : 0 < d) (hev : Even d)
    (hN : 1 ≤ N) (hl : l < d * N) (Q : ℂ[X]) (hQR : (X + C 1) * Q = (X ^ d - 1) ^ N) :
    ‖Q.coeff l‖ = ((N - 1).choose (l / d) : ℝ) := by
  rw [coeff_div_X_add_one_cp Q _ hQR l]
  have hsum : ∑ t ∈ range (l + 1), (-1 : ℂ) ^ t * ((X ^ d - 1 : ℂ[X]) ^ N).coeff t
      = (-1 : ℂ) ^ N * ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ) := by
    have hrewrite : ∀ t ∈ range (l + 1),
        (-1 : ℂ) ^ t * ((X ^ d - 1 : ℂ[X]) ^ N).coeff t
        = if d ∣ t then (-1 : ℂ) ^ (N - t / d) * (N.choose (t / d) : ℂ) else 0 := by
      intro t ht
      rw [coeff_X_pow_sub_one_pow]
      by_cases hdvd : d ∣ t
      · rw [ite_eq_left hdvd]; obtain ⟨u, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ hd]
        have hu_le : u ≤ N := (Nat.lt_of_mul_lt_mul_left
          (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp ht)) hl)).le
        have hsing : ∑ k ∈ range (N + 1),
            (if d * u = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0)
            = (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
          rw [Finset.sum_eq_single u]
          · simp
          · intro k _ hne; simp [(Nat.mul_left_cancel_iff hd).not.mpr hne.symm]
          · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot
        rw [hsing, pow_mul, hev.neg_one_pow, one_pow, one_mul]
      · rw [ite_eq_right hdvd]
        have hzero : ∑ k ∈ range (N + 1),
            (if t = d * k then (-1 : ℂ) ^ (N - k) * (N.choose k : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by split_ifs with heq; exact absurd ⟨k, heq⟩ hdvd; rfl
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_filter]
    have hbij : ∑ t ∈ (range (l + 1)).filter (fun t => d ∣ t),
          (-1 : ℂ) ^ (N - t / d) * (N.choose (t / d) : ℂ)
        = ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ (N - u) * (N.choose u : ℂ) := by
      refine Finset.sum_nbij (fun t => t / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        exact mem_range.mpr (Nat.lt_succ_iff.mpr
          (Nat.div_le_div_right (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp ht).1))))
      · intro t1 ht1 t2 ht2 heq
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (mem_filter.mp ht1).2, heq,
          Nat.mul_div_cancel' (mem_filter.mp ht2).2]
      · intro u hu
        have hul : u ≤ l / d := Nat.lt_succ_iff.mp (mem_range.mp hu)
        refine ⟨d * u, mem_filter.mpr ⟨mem_range.mpr ?_, dvd_mul_right d u⟩,
          Nat.mul_div_cancel_left u hd⟩
        have : d * u ≤ l := (Nat.mul_le_mul_left d hul).trans (Nat.mul_div_le l d)
        omega
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huN : u ≤ N := (Nat.lt_succ_iff.mp (mem_range.mp hu)).trans
      ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hl)).le
    rw [← mul_assoc]; congr 1
    have hpow : (-1 : ℂ) ^ N = (-1 : ℂ) ^ (N - u) * (-1 : ℂ) ^ u := by
      rw [← pow_add, Nat.sub_add_cancel huN]
    rw [hpow, mul_assoc, ← mul_pow]; norm_num
  rw [hsum]
  have halt : ∑ u ∈ range (l / d + 1), (-1 : ℂ) ^ u * (N.choose u : ℂ)
      = (-1 : ℂ) ^ (l / d) * ((N - 1).choose (l / d) : ℂ) := by
    have h := congrArg (fun z : ℤ => (z : ℂ))
      (alt_sum_choose_cp N (l / d) hN ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact hl)))
    simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using h
  rw [halt]; simp [norm_pow]

private theorem cnt_erase_zero_le_sharp_cp {ν k s : ℕ} (h2k : 2 * k ≤ 2 ^ ν) (hk2 : 2 ≤ k)
    (hs : s < 2 ^ ν) :
    ((2 ^ ν * cnt (2 ^ ν) ((range (2 ^ ν)).erase 0) (2 ^ ν - k - 2) s : ℕ) : ℝ)
      ≤ ((2 ^ ν - 1).choose (2 ^ ν - k - 2) : ℝ)
        + ((2 ^ ν - 1 : ℕ) : ℝ) * Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
  have hω := Complex.isPrimitiveRoot_exp (2 ^ ν) (by positivity)
  have hn : 0 < 2 ^ ν := by positivity
  set A := (range (2 ^ ν)).erase 0
  set m := 2 ^ ν - k - 2
  have h := orth hω hn A m s hs
  have hcard : A.card = 2 ^ ν - 1 := by
    rw [card_erase_of_mem (mem_range.mpr hn), card_range]
  rw [sum_range_split _ hn, pow_zero, one_pow, one_mul, esum_one, hcard] at h
  have hrest : ‖∑ j ∈ Ico 1 (2 ^ ν), (Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) ^ (2 ^ ν - s)
      * esum A m (Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j)‖
      ≤ ((2 ^ ν - 1 : ℕ) : ℝ) * Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ Ico 1 (2 ^ ν),
        ‖(Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) ^ (2 ^ ν - s)
          * esum A m (Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j)‖
        ≤ Real.sqrt (max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℝ) := by
      intro j hj
      rw [mem_Ico] at hj
      rw [norm_mul, norm_pow, norm_pow]
      have hnorm : ‖Complex.exp (2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ ν)‖ = 1 := by
        rw [show 2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ ν
            = ↑(2 * Real.pi / (2 : ℝ) ^ ν) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hnorm, one_pow, one_pow, one_mul]
      obtain ⟨d, hd0, hev, hdvd, -, hη⟩ := order_facts hω (by omega : 0 < j) hj.2
      rw [esum_eq_coeff _ _ (by rw [hcard]; omega), hcard]
      obtain ⟨c, hc⟩ := hdvd
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | hpos
        · subst h0; simp at hc
        · exact hpos
      have hQR : (X + C 1) * ∏ a ∈ A, (X + C ((Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) ^ a))
          = (X ^ d - 1) ^ c := by
        rw [← prod_X_add_C_range_mul hd0 hev hη c, ← hc]
        simpa [A] using mul_prod_erase (range (2 ^ ν))
          (fun x => X + C ((Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) ^ x))
          (mem_range.mpr hn)
      rw [show 2 ^ ν - 1 - m = k + 1 by omega,
        norm_coeff_div_X_add_one_even_pow_cp d c (k + 1) hd0 hev hc1 (by rw [← hc]; omega) _ hQR]
      have hd2 : 2 ≤ d := by obtain ⟨t, ht⟩ := hev; omega
      set q := (k + 1) / d
      have hdq_le : d * q ≤ k + 1 := Nat.mul_div_le (k + 1) d
      have hch_le : (2 ^ ν).choose (d * q) ≤ max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) := by
        rcases le_or_gt (d * q) k with hle | hgt
        · exact (choose_le_choose_of_two_mul_le_cp hle h2k).trans (le_max_left _ _)
        · rw [show d * q = k + 1 by omega]; exact le_max_right _ _
      have hsq : ((c - 1).choose q) ^ 2 ≤ max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) :=
        calc ((c - 1).choose q) ^ 2
            ≤ (c.choose q) ^ 2 := Nat.pow_le_pow_left (Nat.choose_le_choose q (by omega)) 2
          _ ≤ (c.choose q) ^ d := Nat.pow_le_pow_right
              (Nat.choose_pos (Nat.le_of_mul_le_mul_left (by omega : d * q ≤ d * c) hd0)) hd2
          _ ≤ (d * c).choose (d * q) := choose_pow_le_choose_mul_cp d c q
          _ = (2 ^ ν).choose (d * q) := by rw [← hc]
          _ ≤ max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) := hch_le
      refine Real.le_sqrt_of_sq_le ?_
      have hsqR : (((c - 1).choose q : ℕ) : ℝ) ^ 2
          ≤ ((max ((2 ^ ν).choose k) ((2 ^ ν).choose (k + 1)) : ℕ) : ℝ) := by
        exact_mod_cast hsq
      rwa [Nat.cast_max] at hsqR
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hc : ((((2 ^ ν * cnt (2 ^ ν) A m s : ℕ) : ℝ) - (((2 ^ ν - 1).choose m : ℕ) : ℝ) : ℝ) : ℂ)
      = ∑ j ∈ Ico 1 (2 ^ ν), (Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) ^ (2 ^ ν - s)
          * esum A m (Complex.exp (2 * Real.pi * Complex.I / 2 ^ ν) ^ j) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast, h, add_sub_cancel_left]
    refine sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [← hc, Complex.norm_real, Real.norm_eq_abs] at hrest
  linarith [(le_abs_self _).trans hrest]

private theorem affine_plus_inv_max_cp (A B E t t₁ t₂ : ℝ)
    (_hA : 0 ≤ A) (hB : 0 ≤ B) (ht2 : 0 < t₂) (hle1 : t₂ ≤ t) (hle2 : t ≤ t₁) :
    A * (2 * t - (E - 2)) + B / t ≤
      max (A * (2 * t₁ - (E - 2)) + B / t₁) (A * (2 * t₂ - (E - 2)) + B / t₂) := by
  have htpos : 0 < t := lt_of_lt_of_le ht2 hle1
  have ht1pos : 0 < t₁ := lt_of_lt_of_le htpos hle2
  rcases eq_or_lt_of_le (hle1.trans hle2) with heq | hlt
  · rw [le_antisymm hle2 (heq ▸ hle1)]; exact le_max_left _ _
  · set lam : ℝ := (t - t₂) / (t₁ - t₂)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
    have hlam1 : 0 ≤ 1 - lam := by
      have : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith); linarith
    have hlin : t = lam * t₁ + (1 - lam) * t₂ := by dsimp only [lam]; field_simp; ring
    have hinv : 1 / t ≤ lam * (1 / t₁) + (1 - lam) * (1 / t₂) := by
      have hkey : (t₁ - t₂) * (t₁ * t₂) ≤ (t - t₂) * t * t₂ + (t₁ - t) * t * t₁ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hle2)
          (mul_nonneg (sub_nonneg.mpr hle1) (sub_nonneg.mpr hlt.le))]
      have hden : 0 < t * t₁ * t₂ * (t₁ - t₂) := by positivity
      dsimp only [lam]; field_simp; linarith
    have haff : A * (2 * t - (E - 2)) = lam * (A * (2 * t₁ - (E - 2)))
        + (1 - lam) * (A * (2 * t₂ - (E - 2))) := by rw [hlin]; ring
    have hBinv : B / t ≤ lam * (B / t₁) + (1 - lam) * (B / t₂) := by
      have := mul_le_mul_of_nonneg_left hinv hB
      simpa only [div_eq_mul_inv, one_div, one_mul, mul_add, mul_left_comm] using this
    set v1 := A * (2 * t₁ - (E - 2)) + B / t₁
    set v2 := A * (2 * t₂ - (E - 2)) + B / t₂
    calc A * (2 * t - (E - 2)) + B / t
        ≤ lam * v1 + (1 - lam) * v2 := by dsimp only [v1, v2]; linarith
      _ ≤ lam * max v1 v2 + (1 - lam) * max v1 v2 := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max v1 v2 := by ring

private theorem numeric_charP_finish {q α β e P Fc M S t : ℝ}
    (hqpos : 0 < q) (hα0 : 0 ≤ α) (he : 31 ≤ e) (hP : 0 < P)
    (hF0 : 0 ≤ Fc) (hF : Fc ≤ (1 - 99 / (100 * q)) * P) (hS : S ≤ β * P)
    (hα_end : α * (e - 1) / (e - 2) + β < 99 / (100 * q))
    (hα_mid : 2 * α * (e - 1) / (e - 2) + β < 29 / 31)
    (ht_lo : e / 2 - 1 ≤ t) (ht_hi : t ≤ e - 2)
    (hM' : M * (e * t) + Fc * (2 * t * (e - 2 - t)) ≤ (α * (e - 1) * P) * e) :
    Fc + M + S < P := by
  have hepos : 0 < e := by linarith
  have htpos : 0 < t := by linarith
  have hfac : (M + Fc * (2 * (e - 2 - t) / e)) * t * e
      = M * (e * t) + Fc * (2 * t * (e - 2 - t)) := by field_simp
  have hdiv : M + Fc * (2 * (e - 2 - t) / e) ≤ α * (e - 1) * P / t := by
    rw [le_div_iff₀ htpos]
    exact le_of_mul_le_mul_right (by rw [hfac]; exact hM') hepos
  have hFrw : Fc - Fc * (2 * (e - 2 - t) / e) = (Fc / e) * (2 * t - (e - 4)) := by field_simp; ring
  have hFM : Fc + M ≤ (Fc / e) * (2 * t - (e - 4)) + (α * (e - 1) * P) / t := by linarith
  have hB0 : 0 ≤ α * (e - 1) * P := mul_nonneg (mul_nonneg hα0 (by linarith)) hP.le
  have hconv := affine_plus_inv_max_cp (Fc / e) (α * (e - 1) * P) (e - 2) t (e - 2) (e / 2 - 1)
    (div_nonneg hF0 hepos.le) hB0 (by linarith) ht_lo ht_hi
  have hconv' : (Fc / e) * (2 * t - (e - 4)) + (α * (e - 1) * P) / t ≤
      max ((Fc / e) * (2 * (e - 2) - (e - 4)) + (α * (e - 1) * P) / (e - 2))
          ((Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + (α * (e - 1) * P) / (e / 2 - 1)) := by
    simpa only [show e - 2 - 2 = e - 4 by ring] using hconv
  have hend1 : (Fc / e) * (2 * (e - 2) - (e - 4)) + (α * (e - 1) * P) / (e - 2) + S < P := by
    have hF1 : (Fc / e) * (2 * (e - 2) - (e - 4)) = Fc := by field_simp; ring
    have hB1 : (α * (e - 1) * P) / (e - 2) = (α * (e - 1) / (e - 2)) * P := by ring
    have hmul : ((1 - 99 / (100 * q)) + α * (e - 1) / (e - 2) + β) * P < 1 * P :=
      mul_lt_mul_of_pos_right (by linarith) hP
    rw [hF1, hB1]; linarith
  have hend2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) + (α * (e - 1) * P) / (e / 2 - 1) + S < P := by
    have hFc_le_P : Fc ≤ P := by
      have : 0 < 99 / (100 * q) := div_pos (by norm_num) (mul_pos (by norm_num) hqpos)
      nlinarith
    have hF2 : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) ≤ (2 / 31) * P := by
      have heq : (Fc / e) * (2 * (e / 2 - 1) - (e - 4)) = 2 * Fc / e := by ring
      rw [heq, show (2 / 31) * P = 2 * P / 31 by ring]
      exact div_le_div₀ (by positivity) (by linarith) (by norm_num) he
    have hB2 : (α * (e - 1) * P) / (e / 2 - 1) = (2 * α * (e - 1) / (e - 2)) * P := by
      have hne : e - 2 ≠ 0 := by linarith
      field_simp
    have hmul : (2 * α * (e - 1) / (e - 2) + β) * P < (29 / 31) * P :=
      mul_lt_mul_of_pos_right hα_mid hP
    rw [hB2]; linarith
  rcases le_max_iff.mp hconv' with h1 | h2 <;> linarith

private theorem numeric_charP_j2 {q e j Fc M S L P : ℕ} {α β : ℝ}
    (hqpos : (0 : ℝ) < (q : ℝ)) (hα0 : 0 ≤ α) (her : (31 : ℝ) ≤ (e : ℝ))
    (hPposR : (0 : ℝ) < (P : ℝ)) (hj1 : 1 ≤ j) (hje : j + 1 ≤ e)
    (hF_rat : (Fc : ℝ) ≤ (1 - 99 / (100 * (q : ℝ))) * (P : ℝ))
    (hS_rat : (S : ℝ) ≤ β * (P : ℝ))
    (hα_end : α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 99 / (100 * (q : ℝ)))
    (hα_mid : 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 29 / 31)
    (hLr : (L : ℝ) ≤ (Fc : ℝ) + (M : ℝ) + (S : ℝ))
    (hdcr : (Fc : ℝ) * (2 * ((j * (e - j) - j : ℕ) : ℝ))
      + (M : ℝ) * ((e : ℝ) * ((e - 1 - min j (e - j) : ℕ) : ℝ))
      ≤ (α * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ)) :
    (L : ℝ) < (P : ℝ) := by
  by_cases hcase : 2 * j ≤ e
  · rw [min_eq_left (by omega)] at hdcr
    have hjt : j * (e - j) - j = j * (e - 1 - j) := by
      calc j * (e - j) - j = j * (e - j) - j * 1 := by rw [mul_one]
        _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
        _ = j * (e - 1 - j) := by congr 1; omega
    have htr : ((e - 1 - j : ℕ) : ℝ) = (e : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hjt, Nat.cast_mul, htr] at hdcr
    have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have h2jr : 2 * (j : ℝ) ≤ (e : ℝ) := by exact_mod_cast hcase
    have hle_j : 2 * ((e : ℝ) - 1 - (j : ℝ)) * ((e : ℝ) - 2 - ((e : ℝ) - 1 - (j : ℝ)))
        ≤ 2 * ((j : ℝ) * ((e : ℝ) - 1 - (j : ℝ))) := by nlinarith only [hjr, h2jr]
    have hM' : (M : ℝ) * ((e : ℝ) * ((e : ℝ) - 1 - (j : ℝ)))
        + (Fc : ℝ) * (2 * ((e : ℝ) - 1 - (j : ℝ)) * ((e : ℝ) - 2 - ((e : ℝ) - 1 - (j : ℝ))))
        ≤ (α * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle_j (Nat.cast_nonneg (α := ℝ) Fc)
      linarith only [hdcr, this]
    exact lt_of_le_of_lt hLr (numeric_charP_finish hqpos hα0 her hPposR
      (Nat.cast_nonneg Fc) hF_rat hS_rat hα_end hα_mid
      (by linarith only [h2jr]) (by linarith only [hjr]) hM')
  · rw [min_eq_right (by omega)] at hdcr
    have hjt : j * (e - j) - j = j * (e - j - 1) := by
      calc j * (e - j) - j = j * (e - j) - j * 1 := by rw [mul_one]
        _ = j * (e - j - 1) := (Nat.mul_sub_left_distrib j (e - j) 1).symm
    have htr : ((e - 1 - (e - j) : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [show e - 1 - (e - j) = j - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
    have hrem : ((e - j - 1 : ℕ) : ℝ) = (e : ℝ) - (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hjt, Nat.cast_mul, htr, hrem] at hdcr
    have h2jr : (e : ℝ) < 2 * (j : ℝ) := by exact_mod_cast (by omega : e < 2 * j)
    have hjer : (j : ℝ) + 1 ≤ (e : ℝ) := by exact_mod_cast hje
    have hle_j : 2 * ((j : ℝ) - 1) * ((e : ℝ) - 2 - ((j : ℝ) - 1))
        ≤ 2 * ((j : ℝ) * ((e : ℝ) - (j : ℝ) - 1)) := by nlinarith only [h2jr, hjer]
    have hM' : (M : ℝ) * ((e : ℝ) * ((j : ℝ) - 1))
        + (Fc : ℝ) * (2 * ((j : ℝ) - 1) * ((e : ℝ) - 2 - ((j : ℝ) - 1)))
        ≤ (α * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle_j (Nat.cast_nonneg (α := ℝ) Fc)
      linarith only [hdcr, this]
    exact lt_of_le_of_lt hLr (numeric_charP_finish hqpos hα0 her hPposR
      (Nat.cast_nonneg Fc) hF_rat hS_rat hα_end hα_mid
      (by linarith only [h2jr]) (by linarith only [hjer]) hM')

private theorem numeric_dyadic_charP_gen (q k c3 j Fc M S L P : ℕ)
    (hq : 2 ≤ q) (hk : 32 ≤ k) (hn8 : 8 * q ^ 3 ≤ q * k)
    (hc3 : 4 * c3 * q ^ 3 ≤ q * k)
    (hj1 : 1 ≤ j) (hje : j + 1 ≤ q * k - k - 1)
    (herr : 4 * (100 * q * (q * k)) ^ 2 ≤ 2 ^ k)
    (hP : q * k * P = (q * k).choose (q * k - k - 1))
    (hF : ((q * k * Fc : ℕ) : ℝ)
      ≤ ((q * k - 1).choose (q * k - k - 2) : ℝ)
        + ((q * k - 1 : ℕ) : ℝ) * Real.sqrt (max ((q * k).choose k) ((q * k).choose (k + 1)) : ℝ))
    (hS : S * (k + 2).choose k ≤ (q * k).choose k)
    (hdc : Fc * (2 * (j * ((q * k - k - 1) - j) - j))
      + M * ((q * k - k - 1) * ((q * k - k - 1) - 1 - min j ((q * k - k - 1) - j)))
      ≤ 2 * c3 * (q * k).choose ((q * k - k - 1) - 2))
    (hL : L ≤ Fc + M + S) :
    L < P := by
  set n := q * k with hndef
  set e := n - k - 1 with hedef
  have h2k : 2 * k ≤ n := Nat.mul_le_mul_right k hq
  have he_ge : 31 ≤ e := by omega
  have hke : k + e + 1 = n := by omega
  have hk_ge : 8 * q ^ 2 ≤ k := by
    have : q * (8 * q ^ 2) ≤ q * k := by calc q * (8 * q ^ 2) = 8 * q ^ 3 := by ring
      _ ≤ q * k := hn8
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hPpos : 0 < P := Nat.pos_of_mul_pos_left (hP.symm ▸ Nat.choose_pos (by omega))
  have hPr : (n : ℝ) * (P : ℝ) = (n.choose e : ℝ) := by exact_mod_cast hP
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hkr : (8 : ℝ) * (q : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hk_ge
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have h32 : (32 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith only [h32]
  have hnr : (n : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hndef
  have her : (31 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  -- `F` upper bound
  have hF_rat : (Fc : ℝ) ≤ (1 - 99 / (100 * (q : ℝ))) * (P : ℝ) := by
    have hsym_e : n.choose (k + 1) = n.choose e := by
      rw [show k + 1 = n - e by omega, Nat.choose_symm (by omega)]
    have h1 : n * (n - 1).choose (e - 1) = e * n.choose e := by
      have := Nat.add_one_mul_choose_eq (n - 1) (e - 1)
      rw [show n - 1 + 1 = n by omega, show e - 1 + 1 = e by omega, mul_comm (n.choose e) e] at this
      exact this
    have hch_k_le : n.choose k ≤ 2 * n.choose e := by
      rw [← hsym_e]
      have hsucc := Nat.choose_succ_right_eq n k
      have hmul : k * n.choose k ≤ k * (2 * n.choose (k + 1)) := calc
        k * n.choose k ≤ (n - k) * n.choose k := Nat.mul_le_mul_right _ (by omega)
        _ = n.choose k * (n - k) := mul_comm _ _
        _ = n.choose (k + 1) * (k + 1) := hsucc.symm
        _ ≤ n.choose (k + 1) * (2 * k) := Nat.mul_le_mul_left _ (by omega)
        _ = k * (2 * n.choose (k + 1)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hmax_le : max (n.choose k) (n.choose (k + 1)) ≤ 2 * n.choose e :=
      max_le hch_k_le (by rw [hsym_e]; omega)
    have hsqrt_le : ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)
        ≤ (n.choose e : ℝ) / (100 * (q : ℝ)) := by
      have h2le : 2 ^ k ≤ n.choose k := two_pow_le_choose_cp (by omega) h2k
      have hne_ge : 2 * (100 * q * n) ^ 2 ≤ n.choose e := by
        have h1' : 2 * (2 * (100 * q * n) ^ 2) ≤ 2 * n.choose e := by
          calc 2 * (2 * (100 * q * n) ^ 2) = 4 * (100 * q * n) ^ 2 := by ring
            _ ≤ 2 ^ k := herr
            _ ≤ n.choose k := h2le
            _ ≤ 2 * n.choose e := hch_k_le
        exact Nat.le_of_mul_le_mul_left h1' (by norm_num)
      have hnat_sq : (100 * q * (n - 1)) ^ 2 * max (n.choose k) (n.choose (k + 1))
          ≤ (n.choose e) ^ 2 := by
        calc (100 * q * (n - 1)) ^ 2 * max (n.choose k) (n.choose (k + 1))
            ≤ (100 * q * n) ^ 2 * (2 * n.choose e) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le n 1)) 2) hmax_le
          _ = (2 * (100 * q * n) ^ 2) * n.choose e := by ring
          _ ≤ n.choose e * n.choose e := Nat.mul_le_mul_right _ hne_ge
          _ = (n.choose e) ^ 2 := (sq _).symm
      have hR : ((100 * q * (n - 1) : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ)
          ≤ (n.choose e : ℝ) ^ 2 := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_max] using (Nat.cast_le (α := ℝ).mpr hnat_sq)
      have hsq : (((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)) ^ 2
          ≤ ((n.choose e : ℝ) / (100 * (q : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_of_le_left (Nat.cast_nonneg _)), div_pow,
          le_div_iff₀ (by positivity)]
        rw [show ((n - 1 : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ) * (100 * (q : ℝ)) ^ 2
          = ((100 * q * (n - 1) : ℕ) : ℝ) ^ 2 * (max (n.choose k) (n.choose (k + 1)) : ℝ) by
            push_cast; ring]
        exact hR
      exact le_of_sq_le_sq hsq (div_nonneg (Nat.cast_nonneg _) (by positivity))
    have h1r : (n : ℝ) * ((n - 1).choose (e - 1) : ℝ) = (e : ℝ) * (n.choose e : ℝ) := by
      exact_mod_cast h1
    have hFr : (n : ℝ) * (Fc : ℝ) ≤ ((n - 1).choose (e - 1) : ℝ)
        + ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ) := by
      rw [show n - k - 2 = e - 1 by omega] at hF; push_cast at hF; exact hF
    have hFc1 : (Fc : ℝ) ≤ ((e : ℝ) / (n : ℝ) + 1 / (100 * (q : ℝ))) * (P : ℝ) := by
      have ht1 : ((n - 1).choose (e - 1) : ℝ) = ((e : ℝ) / (n : ℝ)) * (n.choose e : ℝ) := by
        field_simp; linarith
      have ht2 : (n.choose e : ℝ) / (100 * (q : ℝ)) = (1 / (100 * (q : ℝ))) * (n.choose e : ℝ) := by
        ring
      exact le_of_mul_le_mul_left (by rw [← hPr] at *; linarith) hnpos
    have hen : (e : ℝ) / (n : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have hker : (k : ℝ) + (e : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hke
      rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) by field_simp]
      rw [div_le_div_iff₀ hnpos hqpos]; nlinarith [hnr, hker]
    exact hFc1.trans (mul_le_mul_of_nonneg_right (by
      have : 1 / (100 * (q : ℝ)) - 1 / (q : ℝ) = -99 / (100 * (q : ℝ)) := by field_simp; ring
      have : 1 - 99 / (100 * (q : ℝ)) = 1 - 1 / (q : ℝ) + 1 / (100 * (q : ℝ)) := by field_simp; ring
      linarith) hPposR.le)
  -- `S` upper bound
  set β : ℝ := 2 * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ))
  have hS_rat : (S : ℝ) ≤ β * (P : ℝ) := by
    have hsym_e : n.choose (k + 1) = n.choose e := by
      rw [show k + 1 = n - e by omega, Nat.choose_symm (by omega)]
    have hch_k : (e + 1) * n.choose k = (k + 1) * n.choose e := by
      have := Nat.choose_succ_right_eq n k
      rw [show n - k = e + 1 by omega, hsym_e] at this; linarith
    have hch2 : 2 * (k + 2).choose k = (k + 2) * (k + 1) := by
      have hsym : (k + 2).choose k = (k + 2).choose 2 := by
        rw [← Nat.choose_symm (by omega : k ≤ k + 2)]; congr 1; omega
      rw [hsym, Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 2)).two_dvd
    have hS1 : S * (k + 2) * (e + 1) ≤ 2 * n.choose e := by
      have h1 : S * (2 * (k + 2).choose k) ≤ 2 * n.choose k := by linarith
      rw [hch2] at h1
      have h3 : (k + 1) * (S * (k + 2) * (e + 1)) ≤ (k + 1) * (2 * n.choose e) := by
        calc (k + 1) * (S * (k + 2) * (e + 1)) = (S * ((k + 2) * (k + 1))) * (e + 1) := by ring
          _ ≤ (2 * n.choose k) * (e + 1) := Nat.mul_le_mul_right _ h1
          _ = 2 * ((e + 1) * n.choose k) := by ring
          _ = 2 * ((k + 1) * n.choose e) := by rw [hch_k]
          _ = (k + 1) * (2 * n.choose e) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
    have hS1r : (S : ℝ) * (((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ)) ≤ 2 * (n : ℝ) * (P : ℝ) := by
      have hc : ((S * (k + 2) * (e + 1) : ℕ) : ℝ) ≤ ((2 * n.choose e : ℕ) : ℝ) := Nat.cast_le.mpr hS1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← hPr] at hc; linarith
    dsimp only [β]
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))]
    exact hS1r
  -- `C` identity and `α ≤ 1 / (2 * q)`
  set α : ℝ := 2 * (c3 : ℝ) * (n : ℝ) / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ))
  have hα0 : 0 ≤ α := by dsimp only [α]; positivity
  have hC_eq : (2 * (c3 : ℝ) * (n.choose (e - 2) : ℝ))
      = α * (e : ℝ) * ((e : ℝ) - 1) * (P : ℝ) := by
    have he1r : ((e - 1 : ℕ) : ℝ) = (e : ℝ) - 1 := by
      have : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by exact_mod_cast (by omega : e - 1 + 1 = e)
      linarith
    have i1 := Nat.choose_succ_right_eq n (e - 1)
    rw [show e - 1 + 1 = e by omega, show n - (e - 1) = k + 2 by omega] at i1
    have i2 := Nat.choose_succ_right_eq n (e - 2)
    rw [show e - 2 + 1 = e - 1 by omega, show n - (e - 2) = k + 3 by omega] at i2
    have hCnat : (k + 2) * (k + 3) * n.choose (e - 2) = e * (e - 1) * n.choose e := by
      calc (k + 2) * (k + 3) * n.choose (e - 2)
          = (k + 2) * (n.choose (e - 2) * (k + 3)) := by ring
        _ = (k + 2) * (n.choose (e - 1) * (e - 1)) := by rw [← i2]
        _ = (e - 1) * (n.choose (e - 1) * (k + 2)) := by ring
        _ = (e - 1) * (n.choose e * e) := by rw [← i1]
        _ = e * (e - 1) * n.choose e := by ring
    have hCr : ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) * (n.choose (e - 2) : ℝ)
        = (e : ℝ) * ((e : ℝ) - 1) * ((n : ℝ) * (P : ℝ)) := by
      have hc := congrArg (Nat.cast (R := ℝ)) hCnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, he1r, ← hPr] at hc; exact hc
    dsimp only [α]; field_simp
    linear_combination (c3 : ℝ) * hCr
  have hα_le : α ≤ 1 / (2 * (q : ℝ)) := by
    have hd : (k : ℝ) ^ 2 ≤ ((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, Nat.cast_ofNat]; nlinarith
    have h1 : α ≤ 2 * (c3 : ℝ) * (n : ℝ) / (k : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hkpos 2) hd
    have h2 : 2 * (c3 : ℝ) * (n : ℝ) / (k : ℝ) ^ 2 = 2 * (c3 : ℝ) * (q : ℝ) / (k : ℝ) := by
      rw [hnr]; field_simp
    have hc3r : 4 * (c3 : ℝ) * (q : ℝ) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hc3
    have h3 : 2 * (c3 : ℝ) * (q : ℝ) / (k : ℝ) ≤ 1 / (2 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hkpos (by positivity)]
      rw [hnr] at hc3r
      have hkq : 4 * (c3 : ℝ) * (q : ℝ) ^ 2 ≤ (k : ℝ) := by nlinarith only [hc3r, hqpos]
      nlinarith only [hkq]
    exact h1.trans (h2.le.trans h3)
  have hβ_le : β ≤ 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) := by
    have hek : ((e + 1 : ℕ) : ℝ) = (k : ℝ) * ((q : ℝ) - 1) := by
      have hc : ((e + 1 : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : e + 1 + k = n)
      linarith only [hc, hnr]
    have hden : (k : ℝ) * ((q : ℝ) - 1) * (k : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * ((e + 1 : ℕ) : ℝ) := by
      rw [hek, Nat.cast_add, Nat.cast_ofNat]
      have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (k : ℝ) + 2 by linarith only [])
        (mul_nonneg hkpos.le hqm1.le)
      linarith only [hm]
    have h1 : β ≤ 2 * (n : ℝ) / ((k : ℝ) * ((q : ℝ) - 1) * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have h2 : 2 * (n : ℝ) / ((k : ℝ) * ((q : ℝ) - 1) * (k : ℝ))
        = 2 * (q : ℝ) / (((q : ℝ) - 1) * (k : ℝ)) := by rw [hnr]; field_simp
    have h3 : 2 * (q : ℝ) / (((q : ℝ) - 1) * (k : ℝ)) ≤ 1 / (4 * (q : ℝ) * ((q : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hkr hqm1.le
      nlinarith only [hm]
    exact h1.trans (h2.le.trans h3)
  have hratio : ((e : ℝ) - 1) / ((e : ℝ) - 2) ≤ 30 / 29 := by
    rw [div_le_div_iff₀ (by linarith only [her]) (by norm_num)]; linarith only [her]
  have hα_end : α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 99 / (100 * (q : ℝ)) := by
    have h1 : α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ (1 / (2 * (q : ℝ))) * (30 / 29) :=
      mul_le_mul hα_le hratio (div_nonneg (by linarith only [her]) (by linarith only [her])) (by positivity)
    have h2 : β ≤ 1 / (4 * (q : ℝ)) := hβ_le.trans (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqr, hqpos])
    have hsum : (1 / (2 * (q : ℝ))) * (30 / 29) + 1 / (4 * (q : ℝ)) < 99 / (100 * (q : ℝ)) := by
      field_simp; norm_num
    rw [show α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) by ring]
    linarith only [h1, h2, hsum]
  have hα_mid : 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) + β < 29 / 31 := by
    have h1 : 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) ≤ 2 * (1 / (2 * (q : ℝ))) * (30 / 29) := by
      have hm := mul_le_mul hα_le hratio (div_nonneg (by linarith only [her]) (by linarith only [her])) (by positivity)
      linarith only [hm]
    have h2 : 2 * (1 / (2 * (q : ℝ))) * (30 / 29) ≤ 15 / 29 := by
      rw [show 2 * (1 / (2 * (q : ℝ))) * (30 / 29) = 30 / (29 * (q : ℝ)) by field_simp]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hqr]
    have h3 : β ≤ 1 / 8 := hβ_le.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hqr])
    rw [show 2 * α * ((e : ℝ) - 1) / ((e : ℝ) - 2) = 2 * α * (((e : ℝ) - 1) / ((e : ℝ) - 2)) by ring]
    linarith only [h1, h2, h3]
  have hdcr : (Fc : ℝ) * (2 * ((j * (e - j) - j : ℕ) : ℝ))
      + (M : ℝ) * ((e : ℝ) * ((e - 1 - min j (e - j) : ℕ) : ℝ))
      ≤ (α * ((e : ℝ) - 1) * (P : ℝ)) * (e : ℝ) := by
    have hraw : ((Fc * (2 * (j * (e - j) - j)) + M * (e * (e - 1 - min j (e - j))) : ℕ) : ℝ)
        ≤ ((2 * c3 * n.choose (e - 2) : ℕ) : ℝ) := Nat.cast_le.mpr hdc
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_ofNat] at hraw
    linarith only [hraw, hC_eq]
  have hLr : (L : ℝ) ≤ (Fc : ℝ) + (M : ℝ) + (S : ℝ) := by exact_mod_cast hL
  exact_mod_cast numeric_charP_j2 hqpos hα0 her hPposR hj1 hje hF_rat hS_rat hα_end hα_mid hLr hdcr

private theorem err_bound_charP {r ν : ℕ} (hr : 1 ≤ r) (hν : 9 * r + 9 ≤ ν) :
    4 * (100 * 2 ^ r * 2 ^ ν) ^ 2 ≤ 2 ^ (2 ^ (ν - r)) := by
  have h100 : 4 * (100 : ℕ) ^ 2 ≤ 2 ^ 16 := by norm_num
  have hlhs : 4 * (100 * 2 ^ r * 2 ^ ν) ^ 2 ≤ 2 ^ (16 + 2 * r + 2 * ν) := by
    calc 4 * (100 * 2 ^ r * 2 ^ ν) ^ 2
        = (4 * 100 ^ 2) * (2 ^ r) ^ 2 * (2 ^ ν) ^ 2 := by ring
      _ ≤ 2 ^ 16 * 2 ^ (2 * r) * 2 ^ (2 * ν) := by
          rw [← pow_mul, ← pow_mul, mul_comm r 2, mul_comm ν 2]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h100)
      _ = 2 ^ (16 + 2 * r + 2 * ν) := by rw [pow_add, pow_add]
  refine hlhs.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  set m := ν - r
  have hm17 : 17 ≤ m := by omega
  have hlin : ∀ t : ℕ, 17 ≤ t → 4 * t + 16 ≤ 2 ^ t := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ u hu ih => rw [pow_succ]; omega
  exact (by omega : 16 + 2 * r + 2 * ν ≤ 4 * m + 16).trans (hlin m hm17)

end NumericCharP

/-! ## 3. Main Theorems: Theorem R1 over polynomial-size primes (`8 * n^4 < p^3`) -/

section MainCharP

/-- **Theorem R1 at every dyadic rate `1/2^r`, every `n = 2^ν ≥ 2^(9r + 9)`, over every field
of prime characteristic `p` with `8 * n^4 < p^3` (`p > 2 * n^(4/3)`).** -/
theorem r1_dyadic_charP_poly {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp_prime : p.Prime)
    {ζ : F} (r ν : ℕ) (hr : 1 ≤ r) (hν : 9 * r + 9 ≤ ν)
    (hnp : 8 * (2 ^ ν) ^ 4 < p ^ 3)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  set n := 2 ^ ν with hndef
  set q := 2 ^ r with hqdef
  set k := 2 ^ (ν - r) with hkdef
  set e := n - k - 1 with hedef
  set P := n.choose e / n with hPdef
  set c3 := 2 * 2 ^ ((2 * ν + 2) / 3) with hc3def
  have hqk : q * k = n := by
    rw [hqdef, hkdef, hndef, ← pow_add, show r + (ν - r) = ν by omega]
  have hq2 : 2 ≤ q := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hk32 : 32 ≤ k := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (ν - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn8 : 8 * q ^ 3 ≤ q * k := by
    rw [hqk, hndef, hqdef, ← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc3_le : 4 * c3 * q ^ 3 ≤ q * k := by
    rw [hqk, hc3def, hqdef, hndef]
    calc 4 * (2 * 2 ^ ((2 * ν + 2) / 3)) * (2 ^ r) ^ 3
        = 2 ^ 3 * 2 ^ ((2 * ν + 2) / 3) * 2 ^ (3 * r) := by
            rw [← pow_mul, mul_comm r 3]; ring
      _ = 2 ^ (3 + (2 * ν + 2) / 3 + 3 * r) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ ν := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2k : 2 * k ≤ n := by rw [← hqk]; exact Nat.mul_le_mul_right k hq2
  have hn_pos : 0 < n := by positivity
  have hodd : Odd e := by
    obtain ⟨a, ha⟩ : Even n := Nat.even_pow.mpr ⟨even_two, by omega⟩
    obtain ⟨b, hb⟩ : Even k := Nat.even_pow.mpr ⟨even_two, by omega⟩
    exact ⟨a - b - 1, by omega⟩
  have hPc : ∀ s, s < n → n * cnt n (range n) e s = n.choose e :=
    fun s hs => cnt_range_odd (ν := ν) (by omega) hodd (by omega) s hs
  have hcntP : ∀ s, s < n → cnt n (range n) e s = P := by
    intro s hs; rw [hPdef, ← hPc s hs, Nat.mul_div_cancel_left _ hn_pos]
  have hPmul : q * k * P = (q * k).choose (q * k - k - 1) := by
    rw [hqk, ← hcntP 0 hn_pos]; exact hPc 0 hn_pos
  have herr : 4 * (100 * q * (q * k)) ^ 2 ≤ 2 ^ k := by
    rw [hqk]; exact err_bound_charP hr hν
  have hD := dom_muSet hζ hn_pos
  have hIL : ∀ u : F → F, ILBound (muSet ζ n) (synd (muSet ζ n) u) c3 := fun u =>
    ilBound_charP_poly hp_prime (by omega) hnp (fun _ hx => pow_eq_one_of_mem_muSet hζ hx) _
  have hnonrat : ∀ (u : F → F) (L : Finset F[X]), (∀ p0 ∈ L, IsMem (muSet ζ n) u k p0) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P := by
    intro u L hL hnr
    rcases r1_core hD (k := k) (by omega) (by omega) u c3 (hIL u) L hL with
      h | ⟨hrat, _, _⟩ | ⟨_, j, y0, z0, Fc, M, S, hj1, hje, hy0, hLc, hS, hF, hdc⟩
    · exact numeric_dyadic_charP_gen q k c3 1 0 0 L.card L.card P hq2 hk32 hn8 hc3_le le_rfl
        (by rw [hqk]; omega) herr hPmul (by simp; positivity) (by rw [hqk]; exact h)
        (by simp) (by simp)
    · exact absurd hrat hnr
    · set B_real : ℝ := ((n - 1).choose (e - 1) : ℝ)
        + ((n - 1 : ℕ) : ℝ) * Real.sqrt (max (n.choose k) (n.choose (k + 1)) : ℝ)
      have hB1 : ∀ s, s < n → cnt n ((range n).erase 0) (e - 1) s ≤ Nat.floor (B_real / (n : ℝ)) := by
        intro s hs
        have hsh := cnt_erase_zero_le_sharp_cp (ν := ν) (k := k) h2k (by omega) hs
        rw [show n - k - 2 = e - 1 by omega] at hsh
        refine Nat.le_floor ?_; rw [le_div_iff₀ (by positivity)]
        have : ((n * cnt n ((range n).erase 0) (e - 1) s : ℕ) : ℝ) ≤ B_real := hsh
        push_cast at this; linarith
      have hF1 := hF.trans (card_anchor_class_le_gen hζ hn_pos _ hB1 y0 z0 hy0)
      have hF2 : ((q * k * Fc : ℕ) : ℝ) ≤ ((q * k - 1).choose (q * k - k - 2) : ℝ)
          + ((q * k - 1 : ℕ) : ℝ) * Real.sqrt (max ((q * k).choose k) ((q * k).choose (k + 1)) : ℝ) := by
        have hle_r : ((n * Fc : ℕ) : ℝ) ≤ (n : ℝ) * (Nat.floor (B_real / (n : ℝ)) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left n hF1
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ B_real / (n : ℝ))
        have hfin : (n : ℝ) * (Nat.floor (B_real / (n : ℝ)) : ℝ) ≤ B_real := by
          have := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ (n : ℝ))
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        rw [hqk, show n - k - 2 = e - 1 by omega]
        exact hle_r.trans hfin
      exact numeric_dyadic_charP_gen q k c3 j Fc M S L.card P hq2 hk32 hn8 hc3_le hj1
        (by rw [hqk]; exact hje) herr hPmul hF2 (by rw [hqk]; exact hS)
        (by rw [hqk]; exact hdc) hLc
  have hle : ∀ (u : F → F) (L : Finset F[X]), (∀ p0 ∈ L, IsMem (muSet ζ n) u k p0) → L.card ≤ P := by
    intro u L hL
    by_cases hnr : HasRep (synd (muSet ζ n) u) e ∅
    · rcases r1_core hD (k := k) (by omega) (by omega) u c3 (hIL u) L hL with
        h | ⟨_, z0, hz⟩ | ⟨hnr', _⟩
      · exact (numeric_dyadic_charP_gen q k c3 1 0 0 L.card L.card P hq2 hk32 hn8 hc3_le le_rfl
          (by rw [hqk]; omega) herr hPmul (by simp; positivity) (by rw [hqk]; exact h)
          (by simp) (by simp)).le
      · exact hz.trans (card_class_le_gen hζ hn_pos hodd P (fun s hs => (hcntP s hs).le) z0)
      · exact absurd hnr hnr'
    · exact (hnonrat u L hL hnr).le
  have hatt : ∃ (u : F → F) (L : Finset F[X]), (∀ p0 ∈ L, IsMem (muSet ζ n) u k p0) ∧ L.card = P := by
    obtain ⟨u, L, hL, hc⟩ := attained hζ (k := k) (by omega) (by omega) (-1) (by norm_num)
    refine ⟨u, L, hL, ?_⟩
    have h1 := card_class_le_gen hζ hn_pos hodd P (fun s hs => (hcntP s hs).le) (-1)
    have h2 := le_card_class_gen hζ hodd
    rw [hcntP 0 hn_pos] at h2
    exact le_antisymm (hc ▸ h1) (hc ▸ h2)
  refine ⟨hle, hatt, hnonrat, fun u L hL hPeq => ?_⟩
  by_contra hnr
  have := hnonrat u L hL hnr
  rw [hPeq] at this
  exact lt_irrefl _ this

/-- In-tree `ReedSolomon.code` / `Code.closeCodewords` bridge for Theorem R1 over
polynomial-size primes (`8 * n^4 < p^3`), all dyadic rates `1/2^r`, `ν ≥ 9*r + 9`. -/
theorem closeCodewords_dyadic_charP_poly {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp_prime : p.Prime)
    {ζ : F} (r ν : ℕ) (hr : 1 ≤ r) (hν : 9 * r + 9 ≤ ν)
    (hnp : 8 * (2 ^ ν) ^ 4 < p ^ 3)
    (hζ : IsPrimitiveRoot ζ (2 ^ ν)) :
    let n := 2 ^ ν
    let k := 2 ^ (ν - r)
    let e := n - k - 1
    let P := n.choose e / n
    (∀ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).Finite ∧
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).ncard ≤ P) ∧
    (∃ y : Fin n → F,
      (Code.closeCodewords (ReedSolomon.code (domN hζ) k : Set (Fin n → F)) y e).ncard = P) := by
  obtain ⟨hle, ⟨u, L, hL, hcard⟩, -, -⟩ := r1_dyadic_charP_poly p hp_prime r ν hr hν hnp hζ
  have hkn : 2 ^ (ν - r) + 1 ≤ 2 ^ ν := by
    have hmul : 2 ^ (ν - r) * 2 ≤ 2 ^ ν := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpos : 0 < 2 ^ (ν - r) := by positivity
    omega
  refine ⟨fun y => closeCodewords_le_ofN hζ hkn _ hle y, ?_⟩
  refine ⟨fun i => u (domN hζ i), ?_⟩
  have hub := (closeCodewords_le_ofN hζ hkn _ hle (fun i => u (domN hζ i))).2
  have hlb := closeCodewords_ge_ofN hζ hkn _ hle u L hL
  exact le_antisymm hub (hcard ▸ hlb)

/-- Concrete Corollary: **`n = 2^30`, rate `1/2`, every prime `p > 2^41`**
(covers `P1`, `P2`, Goldilocks `2^64 - 2^32 + 1`, BN254, BLS12-381). -/
theorem r1_rate_half_n2_30_real_primes {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp_prime : p.Prime) (hp : 2 ^ 41 < p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (2 ^ 30)) :
    let n := 2 ^ 30
    let k := 2 ^ 29
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  have hnp : 8 * (2 ^ 30) ^ 4 < p ^ 3 := by
    have heq : 8 * (2 ^ 30) ^ 4 = (2 ^ 41) ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
    calc 8 * (2 ^ 30) ^ 4 = (2 ^ 41) ^ 3 := heq
      _ < p ^ 3 := Nat.pow_lt_pow_left hp (by norm_num)
  dsimp only
  rw [show (29 : ℕ) = 30 - 1 from rfl]
  exact r1_dyadic_charP_poly p hp_prime 1 30 le_rfl (by omega) hnp hζ

/-- Concrete Corollary: **`n = 2^30`, rate `1/4`, every prime `p > 2^41`**
(covers `P1`, `P2`, Goldilocks `2^64 - 2^32 + 1`, BN254, BLS12-381). -/
theorem r1_rate_quarter_n2_30_real_primes {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp_prime : p.Prime) (hp : 2 ^ 41 < p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (2 ^ 30)) :
    let n := 2 ^ 30
    let k := 2 ^ 28
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  have hnp : 8 * (2 ^ 30) ^ 4 < p ^ 3 := by
    have heq : 8 * (2 ^ 30) ^ 4 = (2 ^ 41) ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
    calc 8 * (2 ^ 30) ^ 4 = (2 ^ 41) ^ 3 := heq
      _ < p ^ 3 := Nat.pow_lt_pow_left hp (by norm_num)
  dsimp only
  rw [show (28 : ℕ) = 30 - 2 from rfl]
  exact r1_dyadic_charP_poly p hp_prime 2 30 (by omega) (by omega) hnp hζ

/-- Concrete Corollary: **`n = 2^18`, rate `1/2`, every prime `p > 2^25`**
(covers KoalaBear `2^31 - 2^24 + 1`). -/
theorem r1_rate_half_n2_18_koalabear_range {F : Type*} [Field F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp_prime : p.Prime) (hp : 2 ^ 25 < p)
    {ζ : F} (hζ : IsPrimitiveRoot ζ (2 ^ 18)) :
    let n := 2 ^ 18
    let k := 2 ^ 17
    let e := n - k - 1
    let P := n.choose e / n
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) → L.card ≤ P) ∧
    (∃ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) ∧ L.card = P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      ¬ HasRep (synd (muSet ζ n) u) e ∅ → L.card < P) ∧
    (∀ (u : F → F) (L : Finset F[X]), (∀ q ∈ L, IsMem (muSet ζ n) u k q) →
      L.card = P → HasRep (synd (muSet ζ n) u) e ∅) := by
  have hnp : 8 * (2 ^ 18) ^ 4 < p ^ 3 := by
    have heq : 8 * (2 ^ 18) ^ 4 = (2 ^ 25) ^ 3 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, ← pow_mul]
    calc 8 * (2 ^ 18) ^ 4 = (2 ^ 25) ^ 3 := heq
      _ < p ^ 3 := Nat.pow_lt_pow_left hp (by norm_num)
  dsimp only
  rw [show (17 : ℕ) = 18 - 1 from rfl]
  exact r1_dyadic_charP_poly p hp_prime 1 18 le_rfl (by omega) hnp hζ

end MainCharP


end ArkLib.ProximityGap.Frontier.R1CharPRealPrimes
