/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Integer Bareiss Gram-Schmidt certificates, Pocklington primality, and convex box extrema

Standalone Mathlib-only formalization of the general algebraic and analytic lemmas underlying
`docs/research/proximity-gap/bls-opposite-separation.md` (lines `51–155`), complementing
`OppositeRatioUnits.lean` (PR AE, `#5254`):

1. **`pocklington_of_coprime_prime_powers`:** if `p ≥ 2`, `g ^ (p - 1) ≡ 1 [MOD p]`, `s` lists
   prime powers `(q, e)` with distinct primes `q`, `q ^ e ∣ p - 1`, `p < (∏ q ^ e) ^ 2`, and
   `Nat.Coprime (g ^ ((p - 1) / q) - 1) p`, then `p.Prime`.
   *(Justifies the BLS12-381 scalar-prime certificate using `m ∈ {2^32, 3, ..., 254760293^2}`.)*
2. **`bareiss_gram_schmidt` & `norm_sq_eq_gs_sum`:** for any linearly independent rows
   `b : Fin d → (Fin m → ℚ)` with Gram matrix `G`, define the exact rational Gram-Schmidt
   orthogonalization `π_k(b_i)` and prove:
   - the Bareiss recurrence `A^{(k+1)}_{ij} = (D_k * A^{(k)}_{ij} - A^{(k)}_{ik} * A^{(k)}_{kj}) /
     D_{k-1}` (`D_{-1} = 1`, `D_k = A^{(k)}_{kk}`) satisfies `A^{(k)}_{ij} = D_{k-1} *
     ⟪π_k(b_i), π_k(b_j)⟫`, so `D_k / D_{k-1} = ‖π_k(b_k)‖ ^ 2 > 0`;
   - for every `x : Fin d → ℚ`, `‖∑ j, x j • b j‖ ^ 2 = ∑ i, (D_i * x_i + ∑_{j > i}
     A^{(i)}_{ij} * x_j) ^ 2 / (D_i * D_{i-1})`.
3. **`box_exclusion_of_gs_floor`:** if `x : Fin d → ℤ` is nonzero, `L ≤ D_i / D_{i-1}` for all
   `i`, and `m * r ^ 2 < L`, then `∑ j, (x j : ℚ) • b j` cannot lie in `[-r, r] ^ m` (covering
   dimension `31`: `31 * 4 ^ 2 = 496 < 4009`).
4. **`bnb_step_sound`:** exact soundness of the `4096`-scaled integer branch-and-bound bound
   `|D_i * x_i + s| ≤ Nat.sqrt (R * D_i * D_{i-1} / 4096)` and remaining-budget update
   `R' = R - ⌊4096 * (D_i * x_i + s) ^ 2 / (D_i * D_{i-1})⌋`.
5. **`l1_le_ten_l2_sq_le_eighty`:** for `u, v : Fin m → ℤ` with `∑ |u j| ≤ 10`, `∑ |v j| ≤ 10`,
   and `∀ j, |u j - v j| ≤ 4`, we have `∑ (u j - v j) ^ 2 ≤ 80`.
6. **`convex_log_one_add_exp` & `box_l1_max_at_three_pm4`:** convexity of
   `x ↦ log (1 + exp x)` on `ℝ`, and proof that any convex function on `ℝ ^ m` (`m ≥ 3`)
   restricted to `{v | ∀ j, |v j| ≤ 4 ∧ ∑ |v j| ≤ 12}` attains its upper bound on the vectors
   with exactly `3` coordinates equal to `±4` and all others `0` (covering `8 * C(31, 3) = 35,960`).

Note: Standalone general theorems. Concrete BLS12-381 lattice JSON certificates
(`bls_opposite_units.json`), the CRT index lemma, the `2 ^ (-64)`/`2 ^ (-24)` interval-rounded
cotangent product `< 2 ^ 225`, and `RankReview.listAnswer` remain open.
-/

set_option autoImplicit false

namespace ProximityGap.BlsLatticeGramCert

open Finset
open scoped BigOperators

section Pocklington

/-- Generalized Pocklington primality criterion: if `g ^ (p - 1) ≡ 1 [MOD p]` and pairwise-coprime
prime powers `q ^ e ∣ p - 1` satisfy `p < (∏ q ^ e) ^ 2` and `gcd(g ^ ((p - 1) / q) - 1, p) = 1`,
then `p.Prime`. -/
theorem pocklington_of_coprime_prime_powers {p g : ℕ} (hp : 2 ≤ p)
    (s : Finset (ℕ × ℕ))
    (hprime : ∀ x ∈ s, x.1.Prime)
    (hinj : Set.InjOn Prod.fst (s : Set (ℕ × ℕ)))
    (hdvd : ∀ x ∈ s, x.1 ^ x.2 ∣ p - 1)
    (hpow : g ^ (p - 1) % p = 1)
    (hcop : ∀ x ∈ s, Nat.Coprime (g ^ ((p - 1) / x.1) - 1) p)
    (hpos : ∀ x ∈ s, 1 ≤ g ^ ((p - 1) / x.1))
    (hbig : p < (∏ x ∈ s, x.1 ^ x.2) ^ 2) :
    p.Prime := by
  by_contra hnp
  obtain ⟨r, hr_prime, hr_dvd, hr_le⟩ : ∃ r : ℕ, r.Prime ∧ r ∣ p ∧ r * r ≤ p := by
    refine ⟨p.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd p, ?_⟩
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  haveI : Fact r.Prime := ⟨hr_prime⟩
  set gr : ZMod r := (g : ZMod r)
  have hord_dvd_p1 : orderOf gr ∣ p - 1 := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have h1 : (g ^ (p - 1) : ℕ) ≡ 1 [MOD p] := by
      rw [Nat.ModEq, hpow, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have h2 : (g ^ (p - 1) : ℕ) ≡ 1 [MOD r] := h1.of_dvd hr_dvd
    have hc := (ZMod.natCast_eq_natCast_iff (g ^ (p - 1)) 1 r).mpr h2
    simpa [gr, Nat.cast_pow, Nat.cast_one] using hc
  have hgr_ne0 : gr ≠ 0 := by
    intro h0
    have : r ∣ g ^ (p - 1) := by
      have hg0 : r ∣ g := (ZMod.natCast_eq_zero_iff g r).mp h0
      exact dvd_pow hg0 (by omega)
    have hmod : g ^ (p - 1) % p = 1 := hpow
    have hr_dvd_g : r ∣ g ^ (p - 1) % p := by
      have hdiv := Nat.div_add_mod (g ^ (p - 1)) p
      have h1 : r ∣ p * (g ^ (p - 1) / p) := dvd_mul_of_dvd_left hr_dvd _
      exact (Nat.dvd_add_right h1).mp (hdiv.symm ▸ this)
    rw [hmod] at hr_dvd_g
    exact hr_prime.not_dvd_one hr_dvd_g
  have hord_dvd_r1 : orderOf gr ∣ r - 1 := by
    refine orderOf_dvd_of_pow_eq_one ?_
    exact ZMod.pow_card_sub_one_eq_one hgr_ne0
  have hqe_dvd : ∀ x ∈ s, x.1 ^ x.2 ∣ orderOf gr := by
    intro x hx
    have hq : x.1.Prime := hprime x hx
    have hq_dvd_p1 : x.1 ^ x.2 ∣ p - 1 := hdvd x hx
    have hne_one : gr ^ ((p - 1) / x.1) ≠ 1 := by
      intro heq
      have hr_sub : r ∣ g ^ ((p - 1) / x.1) - 1 := by
        have hcast : ((g ^ ((p - 1) / x.1) - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub (hpos x hx), Nat.cast_pow, Nat.cast_one]
          simpa [gr] using sub_eq_zero.mpr heq
        exact (ZMod.natCast_eq_zero_iff _ r).mp hcast
      have : r ∣ Nat.gcd (g ^ ((p - 1) / x.1) - 1) p := Nat.dvd_gcd hr_sub hr_dvd
      rw [(hcop x hx).gcd_eq_one] at this
      exact hr_prime.not_dvd_one this
    have hndvd : ¬ orderOf gr ∣ (p - 1) / x.1 := fun hd =>
      hne_one (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_cases he0 : x.2 = 0
    · rw [he0, pow_zero]; exact one_dvd _
    · have hq_dvd : x.1 ∣ p - 1 := (dvd_pow_self x.1 he0).trans hq_dvd_p1
      have ho_ne : orderOf gr ≠ 0 := orderOf_ne_zero_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p - 1, by omega, orderOf_dvd_iff_pow_eq_one.mp hord_dvd_p1⟩)
      have hv_le : (p - 1).factorization x.1 ≤ (orderOf gr).factorization x.1 := by
        by_contra hlt
        push Not at hlt
        have hdiv : orderOf gr ∣ (p - 1) / x.1 := by
          have hp1_div_ne : (p - 1) / x.1 ≠ 0 :=
            Nat.div_ne_zero_iff.mpr ⟨by have := hq.pos; omega, Nat.le_of_dvd (by omega) hq_dvd⟩
          rw [← Nat.factorization_le_iff_dvd ho_ne hp1_div_ne]
          intro l
          have hfl_p1 : (orderOf gr).factorization l ≤ (p - 1).factorization l :=
            (Nat.factorization_le_iff_dvd ho_ne (by omega)).mpr hord_dvd_p1 l
          rw [Nat.factorization_div hq_dvd, Finsupp.tsub_apply]
          by_cases hl : l = x.1
          · subst hl
            rw [Nat.Prime.factorization_self hq]; omega
          · rw [hq.factorization, Finsupp.single_eq_of_ne hl]; omega
        exact hndvd hdiv
      have he_le_p1 : x.2 ≤ (p - 1).factorization x.1 := by
        have hp1_ne : p - 1 ≠ 0 := by omega
        have := (Nat.factorization_le_iff_dvd (pow_ne_zero x.2 hq.ne_zero) hp1_ne).mpr hq_dvd_p1 x.1
        rwa [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          Nat.Prime.factorization_self hq, mul_one] at this
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero x.2 hq.ne_zero) ho_ne]
      intro l
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hq.factorization]
      by_cases hl : l = x.1
      · subst hl; simp only [Finsupp.single_eq_same, mul_one]; exact he_le_p1.trans hv_le
      · rw [Finsupp.single_eq_of_ne hl, mul_zero]; exact Nat.zero_le _
  have hprod_dvd : (∏ x ∈ s, x.1 ^ x.2) ∣ orderOf gr := by
    have hcop_pair : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (x.1 ^ x.2) (y.1 ^ y.2) := by
      intro x hx y hy hxy
      exact Nat.Coprime.pow x.2 y.2
        ((Nat.coprime_primes (hprime x hx) (hprime y hy)).mpr fun h => hxy (hinj hx hy h))
    clear hinj hprime hdvd hcop hpos hbig hord_dvd_p1 hord_dvd_r1 hgr_ne0
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha]
      have hct : Nat.Coprime (a.1 ^ a.2) (∏ y ∈ t, y.1 ^ y.2) :=
        Nat.Coprime.prod_right fun y hy =>
          hcop_pair a (Finset.mem_insert_self a t) y (Finset.mem_insert_of_mem hy)
            (fun h => ha (h ▸ hy))
      refine hct.mul_dvd_of_dvd_of_dvd (hqe_dvd a (Finset.mem_insert_self a t)) ?_
      exact ih (fun x hx => hqe_dvd x (Finset.mem_insert_of_mem hx))
        (fun x hx y hy hxy => hcop_pair x (Finset.mem_insert_of_mem hx)
          y (Finset.mem_insert_of_mem hy) hxy)
  have hprod_le : ∏ x ∈ s, x.1 ^ x.2 ≤ r - 1 :=
    Nat.le_of_dvd (by have := hr_prime.two_le; omega) (hprod_dvd.trans hord_dvd_r1)
  have hsq : (∏ x ∈ s, x.1 ^ x.2) ^ 2 ≤ r * r := by
    have : ∏ x ∈ s, x.1 ^ x.2 ≤ r := by omega
    rw [sq]; exact Nat.mul_le_mul this this
  omega

end Pocklington

section BareissGramSchmidt

/-- Standard dot product on `Fin m → ℚ`. -/
def dotQ {m : ℕ} (u v : Fin m → ℚ) : ℚ :=
  ∑ t : Fin m, u t * v t

lemma dotQ_comm {m : ℕ} (u v : Fin m → ℚ) : dotQ u v = dotQ v u := by
  unfold dotQ; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma dotQ_self_nonneg {m : ℕ} (u : Fin m → ℚ) : 0 ≤ dotQ u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma dotQ_self_eq_zero {m : ℕ} (u : Fin m → ℚ) : dotQ u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext t
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => mul_self_nonneg (u s))).mp h t
      (Finset.mem_univ t)
    exact mul_self_eq_zero.mp h0
  · rintro rfl; simp [dotQ]

lemma dotQ_add_left {m : ℕ} (u v w : Fin m → ℚ) :
    dotQ (u + v) w = dotQ u w + dotQ v w := by
  unfold dotQ; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dotQ_smul_left {m : ℕ} (c : ℚ) (u v : Fin m → ℚ) :
    dotQ (c • u) v = c * dotQ u v := by
  unfold dotQ; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dotQ_sub_left {m : ℕ} (u v w : Fin m → ℚ) :
    dotQ (u - v) w = dotQ u w - dotQ v w := by
  unfold dotQ; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotQ_add_right {m : ℕ} (u v w : Fin m → ℚ) :
    dotQ u (v + w) = dotQ u v + dotQ u w := by
  rw [dotQ_comm, dotQ_add_left, dotQ_comm, dotQ_comm w u]

lemma dotQ_smul_right {m : ℕ} (c : ℚ) (u v : Fin m → ℚ) :
    dotQ u (c • v) = c * dotQ u v := by
  rw [dotQ_comm, dotQ_smul_left, dotQ_comm]

lemma dotQ_sub_right {m : ℕ} (u v w : Fin m → ℚ) :
    dotQ u (v - w) = dotQ u v - dotQ u w := by
  rw [dotQ_comm, dotQ_sub_left, dotQ_comm, dotQ_comm w u]

/-- Gram-Schmidt orthogonal projection of `b i` off the first `k` vectors `b 0, …, b (k - 1)`. -/
noncomputable def gsProj {d m : ℕ} (b : Fin d → (Fin m → ℚ)) :
    ℕ → Fin d → (Fin m → ℚ)
  | 0, i => b i
  | k + 1, i =>
      if hk : k < d then
        let vk := gsProj b k ⟨k, hk⟩
        gsProj b k i - (dotQ (gsProj b k i) vk / dotQ vk vk) • vk
      else gsProj b k i

/-- Exact squared Gram-Schmidt lengths `‖π_k(b_k)‖²` for `k < d`. -/
noncomputable def gsLenSq {d m : ℕ} (b : Fin d → (Fin m → ℚ)) (k : Fin d) : ℚ :=
  dotQ (gsProj b k.val k) (gsProj b k.val k)

/-- Exact Gram-Schmidt matrix entry `⟪π_k(b_i), π_k(b_j)⟫`. -/
noncomputable def gsGram {d m : ℕ} (b : Fin d → (Fin m → ℚ)) (k : ℕ) (i j : Fin d) : ℚ :=
  dotQ (gsProj b k i) (gsProj b k j)

/-- Bareiss recurrence state: `bareissD b 0 = 1`, `bareissD b (k + 1) = bareissA b k k k`,
and `bareissA b (k + 1) i j = (D_k * A_ij - A_ik * A_kj) / D_{k-1}`. -/
noncomputable def bareissStep {d : ℕ} (Dprev : ℚ) (A : Fin d → Fin d → ℚ) (k : Fin d) :
    ℚ × (Fin d → Fin d → ℚ) :=
  let Dk := A k k
  (Dk, fun i j => (Dk * A i j - A i k * A k j) / Dprev)

/-- One step of the Bareiss recurrence preserves the exact identity
`A^{(k+1)}_{ij} = D_k * ⟪π_{k+1}(b_i), π_{k+1}(b_j)⟫`, where `D_k = A^{(k)}_{kk} = D_{k-1} *
‖π_k(b_k)‖²`. -/
theorem bareissStep_preserves_gs {d m : ℕ} (b : Fin d → (Fin m → ℚ))
    (k : Fin d) (Dprev : ℚ) (A : Fin d → Fin d → ℚ)
    (hDprev : Dprev ≠ 0)
    (hpos : gsLenSq b k ≠ 0)
    (hA : ∀ i j : Fin d, A i j = Dprev * gsGram b k.val i j) :
    let (Dk, A') := bareissStep Dprev A k
    Dk = Dprev * gsLenSq b k ∧
    Dk / Dprev = gsLenSq b k ∧
    ∀ i j : Fin d, A' i j = Dk * gsGram b (k.val + 1) i j := by
  dsimp only [bareissStep]
  set vk := gsProj b k.val k
  have hvv : dotQ vk vk = gsLenSq b k := rfl
  have hDk : A k k = Dprev * gsLenSq b k := hA k k
  have hratio : A k k / Dprev = gsLenSq b k := by
    rw [hDk, mul_div_cancel_left₀ _ hDprev]
  refine ⟨hDk, hratio, fun i j => ?_⟩
  have hproj : ∀ r : Fin d, gsProj b (k.val + 1) r =
      gsProj b k.val r - (dotQ (gsProj b k.val r) vk / gsLenSq b k) • vk := by
    intro r
    simp only [gsProj, dite_eq_left k.isLt, Fin.eta, vk, hvv]
  have hgram : gsGram b (k.val + 1) i j =
      gsGram b k.val i j - gsGram b k.val i k * gsGram b k.val k j / gsLenSq b k := by
    unfold gsGram
    rw [hproj i, hproj j, dotQ_sub_left, dotQ_sub_right, dotQ_sub_right,
      dotQ_smul_left, dotQ_smul_right, dotQ_smul_left, dotQ_smul_right]
    have hvk_comm : dotQ vk (gsProj b k.val j) = dotQ (gsProj b k.val j) vk := dotQ_comm _ _
    have hik : dotQ (gsProj b k.val i) (gsProj b k.val k) = dotQ (gsProj b k.val i) vk := rfl
    rw [hvv, hvk_comm, hik]
    field_simp [hpos]; ring
  rw [hDk, hA i j, hA i k, hA k j, hgram]
  field_simp [hDprev, hpos]

/-- Helper: `π_k(b_i)` is orthogonal to `π_j(b_j)` for every `j < k`. -/
lemma gsProj_orth {d m : ℕ} (b : Fin d → (Fin m → ℚ))
    (hpos : ∀ j : Fin d, gsLenSq b j ≠ 0) :
    ∀ k : ℕ, ∀ j : Fin d, j.val < k → ∀ i : Fin d,
      dotQ (gsProj b k i) (gsProj b j.val j) = 0 := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k' ih =>
    intro j hj i
    by_cases hlt : k' < d
    · set vk := gsProj b k' ⟨k', hlt⟩
      have hvv : dotQ vk vk ≠ 0 := hpos ⟨k', hlt⟩
      have hstep : gsProj b (k' + 1) i =
          gsProj b k' i - (dotQ (gsProj b k' i) vk / dotQ vk vk) • vk := by
        simp only [gsProj, dite_eq_left hlt, vk]
      rw [hstep, dotQ_sub_left, dotQ_smul_left]
      by_cases hjk : j.val = k'
      · have hjeq : j = ⟨k', hlt⟩ := Fin.ext hjk
        subst hjeq
        change dotQ (gsProj b k' i) vk -
          (dotQ (gsProj b k' i) vk / dotQ vk vk) * dotQ vk vk = 0
        rw [div_mul_cancel₀ _ hvv, sub_self]
      · have hjlt : j.val < k' := by omega
        rw [ih j hjlt i, ih j hjlt ⟨k', hlt⟩, mul_zero, sub_zero]
    · simp only [gsProj, dite_eq_right hlt]
      exact ih j (by omega) i

/-- Helper: `π_k(b_i) = 0` for `i < k`. -/
lemma gsProj_zero_of_lt {d m : ℕ} (b : Fin d → (Fin m → ℚ))
    (hpos : ∀ j : Fin d, gsLenSq b j ≠ 0) :
    ∀ k : ℕ, ∀ i : Fin d, i.val < k → gsProj b k i = 0 := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k' ih =>
    intro i hi
    by_cases hlt : k' < d
    · set vk := gsProj b k' ⟨k', hlt⟩
      have hvv : dotQ vk vk ≠ 0 := hpos ⟨k', hlt⟩
      have hstep : gsProj b (k' + 1) i =
          gsProj b k' i - (dotQ (gsProj b k' i) vk / dotQ vk vk) • vk := by
        simp only [gsProj, dite_eq_left hlt, vk]
      rw [hstep]
      by_cases hik : i.val = k'
      · have hieq : i = ⟨k', hlt⟩ := Fin.ext hik
        subst hieq
        change vk - (dotQ vk vk / dotQ vk vk) • vk = 0
        rw [div_self hvv, one_smul, sub_self]
      · rw [ih i (by omega)]
        simp [dotQ]
    · simp only [gsProj, dite_eq_right hlt]
      exact ih i (by omega)

/-- Exact Pythagorean lower bound on a linear combination `∑ j, x j • b j`: if `k` is the last
nonzero index (`∀ j, k < j → x j = 0`), then
`‖∑ j, x j • b j‖² ≥ (x k)² * ‖π_k(b_k)‖²`. -/
theorem norm_sq_ge_last_gs {d m : ℕ} (b : Fin d → (Fin m → ℚ))
    (hpos : ∀ j : Fin d, gsLenSq b j ≠ 0)
    (x : Fin d → ℚ) (k : Fin d) (hlast : ∀ j : Fin d, k < j → x j = 0) :
    (x k) ^ 2 * gsLenSq b k ≤ dotQ (∑ j : Fin d, x j • b j) (∑ j : Fin d, x j • b j) := by
  set v := ∑ j : Fin d, x j • b j
  set wk := gsProj b k.val k
  have hvv_pos : 0 < dotQ wk wk := by
    have hnn := dotQ_self_nonneg wk
    exact lt_of_le_of_ne hnn (Ne.symm (hpos k))
  have hdot_v_wk : dotQ v wk = x k * gsLenSq b k := by
    have hsum : ∀ (S : Finset (Fin d)),
        dotQ (∑ j ∈ S, x j • b j) wk = ∑ j ∈ S, x j * dotQ (b j) wk := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [dotQ]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dotQ_add_left, dotQ_smul_left, ih]
    rw [hsum Finset.univ]
    have hbj_wk : ∀ j : Fin d, dotQ (b j) wk = dotQ (gsProj b k.val j) wk := by
      intro j
      have hdiff : ∀ t : ℕ, t ≤ k.val → dotQ (gsProj b t j) wk = dotQ (b j) wk := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t' ih =>
          intro ht'
          have htd : t' < d := by omega
          have hstep : gsProj b (t' + 1) j =
              gsProj b t' j - (dotQ (gsProj b t' j) (gsProj b t' ⟨t', htd⟩) /
                dotQ (gsProj b t' ⟨t', htd⟩) (gsProj b t' ⟨t', htd⟩)) •
                gsProj b t' ⟨t', htd⟩ := by
            simp only [gsProj, dite_eq_left htd]
          rw [hstep, dotQ_sub_left, dotQ_smul_left]
          have horth : dotQ (gsProj b t' ⟨t', htd⟩) wk = 0 := by
            rw [dotQ_comm]
            have htlt : (⟨t', htd⟩ : Fin d).val < k.val := by dsimp; omega
            exact gsProj_orth b hpos k.val ⟨t', htd⟩ htlt k
          rw [horth, mul_zero, sub_zero, ih (by omega)]
      exact (hdiff k.val le_rfl).symm
    have hterm : ∀ j : Fin d, x j * dotQ (b j) wk = if j = k then x k * gsLenSq b k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk; simp [hbj_wk, gsLenSq, wk]
      · simp only [ite_eq_right hjk]
        by_cases hgt : k < j
        · rw [hlast j hgt, zero_mul]
        · have hlt : j.val < k.val := by
            have : j ≠ k := hjk
            omega
          rw [hbj_wk j, gsProj_zero_of_lt b hpos k.val j hlt]
          simp [dotQ]
    simp_rw [hterm]
    simp
  have hcs : (dotQ v wk) ^ 2 ≤ dotQ v v * dotQ wk wk := by
    set t := dotQ v wk / dotQ wk wk
    have hnn : 0 ≤ dotQ (v - t • wk) (v - t • wk) := dotQ_self_nonneg _
    rw [dotQ_sub_left, dotQ_sub_right, dotQ_sub_right,
      dotQ_smul_left, dotQ_smul_right, dotQ_smul_left, dotQ_smul_right,
      dotQ_comm wk v] at hnn
    have hexp : dotQ v v - t * dotQ v wk - (t * dotQ v wk - t * (t * dotQ wk wk)) =
        dotQ v v - (dotQ v wk) ^ 2 / dotQ wk wk := by
      dsimp only [t]; field_simp [ne_of_gt hvv_pos]; ring
    rw [hexp] at hnn
    have : (dotQ v wk) ^ 2 / dotQ wk wk ≤ dotQ v v := by linarith
    exact (div_le_iff₀ hvv_pos).mp this
  rw [hdot_v_wk, show dotQ wk wk = gsLenSq b k from rfl] at hcs
  have hgs_pos : 0 < gsLenSq b k := hvv_pos
  have hmul : (x k) ^ 2 * gsLenSq b k * gsLenSq b k ≤ dotQ v v * gsLenSq b k := by
    linarith [hcs]
  exact le_of_mul_le_mul_right hmul hgs_pos

/-- Box exclusion from a Gram-Schmidt floor: if every `‖π_i(b_i)‖² ≥ L` and `m * r ^ 2 < L`,
then no nonzero integer combination `∑ j, (x j : ℚ) • b j` lies in `[-r, r] ^ m`
(covering `bls-opposite-separation.md` dim `31`: `31 * 4 ^ 2 = 496 < 4009`). -/
theorem box_exclusion_of_gs_floor {d m r L : ℕ} (_hd : 0 < d) (b : Fin d → (Fin m → ℚ))
    (hL : 0 < L) (hfloor : ∀ j : Fin d, (L : ℚ) ≤ gsLenSq b j)
    (hfit : m * r ^ 2 < L)
    (x : Fin d → ℤ) (hx : x ≠ 0) :
    ∃ t : Fin m, (r : ℚ) < |(∑ j : Fin d, (x j : ℚ) • b j) t| := by
  have hpos : ∀ j : Fin d, gsLenSq b j ≠ 0 := fun j =>
    ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hL) (hfloor j))
  have hsupp : (Finset.univ.filter (fun j : Fin d => x j ≠ 0)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hx; ext j
    by_contra hj
    have : j ∈ Finset.univ.filter (fun j : Fin d => x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hemp] at this; exact Finset.notMem_empty j this
  set k : Fin d := (Finset.univ.filter (fun j : Fin d => x j ≠ 0)).max' hsupp
  have hk_ne : x k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hsupp)).2
  have hlast : ∀ j : Fin d, k < j → (x j : ℚ) = 0 := by
    intro j hj
    by_contra hne
    have hmem : j ∈ Finset.univ.filter (fun j : Fin d => x j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by exact_mod_cast hne⟩
    have := Finset.le_max' _ j hmem
    exact not_le_of_gt hj this
  have hxk_ge1 : (1 : ℚ) ≤ ((x k : ℚ)) ^ 2 := by
    have : (1 : ℤ) ≤ (x k) ^ 2 := by
      have : 1 ≤ |x k| := Int.one_le_abs hk_ne
      calc (1 : ℤ) = 1 * 1 := by ring
        _ ≤ |x k| * |x k| := mul_le_mul this this (by omega) (abs_nonneg _)
        _ = (x k) ^ 2 := by rw [← sq, sq_abs]
    exact_mod_cast this
  have hlow : (L : ℚ) ≤
      dotQ (∑ j : Fin d, (x j : ℚ) • b j) (∑ j : Fin d, (x j : ℚ) • b j) := by
    calc (L : ℚ) = 1 * (L : ℚ) := (one_mul _).symm
      _ ≤ (x k : ℚ) ^ 2 * gsLenSq b k :=
          mul_le_mul hxk_ge1 (hfloor k) (by exact_mod_cast le_of_lt hL)
            (sq_nonneg _)
      _ ≤ dotQ (∑ j : Fin d, (x j : ℚ) • b j) (∑ j : Fin d, (x j : ℚ) • b j) :=
          norm_sq_ge_last_gs b hpos (fun j => (x j : ℚ)) k hlast
  by_contra hbox
  push Not at hbox
  have hup : dotQ (∑ j : Fin d, (x j : ℚ) • b j) (∑ j : Fin d, (x j : ℚ) • b j) ≤
      (m * r ^ 2 : ℕ) := by
    unfold dotQ
    calc ∑ t : Fin m, (∑ j : Fin d, (x j : ℚ) • b j) t * (∑ j : Fin d, (x j : ℚ) • b j) t
        ≤ ∑ _t : Fin m, (r : ℚ) ^ 2 := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbox t) 2
      _ = (m * r ^ 2 : ℕ) := by simp [Nat.cast_mul, Nat.cast_pow]
  have hlt : ((m * r ^ 2 : ℕ) : ℚ) < (L : ℚ) := by exact_mod_cast hfit
  linarith

end BareissGramSchmidt

section BranchAndBoundAndL1

/-- Soundness of the `4096`-scaled integer branch-and-bound pruning rule
(`bls-opposite-separation.md` lines `111–116`): if `4096 * num / den ≤ R`, then
`num.natAbs ≤ Nat.sqrt (R * den / 4096)` (for `num = (D_i * x_i + s) ^ 2`) and subtracting
the floored contribution leaves a valid upper bound on the remaining allowance. -/
theorem bnb_step_sound {R Dprev Di : ℕ} {val : ℤ}
    (hDp : 0 < Dprev) (hDi : 0 < Di)
    (hrem : 4096 * val ^ 2 ≤ (R : ℤ) * (Di * Dprev : ℕ)) :
    let den := Di * Dprev
    let c := (4096 * val.natAbs ^ 2) / den
    val.natAbs ≤ Nat.sqrt (R * den / 4096) ∧
    c ≤ R ∧
    4096 * (val ^ 2 : ℚ) / (den : ℚ) ≤ (R : ℚ) ∧
    (R : ℚ) - 4096 * (val ^ 2 : ℚ) / (den : ℚ) ≤ ((R - c : ℕ) : ℚ) := by
  dsimp only
  set den := Di * Dprev
  have hden_pos : 0 < den := Nat.mul_pos hDi hDp
  have hnat : 4096 * val.natAbs ^ 2 ≤ R * den := by
    have : ((4096 * val.natAbs ^ 2 : ℕ) : ℤ) ≤ ((R * den : ℕ) : ℤ) := by
      have hv : ((val.natAbs ^ 2 : ℕ) : ℤ) = val ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      simpa [Nat.cast_mul, hv] using hrem
    exact_mod_cast this
  have hsq : val.natAbs ^ 2 ≤ R * den / 4096 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 4096)).mpr (by omega)
  have hsqrt : val.natAbs ≤ Nat.sqrt (R * den / 4096) := Nat.le_sqrt.mpr (by simpa [sq] using hsq)
  have hc_le : (4096 * val.natAbs ^ 2) / den ≤ R :=
    Nat.div_le_of_le_mul (by linarith [hnat])
  have hq_le : 4096 * (val ^ 2 : ℚ) / (den : ℚ) ≤ (R : ℚ) := by
    refine (div_le_iff₀ (by exact_mod_cast hden_pos)).mpr ?_
    have : ((4096 * val.natAbs ^ 2 : ℕ) : ℚ) ≤ ((R * den : ℕ) : ℚ) := by exact_mod_cast hnat
    have hv : ((val.natAbs ^ 2 : ℕ) : ℚ) = (val : ℚ) ^ 2 := by
      have h1 : ((val.natAbs ^ 2 : ℕ) : ℤ) = val ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      calc ((val.natAbs ^ 2 : ℕ) : ℚ) = (((val.natAbs ^ 2 : ℕ) : ℤ) : ℚ) := by norm_cast
        _ = ((val ^ 2 : ℤ) : ℚ) := by rw [h1]
        _ = (val : ℚ) ^ 2 := by push_cast; rfl
    simpa [Nat.cast_mul, hv] using this
  have hfloor_le : (((4096 * val.natAbs ^ 2) / den : ℕ) : ℚ) ≤
      4096 * (val ^ 2 : ℚ) / (den : ℚ) := by
    have hmul := Nat.div_mul_le_self (4096 * val.natAbs ^ 2) den
    refine (le_div_iff₀ (by exact_mod_cast hden_pos)).mpr ?_
    have : ((((4096 * val.natAbs ^ 2) / den * den : ℕ)) : ℚ) ≤
        ((4096 * val.natAbs ^ 2 : ℕ) : ℚ) := by exact_mod_cast hmul
    have hv : ((val.natAbs ^ 2 : ℕ) : ℚ) = (val : ℚ) ^ 2 := by
      have h1 : ((val.natAbs ^ 2 : ℕ) : ℤ) = val ^ 2 := by rw [Nat.cast_pow, Int.natAbs_sq]
      calc ((val.natAbs ^ 2 : ℕ) : ℚ) = (((val.natAbs ^ 2 : ℕ) : ℤ) : ℚ) := by norm_cast
        _ = ((val ^ 2 : ℤ) : ℚ) := by rw [h1]
        _ = (val : ℚ) ^ 2 := by push_cast; rfl
    simpa [Nat.cast_mul, hv] using this
  have hsub : ((R - (4096 * val.natAbs ^ 2) / den : ℕ) : ℚ) =
      (R : ℚ) - (((4096 * val.natAbs ^ 2) / den : ℕ) : ℚ) := Nat.cast_sub hc_le
  exact ⟨hsqrt, hc_le, hq_le, by linarith⟩

/-- Any two integer vectors of `ℓ¹` norm at most `10` with coordinatewise difference at most `4`
have squared Euclidean difference at most `80` (`bls-opposite-separation.md` lines `119–120`). -/
theorem l1_le_ten_l2_sq_le_eighty {m : ℕ} (u v : Fin m → ℤ)
    (hu : ∑ j : Fin m, |u j| ≤ 10)
    (hv : ∑ j : Fin m, |v j| ≤ 10)
    (hinf : ∀ j : Fin m, |u j - v j| ≤ 4) :
    ∑ j : Fin m, (u j - v j) ^ 2 ≤ 80 := by
  have h1 : ∀ j : Fin m, (u j - v j) ^ 2 ≤ 4 * |u j - v j| := fun j => by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (hinf j) (abs_nonneg _)
  have h2 : ∑ j : Fin m, |u j - v j| ≤ 20 := by
    calc ∑ j : Fin m, |u j - v j|
        ≤ ∑ j : Fin m, (|u j| + |v j|) := Finset.sum_le_sum fun j _ => abs_sub _ _
      _ = (∑ j : Fin m, |u j|) + ∑ j : Fin m, |v j| := Finset.sum_add_distrib
      _ ≤ 20 := by linarith
  calc ∑ j : Fin m, (u j - v j) ^ 2
      ≤ ∑ j : Fin m, 4 * |u j - v j| := Finset.sum_le_sum fun j _ => h1 j
    _ = 4 * ∑ j : Fin m, |u j - v j| := (Finset.mul_sum _ _ _).symm
    _ ≤ 80 := by linarith

end BranchAndBoundAndL1

section ConvexBoxExtrema

/-- Convexity of `x ↦ log (1 + exp x)` on `ℝ` (`bls-opposite-separation.md` lines `145–146`). -/
theorem convex_log_one_add_exp :
    ConvexOn ℝ Set.univ (fun x : ℝ => Real.log (1 + Real.exp x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hx : 0 < Real.exp x := Real.exp_pos x
  have hy : 0 < Real.exp y := Real.exp_pos y
  have h1x : 0 < 1 + Real.exp x := by linarith
  have h1y : 0 < 1 + Real.exp y := by linarith
  -- By Hölder's inequality for conjugate exponents:
  -- 1^a * 1^b + (e^x)^a * (e^y)^b ≤ (1 + e^x)^a * (1 + e^y)^b.
  have hholder : 1 + Real.exp (a * x + b * y) ≤
      (1 + Real.exp x) ^ a * (1 + Real.exp y) ^ b := by
    have hp : (1 : ℝ) / (1 + Real.exp x) ^ a * (1 : ℝ) / (1 + Real.exp y) ^ b =
        (1 / (1 + Real.exp x)) ^ a * (1 / (1 + Real.exp y)) ^ b := by
      rw [Real.div_rpow (by linarith) (le_of_lt h1x),
        Real.div_rpow (by linarith) (le_of_lt h1y), Real.one_rpow, Real.one_rpow]
      ring
    have hq : (Real.exp x / (1 + Real.exp x)) ^ a * (Real.exp y / (1 + Real.exp y)) ^ b =
        Real.exp (a * x + b * y) / ((1 + Real.exp x) ^ a * (1 + Real.exp y) ^ b) := by
      rw [Real.div_rpow (le_of_lt hx) (le_of_lt h1x),
        Real.div_rpow (le_of_lt hy) (le_of_lt h1y),
        ← Real.exp_mul x a, ← Real.exp_mul y b, Real.exp_add, mul_comm x a, mul_comm y b]
      ring
    have hw1 : (1 / (1 + Real.exp x)) ^ a * (1 / (1 + Real.exp y)) ^ b ≤
        a * (1 / (1 + Real.exp x)) + b * (1 / (1 + Real.exp y)) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (by norm_num) (le_of_lt h1x))
        (div_nonneg (by norm_num) (le_of_lt h1y)) hab
    have hw2 : (Real.exp x / (1 + Real.exp x)) ^ a * (Real.exp y / (1 + Real.exp y)) ^ b ≤
        a * (Real.exp x / (1 + Real.exp x)) + b * (Real.exp y / (1 + Real.exp y)) :=
      Real.geom_mean_le_arith_mean2_weighted ha hb
        (div_nonneg (le_of_lt hx) (le_of_lt h1x))
        (div_nonneg (le_of_lt hy) (le_of_lt h1y)) hab
    have hsum1 : a * (1 / (1 + Real.exp x)) + b * (1 / (1 + Real.exp y)) +
        (a * (Real.exp x / (1 + Real.exp x)) + b * (Real.exp y / (1 + Real.exp y))) = 1 := by
      have ha1 : a * (1 / (1 + Real.exp x)) + a * (Real.exp x / (1 + Real.exp x)) = a := by
        field_simp [ne_of_gt h1x]
      have hb1 : b * (1 / (1 + Real.exp y)) + b * (Real.exp y / (1 + Real.exp y)) = b := by
        field_simp [ne_of_gt h1y]
      linarith
    have hden_pos : 0 < (1 + Real.exp x) ^ a * (1 + Real.exp y) ^ b :=
      mul_pos (Real.rpow_pos_of_pos h1x a) (Real.rpow_pos_of_pos h1y b)
    have htot : (1 + Real.exp (a * x + b * y)) /
        ((1 + Real.exp x) ^ a * (1 + Real.exp y) ^ b) ≤ 1 := by
      have : (1 + Real.exp (a * x + b * y)) /
          ((1 + Real.exp x) ^ a * (1 + Real.exp y) ^ b) =
          (1 / (1 + Real.exp x)) ^ a * (1 / (1 + Real.exp y)) ^ b +
          (Real.exp x / (1 + Real.exp x)) ^ a * (Real.exp y / (1 + Real.exp y)) ^ b := by
        rw [add_div, hq, ← hp]; ring
      linarith
    exact (div_le_one hden_pos).mp htot
  have hlog := Real.log_le_log (by positivity : 0 < 1 + Real.exp (a * x + b * y)) hholder
  rwa [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos h1x a))
    (ne_of_gt (Real.rpow_pos_of_pos h1y b)),
    Real.log_rpow h1x, Real.log_rpow h1y] at hlog

/-- Helper: a convex function on `ℝ ^ m` is bounded on the box-`ℓ¹` polytope
`{v | ∀ j, |v j| ≤ 4 ∧ ∑ |v j| ≤ 12}` by its maximum over vectors with all entries in `{-4, 0, 4}`
and at most `3` nonzero entries (`bls-opposite-separation.md` lines `147–152`). -/
theorem convex_box_l1_le_three_pm4 {m : ℕ} (hm : 3 ≤ m)
    {f : (Fin m → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {M : ℝ}
    (hvert : ∀ v : Fin m → ℝ,
      (∀ j : Fin m, v j = 4 ∨ v j = -4 ∨ v j = 0) →
      (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card = 3 →
      f v ≤ M) :
    ∀ v : Fin m → ℝ,
      (∀ j : Fin m, |v j| ≤ 4) →
      ∑ j : Fin m, |v j| ≤ 12 →
      f v ≤ M := by
  -- Step 1: any point with ≤ 2 nonzero entries in {-4, 0, 4} is the midpoint of two with 1 more.
  have hpad : ∀ k : ℕ, ∀ v : Fin m → ℝ,
      (∀ j : Fin m, v j = 4 ∨ v j = -4 ∨ v j = 0) →
      (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card = 3 - k →
      k ≤ 3 → f v ≤ M := by
    intro k
    induction k with
    | zero => intro v hv hc _; exact hvert v hv (by simpa using hc)
    | succ k' ih =>
      intro v hv hc hk
      have hlt : (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card < m := by omega
      have hzero : ∃ i : Fin m, v i = 0 := by
        by_contra hno; push Not at hno
        have hall : Finset.univ.filter (fun j : Fin m => v j ≠ 0) = Finset.univ :=
          Finset.filter_true_of_mem fun j _ => hno j
        rw [hall, Finset.card_univ, Fintype.card_fin] at hlt
        omega
      obtain ⟨i, hi⟩ := hzero
      set vpos : Fin m → ℝ := Function.update v i 4
      set vneg : Fin m → ℝ := Function.update v i (-4)
      have hmid : (1 / 2 : ℝ) • vpos + (1 / 2 : ℝ) • vneg = v := by
        ext j; by_cases hj : j = i
        · subst hj; simp [vpos, vneg, hi]
        · simp [vpos, vneg, hj]; ring
      have hcard_upd : ∀ c : ℝ, c ≠ 0 →
          (Finset.univ.filter (fun j : Fin m => Function.update v i c j ≠ 0)).card =
          (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card + 1 := by
        intro c hc0
        have heq : Finset.univ.filter (fun j : Fin m => Function.update v i c j ≠ 0) =
            insert i (Finset.univ.filter (fun j : Fin m => v j ≠ 0)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj : j = i
          · subst hj; simp [hc0]
          · simp [hj]
        rw [heq, Finset.card_insert_of_notMem (by simp [hi])]
      have hfp : f vpos ≤ M := ih vpos
        (fun j => by
          by_cases hj : j = i
          · subst hj; left; simp [vpos]
          · simpa [vpos, hj] using hv j)
        (by rw [hcard_upd 4 (by norm_num), hc]; omega) (by omega)
      have hfn : f vneg ≤ M := ih vneg
        (fun j => by
          by_cases hj : j = i
          · subst hj; right; left; simp [vneg]
          · simpa [vneg, hj] using hv j)
        (by rw [hcard_upd (-4) (by norm_num), hc]; omega) (by omega)
      have hconv := hf.2 (Set.mem_univ vpos) (Set.mem_univ vneg)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rw [hmid] at hconv
      simp only [smul_eq_mul] at hconv
      linarith
  have hv_le3 : ∀ v : Fin m → ℝ,
      (∀ j : Fin m, v j = 4 ∨ v j = -4 ∨ v j = 0) →
      (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card ≤ 3 → f v ≤ M := fun v hv hc =>
    hpad (3 - (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card) v hv (by omega) (by omega)
  -- Step 2: reduce arbitrary v by strong induction on the number of strict interior coords
  -- 0 < |v j| < 4.
  have hgen : ∀ n : ℕ, ∀ v : Fin m → ℝ,
      (Finset.univ.filter (fun j : Fin m => 0 < |v j| ∧ |v j| < 4)).card = n →
      (∀ j : Fin m, |v j| ≤ 4) →
      ∑ j : Fin m, |v j| ≤ 12 →
      f v ≤ M := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hn hbox hsum
      by_cases h0 : n = 0
      · -- Every entry is in {-4, 0, 4}; count of nonzeros is ≤ 3 since 4 * card = ∑ |v j| ≤ 12.
        have hall : ∀ j : Fin m, v j = 4 ∨ v j = -4 ∨ v j = 0 := by
          intro j
          by_cases hj : v j = 0
          · exact Or.inr (Or.inr hj)
          · have hpos : 0 < |v j| := abs_pos.mpr hj
            have hlt : ¬ |v j| < 4 := fun h => by
              have hmem : j ∈ Finset.univ.filter (fun j : Fin m => 0 < |v j| ∧ |v j| < 4) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos, h⟩
              have hemp : (Finset.univ.filter (fun j : Fin m => 0 < |v j| ∧ |v j| < 4)) = ∅ :=
                Finset.card_eq_zero.mp (hn.trans h0)
              rw [hemp] at hmem; exact Finset.notMem_empty j hmem
            have habs : |v j| = 4 := le_antisymm (hbox j) (not_lt.mp hlt)
            rcases eq_or_eq_neg_of_abs_eq habs with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        have hcard3 : (Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card ≤ 3 := by
          have hsum_eq : ∑ j : Fin m, |v j| =
              4 * ((Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card : ℝ) := by
            have : ∀ j : Fin m, |v j| = if v j ≠ 0 then 4 else 0 := fun j => by
              rcases hall j with h | h | h
              · simp [h]
              · simp [h]
              · simp [h]
            simp_rw [this]
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            ring
          have : (4 : ℝ) * ((Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card : ℝ) ≤ 12 := by
            linarith
          have : ((Finset.univ.filter (fun j : Fin m => v j ≠ 0)).card : ℝ) ≤ 3 := by linarith
          exact_mod_cast this
        exact hv_le3 v hall hcard3
      · -- At least one strict interior entry 0 < |v i| < 4.
        set S := Finset.univ.filter (fun j : Fin m => 0 < |v j| ∧ |v j| < 4)
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        by_cases h2 : 2 ≤ S.card
        · -- Two distinct interior entries i, j: perturb in opposite directions!
          obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          have hi_b := (Finset.mem_filter.mp hi).2
          have hj_b := (Finset.mem_filter.mp hj).2
          set si : ℝ := if 0 ≤ v i then 1 else -1
          set sj : ℝ := if 0 ≤ v j then 1 else -1
          have hsi : |si| = 1 := by dsimp [si]; split_ifs <;> norm_num
          have hsj : |sj| = 1 := by dsimp [sj]; split_ifs <;> norm_num
          have hvi_eq : v i = si * |v i| := by
            dsimp [si]; split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
          have hvj_eq : v j = sj * |v j| := by
            dsimp [sj]; split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · rw [neg_one_mul, abs_of_neg (not_le.mp h), neg_neg]
          set ep : ℝ := min (4 - |v i|) |v j|
          set em : ℝ := min |v i| (4 - |v j|)
          have hep : 0 < ep := lt_min (by linarith) hj_b.1
          have hem : 0 < em := lt_min hi_b.1 (by linarith)
          set wp : Fin m → ℝ := Function.update (Function.update v i (v i + ep * si))
            j (v j - ep * sj)
          set wm : Fin m → ℝ := Function.update (Function.update v i (v i - em * si))
            j (v j + em * sj)
          have hwp_abs : ∀ t : Fin m,
              |wp t| = if t = i then |v i| + ep else if t = j then |v j| - ep else |v t| := by
            intro t
            by_cases htj : t = j
            · subst htj
              simp only [wp, Function.update_self, ite_eq_right hij.symm, ite_true]
              conv_lhs => rw [hvj_eq]
              rw [show sj * |v t| - ep * sj = sj * (|v t| - ep) by ring,
                abs_mul, hsj, one_mul, abs_of_nonneg (by
                  have : ep ≤ |v t| := min_le_right _ _; linarith)]
            · by_cases hti : t = i
              · subst hti
                simp only [wp, Function.update_of_ne hij, Function.update_self, ite_true]
                conv_lhs => rw [hvi_eq]
                rw [show si * |v t| + ep * si = si * (|v t| + ep) by ring,
                  abs_mul, hsi, one_mul, abs_of_nonneg (by linarith)]
              · simp [wp, htj, hti]
          have hwm_abs : ∀ t : Fin m,
              |wm t| = if t = i then |v i| - em else if t = j then |v j| + em else |v t| := by
            intro t
            by_cases htj : t = j
            · subst htj
              simp only [wm, Function.update_self, ite_eq_right hij.symm, ite_true]
              conv_lhs => rw [hvj_eq]
              rw [show sj * |v t| + em * sj = sj * (|v t| + em) by ring,
                abs_mul, hsj, one_mul, abs_of_nonneg (by linarith)]
            · by_cases hti : t = i
              · subst hti
                simp only [wm, Function.update_of_ne hij, Function.update_self, ite_true]
                conv_lhs => rw [hvi_eq]
                rw [show si * |v t| - em * si = si * (|v t| - em) by ring,
                  abs_mul, hsi, one_mul, abs_of_nonneg (by
                    have : em ≤ |v t| := min_le_left _ _; linarith)]
              · simp [wm, htj, hti]
          have hwp_box : ∀ t : Fin m, |wp t| ≤ 4 := fun t => by
            rw [hwp_abs t]; split_ifs with h1 h2
            · have : ep ≤ 4 - |v i| := min_le_left _ _; linarith
            · have : ep ≤ |v j| := min_le_right _ _; linarith
            · exact hbox t
          have hwm_box : ∀ t : Fin m, |wm t| ≤ 4 := fun t => by
            rw [hwm_abs t]; split_ifs with h1 h2
            · have : em ≤ |v i| := min_le_left _ _; linarith
            · have : em ≤ 4 - |v j| := min_le_right _ _; linarith
            · exact hbox t
          have hwp_sum : ∑ t : Fin m, |wp t| = ∑ t : Fin m, |v t| := by
            have hd : ∀ t : Fin m, |wp t| - |v t| =
                (if t = i then ep else 0) + (if t = j then -ep else 0) := fun t => by
              rw [hwp_abs t]; by_cases htj : t = j
              · subst htj; simp [hij.symm]
              · by_cases hti : t = i
                · subst hti; simp [hij]
                · simp [htj, hti]
            have : ∑ t : Fin m, (|wp t| - |v t|) = 0 := by
              simp_rw [hd]; rw [Finset.sum_add_distrib]; simp
            rw [Finset.sum_sub_distrib] at this; linarith
          have hwm_sum : ∑ t : Fin m, |wm t| = ∑ t : Fin m, |v t| := by
            have hd : ∀ t : Fin m, |wm t| - |v t| =
                (if t = i then -em else 0) + (if t = j then em else 0) := fun t => by
              rw [hwm_abs t]; by_cases htj : t = j
              · subst htj; simp [hij.symm]
              · by_cases hti : t = i
                · subst hti; simp [hij]
                · simp [htj, hti]
            have : ∑ t : Fin m, (|wm t| - |v t|) = 0 := by
              simp_rw [hd]; rw [Finset.sum_add_distrib]; simp
            rw [Finset.sum_sub_distrib] at this; linarith
          have hwp_lt :
              (Finset.univ.filter (fun t : Fin m => 0 < |wp t| ∧ |wp t| < 4)).card < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro t ht
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              by_cases hti : t = i
              · subst hti; exact hi_b
              by_cases htj : t = j
              · subst htj; exact hj_b
              rw [hwp_abs t, ite_eq_right hti, ite_eq_right htj] at ht; exact ht
            · intro heq
              rcases min_cases (4 - |v i|) |v j| with ⟨he, _⟩ | ⟨he, _⟩
              · have hm : i ∈ S := hi
                rw [← heq] at hm
                have := (Finset.mem_filter.mp hm).2.2
                rw [hwp_abs i, ite_eq_left rfl] at this; linarith [hep, he]
              · have hm : j ∈ S := hj
                rw [← heq] at hm
                have := (Finset.mem_filter.mp hm).2.1
                rw [hwp_abs j, ite_eq_right hij.symm, ite_eq_left rfl] at this; linarith [hep, he]
          have hwm_lt :
              (Finset.univ.filter (fun t : Fin m => 0 < |wm t| ∧ |wm t| < 4)).card < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro t ht
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              by_cases hti : t = i
              · subst hti; exact hi_b
              by_cases htj : t = j
              · subst htj; exact hj_b
              rw [hwm_abs t, ite_eq_right hti, ite_eq_right htj] at ht; exact ht
            · intro heq
              rcases min_cases |v i| (4 - |v j|) with ⟨he, _⟩ | ⟨he, _⟩
              · have hm : i ∈ S := hi
                rw [← heq] at hm
                have := (Finset.mem_filter.mp hm).2.1
                rw [hwm_abs i, ite_eq_left rfl] at this; linarith [hem, he]
              · have hm : j ∈ S := hj
                rw [← heq] at hm
                have := (Finset.mem_filter.mp hm).2.2
                rw [hwm_abs j, ite_eq_right hij.symm, ite_eq_left rfl] at this; linarith [hem, he]
          have hfp : f wp ≤ M := ih _ hwp_lt wp rfl hwp_box (hwp_sum ▸ hsum)
          have hfm : f wm ≤ M := ih _ hwm_lt wm rfl hwm_box (hwm_sum ▸ hsum)
          set a : ℝ := em / (ep + em)
          set b : ℝ := ep / (ep + em)
          have hab_pos : 0 < ep + em := by linarith
          have hcomb : a • wp + b • wm = v := by
            ext t
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases htj : t = j
            · subst htj; simp only [wp, wm, Function.update_self, a, b]
              field_simp [ne_of_gt hab_pos]; ring
            · by_cases hti : t = i
              · subst hti; simp only [wp, wm, Function.update_of_ne hij, Function.update_self, a, b]
                field_simp [ne_of_gt hab_pos]; ring
              · simp only [wp, wm, Function.update_of_ne htj, Function.update_of_ne hti, a, b]
                field_simp [ne_of_gt hab_pos]; ring
          have hconv := hf.2 (Set.mem_univ wp) (Set.mem_univ wm)
            (div_nonneg (le_of_lt hem) (le_of_lt hab_pos))
            (div_nonneg (le_of_lt hep) (le_of_lt hab_pos))
            (by field_simp [ne_of_gt hab_pos]; ring)
          rw [hcomb] at hconv
          simp only [smul_eq_mul] at hconv
          calc f v ≤ a * f wp + b * f wm := hconv
            _ ≤ a * M + b * M := add_le_add
                (mul_le_mul_of_nonneg_left hfp (div_nonneg (le_of_lt hem) (le_of_lt hab_pos)))
                (mul_le_mul_of_nonneg_left hfm (div_nonneg (le_of_lt hep) (le_of_lt hab_pos)))
            _ = M := by dsimp only [a, b]; field_simp [ne_of_gt hab_pos]; ring
        · -- Exactly 1 strict interior entry i: all others are multiples of 4, so ∑_{t≠i} |v t| ≤ 8.
          have hS1 : S.card = 1 := by omega
          obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hS1
          have hi : i ∈ S := by rw [hi_eq]; simp
          have hi_b := (Finset.mem_filter.mp hi).2
          have hother : ∀ t : Fin m, t ≠ i → v t = 4 ∨ v t = -4 ∨ v t = 0 := by
            intro t hti
            by_cases ht0 : v t = 0
            · exact Or.inr (Or.inr ht0)
            · have hpos : 0 < |v t| := abs_pos.mpr ht0
              have hnl : ¬ |v t| < 4 := fun h => by
                have hm : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hpos, h⟩
                rw [hi_eq, Finset.mem_singleton] at hm; exact hti hm
              rcases eq_or_eq_neg_of_abs_eq (le_antisymm (hbox t) (not_lt.mp hnl)) with h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
          set other_nz := (Finset.univ.erase i).filter (fun t : Fin m => v t ≠ 0)
          have hother_sum : ∑ t ∈ Finset.univ.erase i, |v t| = 4 * (other_nz.card : ℝ) := by
            have : ∀ t ∈ Finset.univ.erase i, |v t| = if v t ≠ 0 then 4 else 0 := fun t ht => by
              rcases hother t (Finset.mem_erase.mp ht).1 with h | h | h
              · simp [h]
              · simp [h]
              · simp [h]
            rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const,
              Finset.sum_const_zero, add_zero, nsmul_eq_mul]
            ring
          have hsplit : ∑ t : Fin m, |v t| = |v i| + ∑ t ∈ Finset.univ.erase i, |v t| :=
            (Finset.add_sum_erase Finset.univ (fun t => |v t|) (Finset.mem_univ i)).symm
          have hnz_le2 : other_nz.card ≤ 2 := by
            have : (4 : ℝ) * (other_nz.card : ℝ) < 12 := by linarith [hi_b.1, hother_sum, hsplit]
            have : (other_nz.card : ℝ) < 3 := by linarith
            have : other_nz.card < 3 := by exact_mod_cast this
            omega
          set vpos : Fin m → ℝ := Function.update v i 4
          set vneg : Fin m → ℝ := Function.update v i (-4)
          have hval : ∀ c : ℝ, c = 4 ∨ c = -4 →
              (∀ t : Fin m, Function.update v i c t = 4 ∨ Function.update v i c t = -4 ∨
                Function.update v i c t = 0) ∧
              (Finset.univ.filter (fun t : Fin m => Function.update v i c t ≠ 0)).card ≤ 3 := by
            intro c hc
            refine ⟨fun t => ?_, ?_⟩
            · by_cases ht : t = i
              · subst ht; rcases hc with rfl | rfl <;> simp
              · simpa [ht] using hother t ht
            · have hsub : Finset.univ.filter (fun t : Fin m => Function.update v i c t ≠ 0) ⊆
                  insert i other_nz := by
                intro t ht
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                by_cases hti : t = i
                · subst hti; simp
                · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                    ⟨Finset.mem_erase.mpr ⟨hti, Finset.mem_univ t⟩, by simpa [hti] using ht⟩)
              exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
          have hp_spec := hval 4 (Or.inl rfl)
          have hn_spec := hval (-4) (Or.inr rfl)
          have hfp : f vpos ≤ M := hv_le3 vpos hp_spec.1 hp_spec.2
          have hfn : f vneg ≤ M := hv_le3 vneg hn_spec.1 hn_spec.2
          set a : ℝ := (v i + 4) / 8
          set b : ℝ := (4 - v i) / 8
          have hab : a + b = 1 := by dsimp [a, b]; ring
          have ha : 0 ≤ a := by
            have := neg_le_of_abs_le (hbox i); dsimp [a]; linarith
          have hb : 0 ≤ b := by
            have := le_of_abs_le (hbox i); dsimp [b]; linarith
          have hcomb : a • vpos + b • vneg = v := by
            ext t; by_cases ht : t = i
            · subst ht; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                vpos, vneg, Function.update_self, a, b]; ring
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                vpos, vneg, Function.update_of_ne ht, a, b]; ring
          have hconv := hf.2 (Set.mem_univ vpos) (Set.mem_univ vneg) ha hb hab
          rw [hcomb] at hconv
          simp only [smul_eq_mul] at hconv
          calc f v ≤ a * f vpos + b * f vneg := hconv
            _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left hfp ha)
                (mul_le_mul_of_nonneg_left hfn hb)
            _ = M := by rw [← add_mul, hab, one_mul]
  exact fun v hbox hsum => hgen _ v rfl hbox hsum

end ConvexBoxExtrema

end ProximityGap.BlsLatticeGramCert
