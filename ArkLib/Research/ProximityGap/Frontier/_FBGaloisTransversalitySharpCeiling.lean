/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ArkLib Contributors
-/
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import ArkLib.Research.ProximityGap.Frontier._OCPieceBHeightNormCeiling
import ArkLib.Research.ProximityGap.Frontier._G82TransversalityCRTThreshold

/-!
# FB / galois-transversality (2026-09-06): the seam has ZERO width — the Parseval-sharp
single-relation coverage ceiling coincides exactly with the G82 CRT contradiction threshold

## The two numbers (doctrine v2 §3 item 1) reconstructed

Doctrine v2 (`docs/kb/deltastar-466-tool-shape-doctrine-v2-2026-07-10.md`) ranked the
Galois / prime-ideal transversality seam first because "the height ceiling `≈ 0.22·n/log n`
versus the requirement `≈ 0.25·n/log n`" looked within constants.  In the census-determinant
(CRT) gauge these are:

* **ceiling** — OC-PIECEB `valuation_log_ceiling` instantiated at height `H = 6`, degree
  `φ = n/2`: a support-6 height-1 relation `β ∈ ℤ[ζ_n]` with `p^k ∣ N(β)` obeys
  `k · log p ≤ (n/2) · log 6`, i.e. `k ≤ heightCoverageCap n p = (n/2)·log 6/log p`;
  at `p = n⁴` this is `(log 6 / 8)·n/ln n = 0.2240·n/ln n`;
* **requirement** — the only exact requirement ever formalized in this gauge is G82's CRT
  contradiction threshold `crtThreshold n p = (n/4)·log 6/log p = 0.1120·n/ln n` (common
  coverage of a full-rank support-6 family beyond it is contradictory); the `0.25` of v2
  has no surviving derivation (`0.25·n/ln n = n/ln p` at `p = n⁴`, a certificate of size
  `e^n`) and was superseded the same day by G82's exact `0.112` — which sits BELOW the
  ceiling, so the seam was never height-blocked (G82: "coverage-blocked").

## What this file proves (Mathlib-only analytic core + the weld)

The OC-PIECEB ceiling used the triangle inequality `|σ_a(β)| ≤ Σ|c_j| = 6` at every one of
the `m = n/2` embeddings.  That is lossy by exactly a factor two in the exponent: Parseval
over the primitive `2m`-th roots gives `Σ_a |σ_a β|² = m · Σ_j |c_j|²`, and AM–GM turns it
into

  `|N(β)|² = ∏_a |σ_a β|² ≤ (Σ_j |c_j|²)^m`,   i.e.   `|N(β)| ≤ (Σ_j |c_j|²)^{m/2}`.

For a no-fold support-6 `±1` relation `Σ_j |c_j|² = 6`, so `p^k ≤ |N(β)| ≤ 6^{m/2} = 6^{n/4}`
and

  `k · log p ≤ (n/4) · log 6`,   i.e.   `k ≤ crtThreshold n p`   (EXACTLY G82's threshold).

So the single-relation allowance and the CRT contradiction threshold are the SAME number: the
"factor 2 slack" G82 recorded was the ℓ¹ loss, and the "within constants" gap of v2 is zero
width.  No relation, and (G86H + G87V) no full-rank family, can ever reach strictly above
`s*`; the CRT amplification can never fire.  This is the fence direction proved sharp, not a
certificate for CORE.

* `sum_zpow_mul_conj_zpow` — orthogonality of the primitive `2m`-th roots
  `Σ_{t<m} ζ^{(2t+1)j} · conj(ζ^{(2t+1)k}) = m·[j = k]`.
* `parseval_evalOdd` — `Σ_{t<m} |E_t(c)|² = m · Σ_j |c_j|²` for the negacyclic evaluations
  `E_t(c) = Σ_j c_j ζ^{(2t+1)j}`.
* `normSq_normProd_le_pow` — **the Parseval–AM–GM norm envelope**
  `|∏_t E_t(c)|² ≤ (Σ_j |c_j|²)^m`.
* `parseval_envelope_attained` — the envelope is attained (`c = 2·δ₀`, the antipodal fold
  `ζ⁰ − ζ^m = 2`, the AvRH `r = 2` maximizer): the archimedean side is sharp.
* `sharp_coverage_log_ceiling` — arithmetic consumer: `p^k ∣ N`, `N ≠ 0`, `N = ∏_t E_t(c)`,
  `Σ|c_j|² ≤ S` ⟹ `k · log p ≤ (m/2) · log S`.
* `support_six_coverage_le_crtThreshold` (HEADLINE) — with `S = 6`, `n = 2m`:
  `k ≤ crtThreshold n p`; and `sharpSingleRelationCap_eq_crtThreshold`,
  `sharpSingleRelationCap_eq_half_heightCoverageCap`: the sharp cap IS the G82 threshold
  and is exactly half the OC-PIECEB allowance.

**Instantiation (documented, as in OC-PIECEB/G82, not formalized here):** for `n = 2m` a
power of two and `p ≡ 1 (mod n)`, `ℤ[ζ_n]` has the `m` degree-one primes `𝔭_a`, `a` odd,
`N(β) = ∏_{a odd} σ_a(β) = ∏_{t<m} E_t(c)` is the field norm, and `k = #{a : β ∈ 𝔭_a}`
distinct degree-one primes dividing `β` force `p^k ∣ N(β)`.

**Classification (dossier v4 §6):** unconditional component (the envelope) + exact pin of
the seam width (zero) + refutation/no-go of the "slack in the assembly" reading.  No bound on
`M(μ_n)`; CORE remains OPEN / ON-BGK.  Probe: `scripts/probes/fb_galois_transversality.py`.
KB: `docs/kb/deltastar-fable-galois-transversality-2026-09-06.md`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArkLib.ProximityGap.Frontier.FBGaloisTransversality

open Finset Complex
open scoped BigOperators

variable {m : ℕ}

/-- The exponent `(2t+1)·j` of the `t`-th primitive `2m`-th root at the `j`-th basis
element, as an integer (so that conjugation is `ζ ↦ ζ⁻¹` on the nose). -/
def oddExp (t j : ℕ) : ℤ := (2 * (t : ℤ) + 1) * (j : ℤ)

/-- Negacyclic evaluation of the coefficient vector `c ∈ ℂ^m` at `ζ^{2t+1}`: this is the
`t`-th archimedean embedding `σ_{2t+1}(β)` of `β = Σ_j c_j ζ^j ∈ ℤ[ζ_{2m}]`. -/
noncomputable def evalOdd (ζ : ℂ) (c : Fin m → ℂ) (t : ℕ) : ℂ :=
  ∑ j : Fin m, c j * ζ ^ oddExp t j

/-- The product of all `m` odd-embedding evaluations: the cyclotomic norm `N(β)` when `m` is
a power of two (every odd residue mod `2m` is a unit). -/
noncomputable def normProd (ζ : ℂ) (c : Fin m → ℂ) : ℂ :=
  ∏ t ∈ range m, evalOdd ζ c t

/-- On the unit circle, conjugation of a `zpow` is the negative `zpow`. -/
theorem conj_zpow_of_norm_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (e : ℤ) :
    (starRingEnd ℂ) (ζ ^ e) = ζ ^ (-e) := by
  rw [map_zpow₀, ← Complex.inv_eq_conj hζ, inv_zpow']

/-- One term of the Gram sum collapses to `ζ^{j-k} · (ζ^{2(j-k)})^t`. -/
theorem zpow_mul_conj_zpow_eq {ζ : ℂ} (h0 : ζ ≠ 0) (h1 : ‖ζ‖ = 1) (t j k : ℕ) :
    ζ ^ oddExp t j * (starRingEnd ℂ) (ζ ^ oddExp t k)
      = ζ ^ ((j : ℤ) - k) * (ζ ^ (2 * ((j : ℤ) - k))) ^ t := by
  rw [conj_zpow_of_norm_one h1, ← zpow_add₀ h0, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ h0]
  congr 1
  unfold oddExp
  ring

/-- **Orthogonality of the primitive `2m`-th roots.**  For `ζ` a primitive `2m`-th root of
unity and `j, k < m`,
`Σ_{t<m} ζ^{(2t+1)j} · conj(ζ^{(2t+1)k}) = m·[j = k]`. -/
theorem sum_zpow_mul_conj_zpow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) (hm : 0 < m)
    (j k : Fin m) :
    ∑ t ∈ range m, ζ ^ oddExp t j * (starRingEnd ℂ) (ζ ^ oddExp t k)
      = if j = k then (m : ℂ) else 0 := by
  have h2m : 2 * m ≠ 0 := by omega
  have h0 : ζ ≠ 0 := hζ.ne_zero h2m
  have h1 : ‖ζ‖ = 1 := hζ.norm'_eq_one h2m
  simp_rw [zpow_mul_conj_zpow_eq h0 h1]
  rw [← Finset.mul_sum]
  by_cases hjk : j = k
  · subst hjk
    simp
  · rw [if_neg hjk]
    have hj : ((j : ℕ) : ℤ) < m := by exact_mod_cast j.isLt
    have hk : ((k : ℕ) : ℤ) < m := by exact_mod_cast k.isLt
    have hj0 : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
    have hk0 : (0 : ℤ) ≤ ((k : ℕ) : ℤ) := by positivity
    have hdne : ((j : ℕ) : ℤ) - k ≠ 0 := by
      intro h
      apply hjk
      apply Fin.ext
      omega
    -- ξ := ζ^{2(j-k)} satisfies ξ^m = 1 and ξ ≠ 1
    have hξm : (ζ ^ (2 * (((j : ℕ) : ℤ) - k))) ^ m = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      have : 2 * (((j : ℕ) : ℤ) - k) * (m : ℤ) = ((2 * m : ℕ) : ℤ) * (((j : ℕ) : ℤ) - k) := by
        push_cast; ring
      rw [this, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    have hξ1 : ζ ^ (2 * (((j : ℕ) : ℤ) - k)) ≠ 1 := by
      intro h
      rw [hζ.zpow_eq_one_iff_dvd] at h
      obtain ⟨q, hq⟩ := h
      push_cast at hq
      -- 2(j-k) = 2m·q, so j - k = m·q with |j-k| < m and j-k ≠ 0
      have hq' : ((j : ℕ) : ℤ) - k = (m : ℤ) * q := by linarith
      have hmpos : (0 : ℤ) < m := by exact_mod_cast hm
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · have h1' : q ≤ -1 := by omega
        have : (m : ℤ) * q ≤ (m : ℤ) * (-1) := mul_le_mul_of_nonneg_left h1' hmpos.le
        omega
      · subst hq0
        simp at hq'
        exact hdne hq'
      · have h1' : 1 ≤ q := by omega
        have : (m : ℤ) * 1 ≤ (m : ℤ) * q := mul_le_mul_of_nonneg_left h1' hmpos.le
        omega
    have hsum : ∑ t ∈ range m, (ζ ^ (2 * (((j : ℕ) : ℤ) - k))) ^ t = 0 := by
      have hgs := geom_sum_mul (ζ ^ (2 * (((j : ℕ) : ℤ) - k))) m
      rw [hξm, sub_self] at hgs
      rcases mul_eq_zero.mp hgs with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hξ1
    rw [hsum, mul_zero]

/-- **Parseval for the negacyclic evaluations.**
`Σ_{t<m} |E_t(c)|² = m · Σ_j |c_j|²`. -/
theorem parseval_evalOdd {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) (hm : 0 < m)
    (c : Fin m → ℂ) :
    ∑ t ∈ range m, normSq (evalOdd ζ c t) = (m : ℝ) * ∑ j, normSq (c j) := by
  have key : ∀ t, evalOdd ζ c t * (starRingEnd ℂ) (evalOdd ζ c t)
      = ∑ j, ∑ k, (c j * (starRingEnd ℂ) (c k))
          * (ζ ^ oddExp t j * (starRingEnd ℂ) (ζ ^ oddExp t k)) := by
    intro t
    unfold evalOdd
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul]
    ring
  have hC : ((∑ t ∈ range m, normSq (evalOdd ζ c t) : ℝ) : ℂ)
      = (((m : ℝ) * ∑ j, normSq (c j) : ℝ) : ℂ) := by
    push_cast
    calc ∑ t ∈ range m, (normSq (evalOdd ζ c t) : ℂ)
        = ∑ t ∈ range m, evalOdd ζ c t * (starRingEnd ℂ) (evalOdd ζ c t) :=
          Finset.sum_congr rfl fun t _ => (Complex.mul_conj _).symm
      _ = ∑ t ∈ range m, ∑ j, ∑ k, (c j * (starRingEnd ℂ) (c k))
            * (ζ ^ oddExp t j * (starRingEnd ℂ) (ζ ^ oddExp t k)) :=
          Finset.sum_congr rfl fun t _ => key t
      _ = ∑ j, ∑ k, (c j * (starRingEnd ℂ) (c k))
            * ∑ t ∈ range m, (ζ ^ oddExp t j * (starRingEnd ℂ) (ζ ^ oddExp t k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ j, ∑ k, (c j * (starRingEnd ℂ) (c k)) * (if j = k then (m : ℂ) else 0) := by
          simp_rw [sum_zpow_mul_conj_zpow hζ hm]
      _ = ∑ j, (c j * (starRingEnd ℂ) (c j)) * (m : ℂ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [mul_ite, mul_zero]
          rw [Finset.sum_ite_eq]
          simp
      _ = (m : ℂ) * ∑ j, (normSq (c j) : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.mul_conj]
          ring
  exact_mod_cast hC

/-- **The Parseval–AM–GM norm envelope.**  `|∏_t E_t(c)|² ≤ (Σ_j |c_j|²)^m`. -/
theorem normSq_normProd_le_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) (hm : 0 < m)
    (c : Fin m → ℂ) :
    ‖normProd ζ c‖ ^ 2 ≤ (∑ j, ‖c j‖ ^ 2) ^ m := by
  set z : ℕ → ℝ := fun t => normSq (evalOdd ζ c t) with hz
  set S : ℝ := ∑ j, ‖c j‖ ^ 2 with hS
  have hz0 : ∀ t ∈ range m, 0 ≤ z t := fun t _ => normSq_nonneg _
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hpar : ∑ t ∈ range m, z t = (m : ℝ) * S := by
    have := parseval_evalOdd hζ hm c
    simp only [hz, hS, Complex.normSq_eq_norm_sq] at this ⊢
    exact this
  have hamgm := Real.geom_mean_le_arith_mean_weighted (range m) (fun _ => (m : ℝ)⁻¹) z
    (fun _ _ => by positivity) (by simp [Finset.sum_const, Finset.card_range, hmR]) hz0
  have hrhs : ∑ t ∈ range m, (m : ℝ)⁻¹ * z t = S := by
    rw [← Finset.mul_sum, hpar]
    field_simp
  have hlhs : ∏ t ∈ range m, z t ^ (m : ℝ)⁻¹ = (∏ t ∈ range m, z t) ^ (m : ℝ)⁻¹ :=
    Real.finset_prod_rpow _ _ hz0 _
  rw [hrhs, hlhs] at hamgm
  have hprod0 : 0 ≤ ∏ t ∈ range m, z t := Finset.prod_nonneg hz0
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod0 _) hamgm m
  rw [Real.rpow_inv_natCast_pow hprod0 hm.ne'] at hpow
  have hnorm : ‖normProd ζ c‖ ^ 2 = ∏ t ∈ range m, z t := by
    unfold normProd
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp [hz, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  exact hpow

/-- The antipodal-fold vector `c = 2·δ₀` (the relation `ζ⁰ − ζ^m = 2`). -/
noncomputable def foldTwo (hm : 0 < m) : Fin m → ℂ :=
  fun j => if j = ⟨0, hm⟩ then 2 else 0

theorem evalOdd_foldTwo {ζ : ℂ} (hm : 0 < m) (t : ℕ) : evalOdd ζ (foldTwo hm) t = 2 := by
  unfold evalOdd foldTwo
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [oddExp]

/-- **The envelope is attained** (the AvRH `r = 2` maximizer): equality in
`normSq_normProd_le_pow` at the antipodal fold.  The archimedean height side is sharp; the
only way to beat the ceiling is to leave the class of bounded-height relations. -/
theorem parseval_envelope_attained {ζ : ℂ} (hm : 0 < m) :
    ‖normProd ζ (foldTwo hm)‖ ^ 2 = (∑ j, ‖foldTwo hm j‖ ^ 2) ^ m := by
  have hsum : ∑ j, ‖foldTwo hm j‖ ^ 2 = (4 : ℝ) := by
    unfold foldTwo
    rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp; norm_num
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hprod : normProd ζ (foldTwo hm) = (2 : ℂ) ^ m := by
    unfold normProd
    simp [evalOdd_foldTwo hm]
  rw [hsum, hprod, norm_pow, ← pow_mul]
  norm_num
  rw [mul_comm, pow_mul]
  norm_num

/-- **Arithmetic consumer: the sharp coverage ceiling.**  If the integer `N` equals the
product of the `m` odd embeddings of `c`, `p^k ∣ N`, `N ≠ 0`, and `Σ_j |c_j|² ≤ S`, then
`k · log p ≤ (m/2) · log S`.  (OC-PIECEB gave `k · log p ≤ m · log(Σ_j |c_j|)`.) -/
theorem sharp_coverage_log_ceiling {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m)) (hm : 0 < m)
    (c : Fin m → ℂ) {p k : ℕ} (hp : 2 ≤ p) (N : ℤ) (hN : (N : ℂ) = normProd ζ c)
    (hN0 : N ≠ 0) (hdvd : (p : ℤ) ^ k ∣ N) {S : ℝ} (hS : ∑ j, ‖c j‖ ^ 2 ≤ S) :
    (k : ℝ) * Real.log p ≤ ((m : ℝ) / 2) * Real.log S := by
  -- p^k ≤ |N| as naturals (OC-PIECEB brick)
  have hdvdN : p ^ k ∣ N.natAbs := by
    have h' : ((p ^ k : ℕ) : ℤ) ∣ N := by exact_mod_cast hdvd
    exact Int.natCast_dvd.mp h'
  have hNnat : N.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hN0
  have hle : p ^ k ≤ N.natAbs := OCPieceBHeightNormCeiling.pow_dvd_le_of_ne_zero hdvdN hNnat
  -- |N| = ‖normProd‖
  have hnormN : (N.natAbs : ℝ) = ‖normProd ζ c‖ := by
    rw [← hN, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have hpk : ((p : ℝ) ^ k) ≤ ‖normProd ζ c‖ := by
    rw [← hnormN]; exact_mod_cast hle
  have hpk0 : (0 : ℝ) ≤ (p : ℝ) ^ k := by positivity
  have hsq : ((p : ℝ) ^ k) ^ 2 ≤ S ^ m := by
    calc ((p : ℝ) ^ k) ^ 2 ≤ ‖normProd ζ c‖ ^ 2 := pow_le_pow_left₀ hpk0 hpk 2
      _ ≤ (∑ j, ‖c j‖ ^ 2) ^ m := normSq_normProd_le_pow hζ hm c
      _ ≤ S ^ m := pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => by positivity) hS m
  have hppos : (0 : ℝ) < ((p : ℝ) ^ k) ^ 2 := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
    positivity
  have hlog := Real.log_le_log hppos hsq
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- The Parseval-sharp single-relation coverage cap for support-6 `±1` (no-fold) relations
in `ℤ[ζ_n]`, `φ(n) = n/2`: `(n/4)·log 6/log p`. -/
noncomputable def sharpSingleRelationCap (n p : ℝ) : ℝ := (n / 4) * Real.log 6 / Real.log p

/-- **Zero width.**  The sharp single-relation cap IS the G82 CRT contradiction threshold. -/
theorem sharpSingleRelationCap_eq_crtThreshold (n p : ℝ) :
    sharpSingleRelationCap n p = G82TransversalityCRTThreshold.crtThreshold n p := rfl

/-- The sharp cap is exactly half the OC-PIECEB (ℓ¹) allowance: the recorded "factor-2
slack" between allowance and threshold was the triangle-inequality loss. -/
theorem sharpSingleRelationCap_eq_half_heightCoverageCap (n p : ℝ) :
    sharpSingleRelationCap n p = G82TransversalityCRTThreshold.heightCoverageCap n p / 2 := by
  unfold sharpSingleRelationCap G82TransversalityCRTThreshold.heightCoverageCap
  ring

/-- **HEADLINE.**  A support-6 no-fold `±1` relation (`Σ_j |c_j|² ≤ 6`) in `ℤ[ζ_n]`, `n = 2m`,
whose norm is divisible by `p^k` satisfies `k ≤ crtThreshold n p`: a single relation can never
carry strictly more common coverage than the CRT contradiction threshold, so the CRT
amplification of the transversality seam cannot fire even before the family-level fence
(G86H/G87V) is applied. -/
theorem support_six_coverage_le_crtThreshold {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m))
    (hm : 0 < m) (c : Fin m → ℂ) {p k : ℕ} (hp : 2 ≤ p) (N : ℤ) (hN : (N : ℂ) = normProd ζ c)
    (hN0 : N ≠ 0) (hdvd : (p : ℤ) ^ k ∣ N) (hc : ∑ j, ‖c j‖ ^ 2 ≤ 6) :
    (k : ℝ) ≤ G82TransversalityCRTThreshold.crtThreshold (2 * m) p := by
  have h := sharp_coverage_log_ceiling hζ hm c hp N hN hN0 hdvd hc
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (lt_of_lt_of_le one_lt_two hp))
  unfold G82TransversalityCRTThreshold.crtThreshold
  rw [le_div_iff₀ hlogp]
  linarith

/-- The folded class (`Σ_j |c_j|² ≤ 12`, the AvRH `b(6)² = 12` maximizers) gets the cap
`(n/4)·log 12/log p` — still `O(n/log p)`, still below the OC-PIECEB allowance
`(n/2)·log 6/log p` since `12 < 36`. -/
theorem folded_support_six_coverage_log_ceiling {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * m))
    (hm : 0 < m) (c : Fin m → ℂ) {p k : ℕ} (hp : 2 ≤ p) (N : ℤ) (hN : (N : ℂ) = normProd ζ c)
    (hN0 : N ≠ 0) (hdvd : (p : ℤ) ^ k ∣ N) (hc : ∑ j, ‖c j‖ ^ 2 ≤ 12) :
    (k : ℝ) * Real.log p ≤ ((m : ℝ) / 2) * Real.log 12 :=
  sharp_coverage_log_ceiling hζ hm c hp N hN hN0 hdvd hc

end ArkLib.ProximityGap.Frontier.FBGaloisTransversality

/-! ## Axiom audit (must be ⊆ {propext, Classical.choice, Quot.sound}; NO sorryAx). -/
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.sum_zpow_mul_conj_zpow
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.parseval_evalOdd
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.normSq_normProd_le_pow
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.parseval_envelope_attained
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.sharp_coverage_log_ceiling
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.sharpSingleRelationCap_eq_crtThreshold
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.sharpSingleRelationCap_eq_half_heightCoverageCap
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.support_six_coverage_le_crtThreshold
#print axioms ArkLib.ProximityGap.Frontier.FBGaloisTransversality.folded_support_six_coverage_log_ceiling
